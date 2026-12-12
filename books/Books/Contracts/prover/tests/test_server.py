"""The contract server and its client, over real HTTP, with a scripted prover in
place of Lean and the agent. The extractor is the real one.

    python3 -m pytest books/Books/Contracts/prover/tests/test_server.py
"""

from __future__ import annotations

import os
import threading
import time

import pytest
from prover import client as client_mod
from prover import pipeline
from prover.server import main as server_main
from prover.server.http import make_server, read_tokens
from prover.server.service import Config, Service
from prover.server.store import BadRequest, check_path, snapshot_id

HERE = os.path.dirname(os.path.abspath(__file__))
RUNTIME = os.path.join(os.path.dirname(os.path.dirname(HERE)), "runtime", "contracts.rb")

PROGRAM = """require_relative "contracts"

module M
  extend T::Sig
  extend Contracts

  sig { params(n: Integer).returns(Integer) }
  post { |n, r| r == n + 1 }
  def self.inc(n) = n + 1

  sig { params(n: Integer).returns(Integer) }
  post { |n, r| r == n }
  def self.wrong(n) = n + 1
end

class K
  extend T::Sig
  extend Contracts

  sig { params(a: Integer).returns(Integer) }
  post { |a, r| r == a }
  def same(a) = a
end
"""


def files(**extra) -> dict[str, str]:
    with open(RUNTIME) as fh:
        out = {"lib/contracts.rb": fh.read(), "lib/main.rb": PROGRAM}
    out.update(extra)
    return out


class FakeProver:
    """Stands in for `pipeline.prove_contract`: M.wrong is false, a given or known
    proof "PROOF" checks, `slow` contracts wait to be cancelled."""

    def __init__(self):
        self.calls = []
        self.slow = set()
        self.started = threading.Event()

    def __call__(self, contract, sentinels, sources, options, proofs=(), emit=None,
                 cancel=None, client=None, known=None):  # fmt: skip
        label = pipeline.label(contract)
        self.calls.append((label, options, list(proofs)))
        h = f"{abs(hash(label)):064x}"[:64]
        emit("phase", {"phase": "stating"})
        emit("stated", {"name": label.replace(".", "").replace("#", ""), "statement_hash": h})
        emit("phase", {"phase": "testing"})
        if label in self.slow:
            self.started.set()
            while not cancel.is_set():
                time.sleep(0.01)
            r = pipeline.Result(pipeline.CANCELLED, "cancelled")
            emit("result", r.to_json())
            return r
        tests = {"tried": 3, "accepted": 3, "inconclusive": 0, "counterexamples": [],
                 "disagreements": [], "unsupported": [], "engines": ["model"]}  # fmt: skip
        if label == "M.wrong":
            tests["counterexamples"] = [{"args": [0], "post": "F"}]
        emit("tested", tests)
        base = {"name": label, "statement_hash": h, "tests": tests}
        if label == "M.wrong":
            r = pipeline.Result(pipeline.FALSE, "counterexample: arguments [0]", **base)
        else:
            candidates = list(proofs) + list(known(h) if known else [])
            good = [text for _, text in candidates if text == "PROOF"]
            if good:
                emit("check", {"what": candidates[0][0], "ok": True, "messages": ""})
                r = pipeline.Result(pipeline.PROVED, "checks", lean_file=f"-- {label}\n",
                                    proof="PROOF", audit="axioms", uses=["back_seq_one"],
                                    **base)  # fmt: skip
            else:
                r = pipeline.Result(pipeline.UNPROVED, "no proof", transcript='[{"x": 1}]', **base)
        emit("result", r.to_json())
        return r


@pytest.fixture
def server(tmp_path):
    """A running server; yields (client, service, fake prover, start function)."""
    made = []

    def start(tokens=None, allow_agent=False, data=None, prover=None):
        prover = prover or FakeProver()
        service = Service(Config(data_dir=str(data or tmp_path / "data"), workers=2,
                                 allow_agent=allow_agent), prove=prover)  # fmt: skip
        service.start()
        httpd = make_server(service, "127.0.0.1", 0, tokens)
        threading.Thread(target=httpd.serve_forever, daemon=True).start()
        made.append((httpd, service))
        url = f"http://127.0.0.1:{httpd.server_address[1]}"
        return client_mod.Client(url, timeout=30), service, prover

    os.environ["CONTRACTS_SERVER_QUIET"] = "1"
    yield start
    for httpd, service in made:
        httpd.shutdown()
        httpd.server_close()
        service.stop()


def wait_done(client, jid, timeout=30):
    deadline = time.time() + timeout
    while time.time() < deadline:
        job = client.job(jid)
        if job["status"] in ("finished", "cancelled"):
            return job
        time.sleep(0.05)
    raise AssertionError(f"job {jid} did not finish: {client.job(jid)}")


def statuses(job) -> dict[str, str]:
    return {t["label"]: t["status"] for t in job["tasks"]}


# ── snapshots and contracts ──────────────────────────────────────────────────


@pytest.mark.parametrize(
    "bad", ["", "/abs.rb", "../x.rb", "a/../b.rb", "a//b.rb", "./a.rb", "a\\b"]
)
def test_paths_must_stay_inside(bad):
    with pytest.raises(BadRequest):
        check_path(bad)


def test_snapshot_ids_depend_on_paths_and_contents():
    assert snapshot_id({"a.rb": "x"}) == snapshot_id({"a.rb": "x"})
    assert snapshot_id({"a.rb": "x"}) != snapshot_id({"b.rb": "x"})
    assert snapshot_id({"a.rb": "x"}) != snapshot_id({"a.rb": "y"})


def test_upload_and_list_contracts(server):
    c, _, _ = server()
    first = c.upload(files())
    again = c.upload(files())
    assert first["new"]
    assert not again["new"]
    assert first["snapshot_id"] == again["snapshot_id"]
    sid = first["snapshot_id"]
    assert c.snapshot(sid)["files"] == ["lib/contracts.rb", "lib/main.rb"]
    listing = c.contracts(sid, "lib/main.rb")
    assert [k["label"] for k in listing["contracts"]] == ["M.inc", "M.wrong", "K#same"]
    inc = listing["contracts"][0]
    assert (inc["file"], inc["types"], inc["post"]) == ("lib/main.rb", ["Integer"], "r == n + 1")
    assert "pre_program" not in inc
    assert listing["files"] == ["lib/main.rb", "lib/contracts.rb"]
    assert [s["id"] for s in c._request("GET", "/v1/snapshots")] == [sid]


def test_a_changed_extractor_reads_a_stored_snapshot_again(server, tmp_path):
    c, service, _ = server(data=tmp_path / "data")
    sid = c.upload(files())["snapshot_id"]
    assert len(c.contracts(sid, "lib/main.rb")["contracts"]) == 3
    stale = dict(service.store.extraction(sid, "lib/main.rb"), contracts=[], extractor="older")
    service.store.put_extraction(sid, "lib/main.rb", stale)
    assert len(c.contracts(sid, "lib/main.rb")["contracts"]) == 3
    assert service.store.extraction(sid, "lib/main.rb")["extractor"] == service.extractor


@pytest.mark.parametrize(
    ("body", "message"),
    [
        ({"files": {}}, "non-empty"),
        ({"files": {"../x.rb": "1"}}, "not a relative path"),
        ({"files": {"a.rb": 1}}, "must be text"),
        ({"files": {"a.rb": "x" * (1 << 21)}}, "larger than"),
    ],
)
def test_bad_uploads(server, body, message):
    c, _, _ = server()
    with pytest.raises(client_mod.ApiError, match=message) as e:
        c._request("POST", "/v1/snapshots", body)
    assert e.value.status == 400


def test_a_program_cannot_reach_outside_its_snapshot(server, tmp_path):
    secret = tmp_path / "secret.rb"
    secret.write_text("class Secret; end\n")
    c, _, _ = server()
    sid = c.upload({"main.rb": f'require_relative "{secret.with_suffix("")}"\n'})["snapshot_id"]
    listing = c.contracts(sid, "main.rb")
    assert "outside the program's root" in listing["error"]
    assert str(tmp_path) not in listing["error"]
    with pytest.raises(client_mod.ApiError, match="no file"):
        c.contracts(sid, "other.rb")
    with pytest.raises(client_mod.ApiError, match="cannot be read"):
        c.start(sid, "main.rb")


# ── jobs ─────────────────────────────────────────────────────────────────────


def test_a_job_runs_every_contract(server):
    c, _, prover = server()
    sid = c.upload(files())["snapshot_id"]
    job = c.start(sid, "lib/main.rb", proofs={"M.inc": "PROOF"}, options={"samples": 5})
    assert job["status"] == "queued"
    assert len(job["tasks"]) == 3
    job = wait_done(c, job["id"])
    assert statuses(job) == {"M.inc": "proved", "M.wrong": "false", "K#same": "unproved"}
    assert job["status"] == "finished"
    assert job["version"].keys() == {"commit", "toolchain"}
    inc = next(t for t in job["tasks"] if t["label"] == "M.inc")
    assert inc["statement_hash"]
    assert inc["name"] == "Minc"
    assert c.lean(job["id"], "M.inc") == "-- M.inc\n"
    assert c.transcript(job["id"], "K#same") == '[{"x": 1}]'
    with pytest.raises(client_mod.ApiError) as e:
        c.lean(job["id"], "K#same")
    assert e.value.status == 404
    options = {label: opts for label, opts, _ in prover.calls}
    assert options["M.inc"].samples == 5
    assert not options["M.inc"].agent
    assert not options["M.inc"].cruby
    events = c.events(job["id"])
    kinds = [e["event"] for e in events if e["label"] == "M.wrong"]
    assert kinds == ["phase", "stated", "phase", "tested", "result"]
    assert c.events(job["id"], after=events[-1]["id"]) == []
    assert client_mod.exit_status(job) == 2


def test_a_proved_statement_is_reused(server):
    c, _, prover = server()
    sid = c.upload(files())["snapshot_id"]
    wait_done(c, c.start(sid, "lib/main.rb", ["M.inc"], proofs={"M.inc": "PROOF"})["id"])
    job = wait_done(c, c.start(sid, "lib/main.rb", ["M.inc"])["id"])
    assert statuses(job) == {"M.inc": "proved"}
    assert prover.calls[-1][2] == []
    h = job["tasks"][0]["statement_hash"]
    kept = c._request("GET", f"/v1/proofs/{h}")
    assert (kept["proof"], kept["uses"]) == ("PROOF", ["back_seq_one"])
    assert client_mod.exit_status(job) == 0
    assert c._request("GET", "/v1/logic-usage") == {
        "proofs": 1,
        "using_logic": 1,
        "theorems": [{"name": "back_seq_one", "proofs": 1}],
    }


def test_logic_usage_counts_and_an_older_store(tmp_path):
    import sqlite3

    from prover.server.store import Store

    # A store made before proofs recorded what they used gains the column.
    old = tmp_path / "old"
    old.mkdir()
    db = sqlite3.connect(old / "server.db")
    db.execute(
        "create table proofs (statement_hash text primary key, name text not null, "
        "lean_file text not null, proof text not null, audit text, created real not null)"
    )
    db.execute("insert into proofs values ('h0', 'X', 'f', 'p', null, 0)")
    db.commit()
    db.close()
    store = Store(str(old))
    assert store.proof("h0")["uses"] is None
    store.put_proof("h1", "A", "f", "p", "a", ["back_call", "spec_of_body"])
    store.put_proof("h2", "B", "f", "p", "a", ["back_call"])
    store.put_proof("h3", "C", "f", "p", "a", [])
    assert store.logic_usage() == {
        "proofs": 3, "using_logic": 2,
        "theorems": [{"name": "back_call", "proofs": 2}, {"name": "spec_of_body", "proofs": 1}],
    }  # fmt: skip
    Store(str(old))  # opening it again adds nothing


@pytest.mark.parametrize(
    ("body", "message"),
    [
        ({"entry": "lib/main.rb", "contracts": ["Nope.x"]}, "no contract Nope.x"),
        ({"entry": "lib/main.rb", "contracts": "some"}, "is \"all\" or a list"),
        ({"entry": "lib/main.rb", "mode": "agent"}, "does not run the agent"),
        ({"entry": "lib/main.rb", "mode": "guess"}, "`mode` is one of"),
        ({"entry": "lib/main.rb", "proofs": {"K#same": 3}}, "maps a contract label"),
        ({"entry": "lib/main.rb", "contracts": ["M.inc"], "proofs": {"K#same": "x"}},
         "does not include"),
        ({"entry": "lib/main.rb", "options": {"cruby": True}}, "unknown options"),
        ({"entry": "lib/main.rb", "options": {"samples": 10**6}}, "from 0 to"),
        ({"entry": "lib/main.rb", "options": {"effort": "huge"}}, "`effort` is one of"),
        ({"entry": "lib/main.rb", "options": {"typed": "yes"}}, "`typed` is true or false"),
        ({}, "`entry`"),
    ],
)  # fmt: skip
def test_bad_jobs(server, body, message):
    c, _, _ = server()
    sid = c.upload(files())["snapshot_id"]
    with pytest.raises(client_mod.ApiError, match=message) as e:
        c._request("POST", f"/v1/snapshots/{sid}/jobs", body)
    assert e.value.status == 400


def test_agent_jobs_when_allowed(server):
    c, _, prover = server(allow_agent=True)
    sid = c.upload(files())["snapshot_id"]
    job = wait_done(c, c.start(sid, "lib/main.rb", ["K#same"], mode="agent",
                               options={"effort": "low", "max_turns": 3, "typed": True})["id"])  # fmt: skip
    assert statuses(job) == {"K#same": "unproved"}
    opts = prover.calls[-1][1]
    assert (opts.agent, opts.effort, opts.max_turns, opts.cruby) == (True, "low", 3, False)
    assert opts.typed
    assert c.health()["agent"] is True


def test_cancel_stops_running_and_queued_contracts(server):
    prover = FakeProver()
    prover.slow = {"M.inc", "M.wrong", "K#same"}
    c, _, _ = server(prover=prover)
    sid = c.upload(files())["snapshot_id"]
    job = c.start(sid, "lib/main.rb")
    assert prover.started.wait(10)
    c.cancel(job["id"])
    job = wait_done(c, job["id"])
    assert job["status"] == "cancelled"
    assert set(statuses(job).values()) == {"cancelled"}


def test_a_restart_finishes_what_a_stop_interrupted(server, tmp_path):
    prover = FakeProver()
    prover.slow = {"M.inc"}
    c, service, _ = server(prover=prover, data=tmp_path / "d")
    sid = c.upload(files())["snapshot_id"]
    jid = c.start(sid, "lib/main.rb", ["M.inc"], proofs={"M.inc": "PROOF"})["id"]
    assert prover.started.wait(10)
    service.stop()
    task = c.job(jid)["tasks"][0]
    assert (task["status"], task["finished"]) == ("queued", None)
    c2, _, _ = server(data=tmp_path / "d")
    job = wait_done(c2, jid)
    assert statuses(job) == {"M.inc": "proved"}


def test_interrupted_work_is_an_error_when_the_server_is_not_stopping(server, monkeypatch):
    def interrupted(contract, *a, emit=None, **kw):
        return pipeline.Result(pipeline.INTERRUPTED, "lean was stopped by signal 9")

    c, service, _ = server(prover=interrupted)
    monkeypatch.setattr(service, "_stopping_soon", lambda: False)
    sid = c.upload(files())["snapshot_id"]
    job = wait_done(c, c.start(sid, "lib/main.rb", ["M.inc"])["id"])
    assert statuses(job) == {"M.inc": "error"}
    assert "interrupted" in job["tasks"][0]["detail"]


# ── access ───────────────────────────────────────────────────────────────────


def test_tokens(server, tmp_path):
    path = tmp_path / "tokens"
    path.write_text("# who token\nalice s3cret\n\nbob other # comment\n")
    tokens = read_tokens(str(path))
    assert tokens == {"s3cret": "alice", "other": "bob"}
    c, _, _ = server(tokens=tokens)
    with pytest.raises(client_mod.ApiError) as e:
        c.health()
    assert e.value.status == 401
    c.token = "wrong"
    with pytest.raises(client_mod.ApiError):
        c.health()
    c.token = "s3cret"
    assert c.health()["ok"]
    sid = c.upload(files())["snapshot_id"]
    assert c.start(sid, "lib/main.rb", ["M.inc"])["client"] == "alice"
    page = client_mod.Client(c.server)._request("GET", "/", raw=True)
    assert "<title>Contract proofs</title>" in page


def test_unknown_routes_and_methods(server):
    c, _, _ = server()
    for method, path, status in [("GET", "/v1/nothing", 404), ("DELETE", "/v1/snapshots", 405),
                                 ("GET", "/v1/jobs/abc", 404)]:  # fmt: skip
        with pytest.raises(client_mod.ApiError) as e:
            c._request(method, path)
        assert e.value.status == status


def test_the_server_refuses_to_listen_widely_without_tokens():
    assert server_main._loopback("127.0.0.1")
    assert server_main._loopback("localhost")
    assert not server_main._loopback("0.0.0.0")
    with pytest.raises(SystemExit):
        server_main.main(["--host", "0.0.0.0", "--data", "/nonexistent"])


# ── the client's command line ────────────────────────────────────────────────


def test_the_command_line(server, tmp_path, capsys):
    c, _, prover = server()
    root = tmp_path / "prog"
    for path, text in files().items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(text)
    (root / ".hidden").mkdir()
    (root / ".hidden" / "x.rb").write_text("x")
    proof = tmp_path / "inc.proof"
    proof.write_text("PROOF")
    assert set(client_mod.collect(str(root))) == {"lib/contracts.rb", "lib/main.rb"}
    argv = ["--server", c.server, "prove", str(root), "--entry", "lib/main.rb",
            "--contract", "M.inc", "--proof", f"M.inc={proof}", "--untyped"]  # fmt: skip
    assert client_mod.main(argv) == 0
    assert not prover.calls[-1][1].typed
    out = capsys.readouterr().out
    assert "M.inc: PROVED: checks" in out
    assert f"{c.server}/snapshots/" in out
    jid = out.split("job ")[1].split(":")[0]
    assert client_mod.main(["--server", c.server, "lean", jid, "M.inc"]) == 0
    assert capsys.readouterr().out == "-- M.inc\n"
    assert client_mod.main(["--server", c.server, "contracts", str(root), "--entry",
                            "lib/main.rb"]) == 0  # fmt: skip
    assert "K#same" in capsys.readouterr().out
    assert client_mod.main(["--server", c.server, "prove", str(root), "--entry", "nope.rb"]) == 3
    assert client_mod.main(["--server", "http://127.0.0.1:9", "status", "abc"]) == 3


def test_event_lines():
    def line(event, data, label="M.inc"):
        return client_mod.describe({"event": event, "data": data, "label": label})

    assert line("phase", {"phase": "checking", "what": "x"}) == "M.inc: checking: x"
    tested = {"tried": 2, "accepted": 1, "counterexamples": [{"args": [0], "post": "F"}]}
    assert "counterexample [0]" in line("tested", tested)
    assert line("check", {"what": "x", "ok": False}) == "M.inc: x does not check"
    assert line("result", {"status": "proved", "detail": "ok\nmore"}) == "M.inc: PROVED: ok"
    assert line("stated", {}) is None


def test_the_playground_and_the_runtime(server):
    c, _, _ = server()
    page = c._request("GET", "/playground", raw=True)
    assert 'data-nav="playground"' in page
    assert "ruby-lean: contracts-runtime" in c._request("GET", "/v1/runtime", raw=True)
