"""The contract server's work: snapshots, contract listings, jobs and workers.

`Service` has no HTTP in it; `http.py` puts it on the network. A job is a set of
tasks, one per contract, which worker threads take from one queue and run with
`pipeline.prove_contract`. Every pipeline event is stored, so a client can follow
a job by polling its events, and a task's outcome is stored when it ends. A task
left unfinished when the server stopped is queued again when it starts.
"""

from __future__ import annotations

import hashlib
import json
import os
import queue
import subprocess
import threading
import time
import uuid
from dataclasses import dataclass, fields

from .. import lean, pipeline, types
from ..paths import BOOKS, CONTRACTS, EXTRACT, ROOT, RUBY
from .store import BadRequest, Store, check_path

MODES = ("check", "agent")
EFFORTS = ("low", "medium", "high", "xhigh", "max")


@dataclass
class Config:
    data_dir: str
    workers: int = 2
    allow_agent: bool = False
    max_turns: int = 60
    max_samples: int = 200


def _git_commit() -> str | None:
    try:
        p = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True,
                           text=True, check=False, timeout=10)  # fmt: skip
    except (OSError, subprocess.SubprocessError):
        return None
    return p.stdout.strip() or None


def _toolchain() -> str | None:
    try:
        with open(os.path.join(BOOKS, "lean-toolchain")) as fh:
            return fh.read().strip()
    except OSError:
        return None


# The files whose contents decide what the extractor makes of a program.
EXTRACTOR_FILES = (
    os.path.join(CONTRACTS, "extract", "extract.rb"),
    os.path.join(CONTRACTS, "extract", "sig_types.rb"),
    EXTRACT,
    os.path.join(BOOKS, "Books", "TypeSoundness", "scripts", "read_sigs.rb"),
    os.path.join(BOOKS, "Books", "TypeSoundness", "scripts", "emit_deriv.rb"),
    os.path.join(CONTRACTS, "prover", "types.py"),
    os.path.join(CONTRACTS, "CheckedTypes.lean"),
)


def extractor_version() -> str:
    """A hash of the extractor's source, which a stored extraction must match."""
    h = hashlib.sha256()
    for path in EXTRACTOR_FILES:
        with open(path, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


class Service:
    def __init__(self, config: Config, prove=pipeline.prove_contract, extract=None):
        self.config = config
        self.store = Store(config.data_dir)
        self._prove = prove
        self._extract = extract or self._run_extractor
        self._queue: queue.Queue = queue.Queue()
        self._cancel: dict[str, threading.Event] = {}
        self._lock = threading.Lock()
        self._threads: list[threading.Thread] = []
        self._stopping = False
        self.version = {"commit": _git_commit(), "toolchain": _toolchain()}
        self.extractor = extractor_version()

    # ── lifecycle ─────────────────────────────────────────────────────────────

    def start(self) -> None:
        for jid, label in self.store.unfinished_tasks():
            self.store.update_task(jid, label, status="queued", phase=None, started=None)
            self._queue.put((jid, label))
        for i in range(self.config.workers):
            t = threading.Thread(target=self._work, name=f"contracts-worker-{i}", daemon=True)
            t.start()
            self._threads.append(t)

    def stop(self) -> None:
        """Interrupt the work in progress; it is queued again at the next start."""
        self._stopping = True
        for event in list(self._cancel.values()):
            event.set()
        for _ in self._threads:
            self._queue.put(None)
        for t in self._threads:
            t.join(timeout=30)

    # ── snapshots and contracts ───────────────────────────────────────────────

    def create_snapshot(self, body: dict) -> dict:
        sid, new = self.store.put_snapshot(body.get("files"))
        return {**self.store.snapshot(sid), "snapshot_id": sid, "new": new}

    def snapshots(self) -> list[dict]:
        return self.store.snapshots()

    def snapshot(self, sid: str) -> dict:
        snap = self.store.snapshot(sid)
        if snap is None:
            raise KeyError(f"no snapshot {sid}")
        return snap

    def contracts(self, sid: str, entry: str) -> dict:
        """The extractor's view of the program at `entry`, with paths relative to the
        snapshot and the programs left out (they are the server's business)."""
        snap = self.snapshot(sid)
        check_path(entry)
        if entry not in snap["files"]:
            raise BadRequest(f"the snapshot has no file {entry}")
        result = self._extraction(sid, entry)
        if "error" in result:
            return {"snapshot_id": sid, "entry": entry, "error": result["error"], "contracts": [],
                    "declined": [], "dropped": [], "files": []}  # fmt: skip
        return {
            "snapshot_id": sid,
            "entry": entry,
            "files": result["files"],
            "dropped": result["dropped"],
            "declined": result["declined"],
            "contracts": [
                {
                    "label": pipeline.label(c),
                    "owner": c["owner"],
                    "method": c["method"],
                    "kind": c["kind"],
                    "file": c["file"],
                    "line": c["line"],
                    "params": c["params"],
                    "types": c["types"],
                    "returns": c["returns"],
                    "arguments": c.get("arguments", c["params"]),
                    "pre": c["pre_source"],
                    "post": c["post_source"],
                    "modifies": c.get("modifies_source", "[]"),
                    "warnings": c["warnings"],
                }
                for c in result["contracts"]
            ],
        }

    def _extraction(self, sid: str, entry: str) -> dict:
        """The extraction of `entry`, from the store if the extractor that made it
        is the one running now: a snapshot is keyed by its files alone, and the
        same files read by a changed extractor can give different contracts."""
        cached = self.store.extraction(sid, entry)
        if cached is not None and cached.get("extractor") == self.extractor:
            return cached
        root = self.store.snapshot_dir(sid)
        result = self._extract(root, os.path.join(root, entry))
        if "error" not in result:
            result = _relative(result, root)
        result["extractor"] = self.extractor
        self.store.put_extraction(sid, entry, result)
        return result

    @staticmethod
    def _run_extractor(root: str, entry: str) -> dict:
        p = subprocess.run([RUBY, EXTRACT, "--root", root, entry], capture_output=True,
                           text=True, check=False, timeout=120)  # fmt: skip
        if p.returncode != 0:
            return {"error": (p.stderr.strip() or "the extractor failed").replace(root + "/", "")}
        result = json.loads(p.stdout)
        # Object arguments get their types from the type checker (`types.py`).
        types.annotate(result, lambda text: lean.lean(text, timeout=300))
        return result

    # ── jobs ──────────────────────────────────────────────────────────────────

    def create_job(self, sid: str, body: dict, client: str | None = None) -> dict:
        snap = self.snapshot(sid)
        entry = body.get("entry")
        if not isinstance(entry, str):
            raise BadRequest("`entry` names the program's entry file")
        listing = self.contracts(snap["id"], entry)
        if "error" in listing:
            raise BadRequest(f"the program cannot be read: {listing['error']}")
        known = [c["label"] for c in listing["contracts"]]
        wanted = body.get("contracts", "all")
        if wanted == "all":
            labels = known
        elif isinstance(wanted, list) and all(isinstance(x, str) for x in wanted) and wanted:
            missing = [x for x in wanted if x not in known]
            if missing:
                raise BadRequest(f"no contract {', '.join(missing)}; the program has {known}")
            labels = list(dict.fromkeys(wanted))
        else:
            raise BadRequest('`contracts` is "all" or a list of labels such as "Geometry.shift"')
        if not labels:
            raise BadRequest("the program has no contracts to prove")
        mode = body.get("mode", "check")
        if mode not in MODES:
            raise BadRequest(f"`mode` is one of {MODES}")
        if mode == "agent" and not self.config.allow_agent:
            raise BadRequest("this server does not run the agent; send proofs with mode check")
        proofs = body.get("proofs") or {}
        if not isinstance(proofs, dict) or not all(
            isinstance(k, str) and isinstance(v, str) for k, v in proofs.items()
        ):
            raise BadRequest("`proofs` maps a contract label to Lean text")
        unknown = [k for k in proofs if k not in labels]
        if unknown:
            raise BadRequest(f"proofs for contracts the job does not include: {unknown}")
        options = self._options(body.get("options") or {}, mode)
        job = {"id": uuid.uuid4().hex[:16], "snapshot_id": sid, "entry": entry, "mode": mode,
               "options": options, "client": client, "created": time.time()}  # fmt: skip
        self.store.put_job(job, labels, proofs)
        for label in labels:
            self._queue.put((job["id"], label))
        return self.job(job["id"])

    def _options(self, raw: dict, mode: str) -> dict:
        if not isinstance(raw, dict):
            raise BadRequest("`options` is an object")
        allowed = {f.name for f in fields(pipeline.Options)} - {"agent", "cruby"}
        bad = [k for k in raw if k not in allowed]
        if bad:
            raise BadRequest(f"unknown options {bad}; known: {sorted(allowed)}")
        opts = pipeline.Options(**raw)
        if not isinstance(opts.typed, bool):
            raise BadRequest("`typed` is true or false")
        if opts.effort not in EFFORTS:
            raise BadRequest(f"`effort` is one of {EFFORTS}")
        for name, cap in (
            ("samples", self.config.max_samples),
            ("max_turns", self.config.max_turns),
        ):
            value = getattr(opts, name)
            if not isinstance(value, int) or not 0 <= value <= cap:
                raise BadRequest(f"`{name}` is a number from 0 to {cap}")
        opts.agent = mode == "agent"
        # Never on a server: it would run uploaded code under CRuby.
        opts.cruby = False
        return {f.name: getattr(opts, f.name) for f in fields(opts)}

    def job(self, jid: str) -> dict:
        job = self.store.job(jid)
        if job is None:
            raise KeyError(f"no job {jid}")
        job["version"] = self.version
        return job

    def jobs_for(self, sid: str) -> list[dict]:
        self.snapshot(sid)
        return self.store.jobs_for(sid)

    def cancel(self, jid: str) -> dict:
        job = self.job(jid)
        with self._lock:
            event = self._cancel.get(jid)
        if event:
            event.set()
        for t in job["tasks"]:
            if t["status"] == "queued":
                self._finish(jid, t["label"], pipeline.Result(pipeline.CANCELLED, "cancelled"))
        self._settle(jid)
        return self.job(jid)

    def events(self, jid: str, after: int = 0) -> list[dict]:
        self.job(jid)
        return self.store.events(jid, after)

    def lean_file(self, jid: str, label: str) -> str | None:
        task = self._task(jid, label)
        h = task.get("statement_hash")
        if task["status"] != pipeline.PROVED or not h:
            return None
        proof = self.store.proof(h)
        return proof["lean_file"] if proof else None

    def transcript(self, jid: str, label: str) -> str | None:
        self._task(jid, label)
        return self.store.transcript(jid, label)

    def proof(self, statement_hash: str) -> dict:
        proof = self.store.proof(statement_hash)
        if proof is None:
            raise KeyError(f"no proof of {statement_hash}")
        return proof

    def logic_usage(self) -> dict:
        return self.store.logic_usage()

    def _task(self, jid: str, label: str) -> dict:
        for t in self.job(jid)["tasks"]:
            if t["label"] == label:
                return t
        raise KeyError(f"job {jid} has no contract {label}")

    # ── workers ───────────────────────────────────────────────────────────────

    def _work(self) -> None:
        while True:
            item = self._queue.get()
            if item is None:
                return
            jid, label = item
            try:
                self._run_task(jid, label)
            finally:
                self._queue.task_done()

    def _run_task(self, jid: str, label: str) -> None:
        job = self.store.job(jid)
        task = next((t for t in job["tasks"] if t["label"] == label), None) if job else None
        if task is None or task["status"] != "queued":
            return
        with self._lock:
            event = self._cancel.setdefault(jid, threading.Event())
        if event.is_set() or self._stopping:
            return
        self.store.set_job_status(jid, "running")
        self.store.update_task(jid, label, status="running", started=time.time())
        extraction = self.store.extraction(job["snapshot_id"], job["entry"])
        contract = next(c for c in extraction["contracts"] if pipeline.label(c) == label)
        root = self.store.snapshot_dir(job["snapshot_id"])
        contract = _absolute(contract, root)
        sources = {p: t for p, t in self.store.snapshot_files(job["snapshot_id"]).items()
                   if "ruby-lean: contracts-runtime" not in t}  # fmt: skip
        given = self.store.task_proof(jid, label)
        proofs = [("the proof sent with the job", given)] if given else []

        def known(statement_hash: str) -> list[tuple[str, str]]:
            stored = self.store.proof(statement_hash)
            return (
                [("the proof the server has for this statement", stored["proof"])] if stored else []
            )

        def emit(kind: str, data: dict) -> None:
            self.store.add_event(jid, label, kind, data)
            if kind == "phase":
                self.store.update_task(jid, label, phase=data["phase"])
            elif kind == "stated":
                self.store.update_task(jid, label, name=data["name"],
                                       statement_hash=data["statement_hash"])  # fmt: skip

        options = pipeline.Options(**job["options"])
        result = self._prove(contract, None, sources, options, proofs, emit=emit, cancel=event,
                             known=known)  # fmt: skip
        if self._stopping or (result.status == pipeline.INTERRUPTED and not event.is_set()
                              and self._stopping_soon()):  # fmt: skip
            # Interrupted by the shutdown: leave it for the next start.
            self.store.update_task(jid, label, status="queued", phase=None, started=None)
            self.store.add_event(jid, label, "log", {"line": "interrupted: the server stopped"})
            return
        if result.status == pipeline.INTERRUPTED:
            result = pipeline.Result(pipeline.ERROR, f"interrupted: {result.detail}",
                                     name=result.name, statement_hash=result.statement_hash,
                                     tests=result.tests)  # fmt: skip
        self._finish(jid, label, result)
        self._settle(jid)

    def _finish(self, jid: str, label: str, result: pipeline.Result) -> None:
        if result.status == pipeline.PROVED and result.statement_hash:
            self.store.put_proof(result.statement_hash, result.name, result.lean_file,
                                 result.proof, result.audit, result.uses)  # fmt: skip
        if result.transcript:
            self.store.put_transcript(jid, label, result.transcript)
        data = result.to_json()
        data.pop("lean_file", None)
        self.store.update_task(jid, label, status=result.status, detail=result.detail[:4000],
                               result=data, finished=time.time())  # fmt: skip

    def _settle(self, jid: str) -> None:
        """Mark the job finished once every task is."""
        job = self.store.job(jid)
        statuses = [t["status"] for t in job["tasks"]]
        if all(s in pipeline.FINAL for s in statuses):
            done = "cancelled" if any(s == pipeline.CANCELLED for s in statuses) else "finished"
            self.store.set_job_status(jid, done)
            with self._lock:
                self._cancel.pop(jid, None)

    def _stopping_soon(self, seconds: float = 5.0) -> bool:
        """A subprocess stopped by a signal is usually the first sign of a shutdown
        whose own signal reaches this process a moment later: wait briefly for it."""
        deadline = time.time() + seconds
        while time.time() < deadline:
            if self._stopping:
                return True
            time.sleep(0.1)
        return self._stopping

    def wait(self) -> None:
        """Block until the queue is empty (for tests)."""
        self._queue.join()


def _relative(result: dict, root: str) -> dict:
    prefix = root.rstrip("/") + "/"
    real = os.path.realpath(root).rstrip("/") + "/"

    def rel(path: str) -> str:
        for p in (real, prefix):
            if path.startswith(p):
                return path[len(p) :]
        return path

    out = dict(result)
    out["entry"] = rel(result["entry"])
    out["files"] = [rel(f) for f in result["files"]]
    out["dropped"] = [{**d, "file": rel(d["file"])} for d in result["dropped"]]
    out["declined"] = [{**d, "file": rel(d["file"])} for d in result["declined"]]
    out["contracts"] = [{**c, "file": rel(c["file"])} for c in result["contracts"]]
    return out


def _absolute(contract: dict, root: str) -> dict:
    return {**contract, "file": os.path.join(root, contract["file"])}
