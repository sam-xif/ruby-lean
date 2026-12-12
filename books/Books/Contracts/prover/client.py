"""contracts-client: send a Ruby program to a contract server and follow its proofs.

    bin/contracts-client prove DIR --entry main.rb          # upload, test, check known proofs
    bin/contracts-client prove DIR --entry main.rb --agent  # also ask Claude (if the server lets)
    bin/contracts-client prove DIR --entry main.rb --proof Geometry.shift=shift.proof
    bin/contracts-client contracts DIR --entry main.rb      # what the server reads in it
    bin/contracts-client watch JOB | status JOB | cancel JOB
    bin/contracts-client lean JOB LABEL > Proof.lean        # a proved contract's Lean file

The server is $CONTRACTS_SERVER (default http://127.0.0.1:8642); a token, if it
wants one, is $CONTRACTS_TOKEN or the contents of --token-file. DIR is uploaded
as a snapshot: every `.rb` file under it, at its path relative to DIR, so every
file the entry loads, the contracts runtime included, must lie under DIR.

Exit status of prove and watch: 0 every contract proved, 1 some not proved,
2 some contract is false or the model disagreed with CRuby, 3 a request failed.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
import urllib.error
import urllib.request
from urllib.parse import quote

DEFAULT_SERVER = "http://127.0.0.1:8642"
FINAL = {"proved", "false", "model_bug", "unproved", "unstatable", "cancelled", "error"}


class ApiError(Exception):
    def __init__(self, status: int, message: str):
        super().__init__(f"{status}: {message}")
        self.status = status


class Client:
    """The contract server's API, one method per endpoint."""

    def __init__(self, server: str = DEFAULT_SERVER, token: str | None = None, timeout: int = 120):
        self.server = server.rstrip("/")
        self.token = token
        self.timeout = timeout

    def _request(self, method: str, path: str, body=None, raw: bool = False):
        data = json.dumps(body).encode() if body is not None else None
        req = urllib.request.Request(self.server + path, data=data, method=method)
        req.add_header("Content-Type", "application/json")
        if self.token:
            req.add_header("Authorization", f"Bearer {self.token}")
        try:
            with urllib.request.urlopen(req, timeout=self.timeout) as r:
                payload = r.read().decode()
        except urllib.error.HTTPError as e:
            text = e.read().decode()
            try:
                message = json.loads(text).get("error", text)
            except json.JSONDecodeError:
                message = text
            raise ApiError(e.code, message) from None
        except urllib.error.URLError as e:
            raise ApiError(0, f"cannot reach {self.server}: {e.reason}") from None
        return payload if raw else json.loads(payload)

    def health(self) -> dict:
        return self._request("GET", "/v1/health")

    def upload(self, files: dict[str, str]) -> dict:
        return self._request("POST", "/v1/snapshots", {"files": files})

    def snapshot(self, sid: str) -> dict:
        return self._request("GET", f"/v1/snapshots/{sid}")

    def contracts(self, sid: str, entry: str) -> dict:
        return self._request("GET", f"/v1/snapshots/{sid}/contracts?entry={quote(entry)}")

    def start(self, sid: str, entry: str, contracts="all", mode="check", proofs=None,
              options=None) -> dict:  # fmt: skip
        body = {"entry": entry, "contracts": contracts, "mode": mode, "proofs": proofs or {},
                "options": options or {}}  # fmt: skip
        return self._request("POST", f"/v1/snapshots/{sid}/jobs", body)

    def jobs(self, sid: str) -> list[dict]:
        return self._request("GET", f"/v1/snapshots/{sid}/jobs")

    def job(self, jid: str) -> dict:
        return self._request("GET", f"/v1/jobs/{jid}")

    def events(self, jid: str, after: int = 0) -> list[dict]:
        return self._request("GET", f"/v1/jobs/{jid}/events?after={after}")

    def cancel(self, jid: str) -> dict:
        return self._request("DELETE", f"/v1/jobs/{jid}")

    def lean(self, jid: str, label: str) -> str:
        return self._request("GET", f"/v1/jobs/{jid}/contracts/{quote(label, safe='')}/lean",
                             raw=True)  # fmt: skip

    def transcript(self, jid: str, label: str) -> str:
        path = f"/v1/jobs/{jid}/contracts/{quote(label, safe='')}/transcript"
        return self._request("GET", path, raw=True)

    def follow(self, jid: str, on_event=None, interval: float = 1.0) -> dict:
        """Poll the job's events until every task has ended; the final job."""
        after = 0
        while True:
            for e in self.events(jid, after):
                after = e["id"]
                if on_event:
                    on_event(e)
            job = self.job(jid)
            if job["status"] in ("finished", "cancelled"):
                for e in self.events(jid, after):
                    if on_event:
                        on_event(e)
                return job
            time.sleep(interval)


def collect(directory: str) -> dict[str, str]:
    """Every `.rb` file under `directory`, by its path relative to it."""
    files = {}
    for here, dirs, names in os.walk(directory):
        dirs[:] = sorted(d for d in dirs if not d.startswith("."))
        for name in sorted(names):
            if name.endswith(".rb"):
                path = os.path.join(here, name)
                rel = os.path.relpath(path, directory).replace(os.sep, "/")
                with open(path, encoding="utf-8") as fh:
                    files[rel] = fh.read()
    return files


def describe(e: dict) -> str | None:
    """One line for an event, or None for one not worth a line."""
    d, who = e["data"], e.get("label") or ""
    match e["event"]:
        case "phase":
            extra = f": {d['what']}" if d.get("what") else ""
            return f"{who}: {d['phase']}{extra}"
        case "tested":
            line = f"{who}: {d['tried']} inputs on the model, {d['accepted']} accepted"
            if d["counterexamples"]:
                c = d["counterexamples"][0]
                line += f"; counterexample {c['args']} (postcondition ends {c['post']})"
            return line
        case "check":
            return f"{who}: {d['what']} {'checks' if d['ok'] else 'does not check'}"
        case "log":
            return f"{who}:   {d['line']}"
        case "result":
            return f"{who}: {d['status'].upper()}: {d['detail'].splitlines()[0] if d['detail'] else ''}"
    return None


def exit_status(job: dict) -> int:
    statuses = {t["status"] for t in job["tasks"]}
    if statuses & {"false", "model_bug"}:
        return 2
    return 0 if statuses == {"proved"} else 1


def _proofs(pairs: list[str]) -> dict[str, str]:
    out = {}
    for pair in pairs:
        label, sep, path = pair.partition("=")
        if not sep:
            raise SystemExit(f"contracts-client: --proof is LABEL=FILE, not {pair}")
        with open(path, encoding="utf-8") as fh:
            out[label] = fh.read()
    return out


def _print_summary(job: dict, client: Client) -> None:
    print(f"\njob {job['id']}: {job['status']}")
    for t in job["tasks"]:
        print(f"  {t['label']:32} {t['status']}")
    sid = job["snapshot_id"]
    print(f"\n{client.server}/snapshots/{sid}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="contracts-client", description=__doc__.split("\n\n")[0])
    ap.add_argument("--server", default=os.environ.get("CONTRACTS_SERVER", DEFAULT_SERVER))
    ap.add_argument("--token-file", help="a file holding the server's token")
    sub = ap.add_subparsers(dest="command", required=True)
    p = sub.add_parser("prove", help="upload DIR and prove its contracts")
    p.add_argument("dir")
    p.add_argument("--entry", required=True, help="the program's entry file, relative to DIR")
    p.add_argument("--contract", action="append", help="only this contract (repeatable)")
    p.add_argument("--agent", action="store_true", help="ask Claude for the proofs not known")
    p.add_argument("--proof", action="append", default=[], help="LABEL=FILE: check this proof")
    p.add_argument("--samples", type=int, help="sample inputs per contract")
    p.add_argument("--effort", help="the agent's effort")
    p.add_argument("--max-turns", type=int, help="the agent's turn limit")
    p.add_argument(
        "--untyped",
        action="store_true",
        help="state contracts with only Integer arguments the older way, not for the program logic",
    )
    p.add_argument("--no-wait", action="store_true", help="print the job and return")
    c = sub.add_parser("contracts", help="upload DIR and list the contracts in it")
    c.add_argument("dir")
    c.add_argument("--entry", required=True)
    for name in ("watch", "status", "cancel"):
        sub.add_parser(name, help=f"{name} a job").add_argument("job")
    lean_p = sub.add_parser("lean", help="print a proved contract's Lean file")
    lean_p.add_argument("job")
    lean_p.add_argument("label")
    args = ap.parse_args(argv)

    token = os.environ.get("CONTRACTS_TOKEN")
    if args.token_file:
        with open(args.token_file) as fh:
            token = fh.read().strip()
    client = Client(args.server, token)

    def show(e: dict) -> None:
        line = describe(e)
        if line:
            print(line, flush=True)

    try:
        if args.command in ("prove", "contracts"):
            files = collect(args.dir)
            if args.entry not in files:
                print(f"contracts-client: {args.entry} is not a .rb file under {args.dir}",
                      file=sys.stderr)  # fmt: skip
                return 3
            snap = client.upload(files)
            print(f"snapshot {snap['snapshot_id']} ({len(files)} files)", flush=True)
            listing = client.contracts(snap["snapshot_id"], args.entry)
            if listing.get("error"):
                print(f"the server cannot read the program: {listing['error']}", file=sys.stderr)
                return 3
            for d in listing["declined"]:
                print(f"declined {d['method']} ({d['file']}:{d['line']}): {d['reason']}")
            if args.command == "contracts":
                for k in listing["contracts"]:
                    print(f"{k['label']:32} {k['file']}:{k['line']}")
                return 0
            options = {k: v for k, v in (("samples", args.samples), ("effort", args.effort),
                                         ("max_turns", args.max_turns)) if v is not None}  # fmt: skip
            if args.untyped:
                options["typed"] = False
            job = client.start(snap["snapshot_id"], args.entry, args.contract or "all",
                               "agent" if args.agent else "check", _proofs(args.proof),
                               options)  # fmt: skip
            print(f"job {job['id']}: {len(job['tasks'])} contracts", flush=True)
            print(f"{client.server}/snapshots/{snap['snapshot_id']}", flush=True)
            if args.no_wait:
                return 0
            job = client.follow(job["id"], show)
            _print_summary(job, client)
            return exit_status(job)
        if args.command == "watch":
            job = client.follow(args.job, show)
            _print_summary(job, client)
            return exit_status(job)
        if args.command == "status":
            _print_summary(client.job(args.job), client)
            return 0
        if args.command == "cancel":
            _print_summary(client.cancel(args.job), client)
            return 0
        if args.command == "lean":
            sys.stdout.write(client.lean(args.job, args.label))
            return 0
    except ApiError as e:
        print(f"contracts-client: {e}", file=sys.stderr)
        return 3
    except KeyboardInterrupt:
        return 130
    return 3


if __name__ == "__main__":
    raise SystemExit(main())
