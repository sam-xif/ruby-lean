"""What the contract server keeps: SQLite for the records, a directory for files.

    <data>/server.db              snapshots, extractions, jobs, tasks, events, proofs
    <data>/snapshots/<id>/...     each snapshot's files, as uploaded
    <data>/transcripts/<job>/...  each agent conversation

A snapshot is a set of files and cannot change: its id is a hash of the paths
and contents, so the same upload is the same snapshot. A job asks for some of a
snapshot's contracts to be proved; it has one task per contract. A proof is kept
under the hash of the statement it proves, so a later job whose contract states
the same theorem can reuse it.
"""

from __future__ import annotations

import hashlib
import json
import os
import sqlite3
import threading
import time

SCHEMA = """
create table if not exists snapshots (
  id text primary key, created real not null, files text not null, size integer not null);
create table if not exists extractions (
  snapshot_id text not null, entry text not null, result text not null,
  primary key (snapshot_id, entry));
create table if not exists jobs (
  id text primary key, snapshot_id text not null, entry text not null, mode text not null,
  options text not null, client text, created real not null, status text not null);
create table if not exists tasks (
  job_id text not null, label text not null, position integer not null,
  status text not null, phase text, detail text, result text, name text, statement_hash text,
  started real, finished real, proof text,
  primary key (job_id, label));
create table if not exists events (
  id integer primary key autoincrement, job_id text not null, label text, time real not null,
  event text not null, data text not null);
create index if not exists events_job on events (job_id, id);
create table if not exists proofs (
  statement_hash text primary key, name text not null, lean_file text not null,
  proof text not null, audit text, created real not null, uses text);
"""

# Columns added after a table was first made: (table, column, type).
ADDED_COLUMNS = [("proofs", "uses", "text")]

# Limits on an upload.
MAX_FILES = 500
MAX_FILE_BYTES = 1 << 20
MAX_TOTAL_BYTES = 16 << 20


class BadRequest(ValueError):
    """The request cannot be done as asked; the message says why."""


def check_path(path: str) -> str:
    """`path` if it is a plain relative path inside a snapshot, else BadRequest."""
    parts = path.split("/")
    if (
        not path
        or path.startswith("/")
        or "\\" in path
        or "\0" in path
        or any(p in ("", ".", "..") for p in parts)
        or len(path) > 512
    ):
        raise BadRequest(f"not a relative path inside the snapshot: {path!r}")
    return path


def snapshot_id(files: dict[str, str]) -> str:
    h = hashlib.sha256()
    for path in sorted(files):
        h.update(path.encode() + b"\0" + hashlib.sha256(files[path].encode()).digest())
    return h.hexdigest()[:32]


class Store:
    def __init__(self, data_dir: str):
        self.dir = os.path.abspath(data_dir)
        os.makedirs(os.path.join(self.dir, "snapshots"), exist_ok=True)
        os.makedirs(os.path.join(self.dir, "transcripts"), exist_ok=True)
        self._lock = threading.RLock()
        self._db = sqlite3.connect(
            os.path.join(self.dir, "server.db"), check_same_thread=False, isolation_level=None
        )
        self._db.row_factory = sqlite3.Row
        self._db.executescript(SCHEMA)
        for table, column, kind in ADDED_COLUMNS:
            have = {r["name"] for r in self._db.execute(f"pragma table_info({table})")}
            if column not in have:
                self._db.execute(f"alter table {table} add column {column} {kind}")

    def _q(self, sql: str, args=()) -> list[sqlite3.Row]:
        with self._lock:
            return self._db.execute(sql, args).fetchall()

    def _x(self, sql: str, args=()) -> int:
        with self._lock:
            return self._db.execute(sql, args).lastrowid

    # ── snapshots ─────────────────────────────────────────────────────────────

    def snapshot_dir(self, sid: str) -> str:
        return os.path.join(self.dir, "snapshots", sid)

    def put_snapshot(self, files: dict) -> tuple[str, bool]:
        """Store `files` (path → text); the snapshot's id, and whether it is new."""
        if not isinstance(files, dict) or not files:
            raise BadRequest("`files` must be a non-empty object of path → text")
        if len(files) > MAX_FILES:
            raise BadRequest(f"at most {MAX_FILES} files")
        total = 0
        for path, text in files.items():
            check_path(path)
            if not isinstance(text, str):
                raise BadRequest(f"{path}: the content must be text")
            size = len(text.encode())
            if size > MAX_FILE_BYTES:
                raise BadRequest(f"{path}: larger than {MAX_FILE_BYTES} bytes")
            total += size
        if total > MAX_TOTAL_BYTES:
            raise BadRequest(f"more than {MAX_TOTAL_BYTES} bytes in all")
        sid = snapshot_id(files)
        with self._lock:
            if self._q("select 1 from snapshots where id = ?", (sid,)):
                return sid, False
            root = self.snapshot_dir(sid)
            for path, text in files.items():
                target = os.path.join(root, path)
                os.makedirs(os.path.dirname(target), exist_ok=True)
                with open(target, "w", encoding="utf-8") as fh:
                    fh.write(text)
            self._x(
                "insert into snapshots values (?, ?, ?, ?)",
                (sid, time.time(), json.dumps(sorted(files)), total),
            )
        return sid, True

    def snapshot(self, sid: str) -> dict | None:
        rows = self._q("select * from snapshots where id = ?", (sid,))
        if not rows:
            return None
        r = rows[0]
        return {"id": r["id"], "created": r["created"], "files": json.loads(r["files"]),
                "size": r["size"]}  # fmt: skip

    def snapshots(self, limit: int = 50) -> list[dict]:
        rows = self._q(
            "select s.id, s.created, s.files, s.size, count(j.id) jobs from snapshots s"
            " left join jobs j on j.snapshot_id = s.id group by s.id order by s.created desc limit ?",
            (limit,),
        )
        return [{"id": r["id"], "created": r["created"], "files": len(json.loads(r["files"])),
                 "size": r["size"], "jobs": r["jobs"]} for r in rows]  # fmt: skip

    def snapshot_files(self, sid: str) -> dict[str, str]:
        snap = self.snapshot(sid)
        out = {}
        for path in snap["files"] if snap else []:
            with open(os.path.join(self.snapshot_dir(sid), path), encoding="utf-8") as fh:
                out[path] = fh.read()
        return out

    def extraction(self, sid: str, entry: str) -> dict | None:
        rows = self._q(
            "select result from extractions where snapshot_id = ? and entry = ?", (sid, entry)
        )
        return json.loads(rows[0]["result"]) if rows else None

    def put_extraction(self, sid: str, entry: str, result: dict) -> None:
        self._x(
            "insert or replace into extractions values (?, ?, ?)", (sid, entry, json.dumps(result))
        )

    # ── jobs and tasks ────────────────────────────────────────────────────────

    def put_job(self, job: dict, labels: list[str], proofs: dict[str, str]) -> None:
        with self._lock:
            self._x(
                "insert into jobs values (?, ?, ?, ?, ?, ?, ?, ?)",
                (job["id"], job["snapshot_id"], job["entry"], job["mode"],
                 json.dumps(job["options"]), job.get("client"), job["created"], "queued"),
            )  # fmt: skip
            for i, label in enumerate(labels):
                self._x(
                    "insert into tasks (job_id, label, position, status, proof)"
                    " values (?, ?, ?, 'queued', ?)",
                    (job["id"], label, i, proofs.get(label)),
                )

    def job(self, jid: str) -> dict | None:
        rows = self._q("select * from jobs where id = ?", (jid,))
        if not rows:
            return None
        j = dict(rows[0])
        j["options"] = json.loads(j["options"])
        j["tasks"] = [self._task(t) for t in self._q(
            "select * from tasks where job_id = ? order by position", (jid,))]  # fmt: skip
        return j

    def jobs_for(self, sid: str) -> list[dict]:
        ids = [r["id"] for r in self._q(
            "select id from jobs where snapshot_id = ? order by created desc", (sid,))]  # fmt: skip
        return [self.job(i) for i in ids]

    @staticmethod
    def _task(row: sqlite3.Row) -> dict:
        t = dict(row)
        t.pop("proof")
        t["result"] = json.loads(t["result"]) if t["result"] else None
        return t

    def task_proof(self, jid: str, label: str) -> str | None:
        rows = self._q("select proof from tasks where job_id = ? and label = ?", (jid, label))
        return rows[0]["proof"] if rows else None

    def update_task(self, jid: str, label: str, **fields) -> None:
        if "result" in fields and fields["result"] is not None:
            fields["result"] = json.dumps(fields["result"])
        cols = ", ".join(f"{k} = ?" for k in fields)
        self._x(f"update tasks set {cols} where job_id = ? and label = ?",
                (*fields.values(), jid, label))  # fmt: skip

    def set_job_status(self, jid: str, status: str) -> None:
        self._x("update jobs set status = ? where id = ?", (status, jid))

    def unfinished_tasks(self) -> list[tuple[str, str]]:
        """Tasks a stopped server left queued or running, oldest first."""
        return [(r["job_id"], r["label"]) for r in self._q(
            "select t.job_id, t.label from tasks t join jobs j on j.id = t.job_id"
            " where t.finished is null order by j.created, t.position")]  # fmt: skip

    # ── events ────────────────────────────────────────────────────────────────

    def add_event(self, jid: str, label: str | None, event: str, data: dict) -> int:
        return self._x(
            "insert into events (job_id, label, time, event, data) values (?, ?, ?, ?, ?)",
            (jid, label, time.time(), event, json.dumps(data)),
        )

    def events(self, jid: str, after: int = 0, limit: int = 500) -> list[dict]:
        rows = self._q(
            "select * from events where job_id = ? and id > ? order by id limit ?",
            (jid, after, limit),
        )
        return [{"id": r["id"], "label": r["label"], "time": r["time"], "event": r["event"],
                 "data": json.loads(r["data"])} for r in rows]  # fmt: skip

    # ── proofs ────────────────────────────────────────────────────────────────

    def put_proof(self, statement_hash: str, name: str, lean_file: str, proof: str, audit,
                  uses: list[str] | None = None) -> None:  # fmt: skip
        self._x(
            "insert or replace into proofs (statement_hash, name, lean_file, proof, audit, "
            "created, uses) values (?, ?, ?, ?, ?, ?, ?)",
            (statement_hash, name, lean_file, proof, audit, time.time(),
             None if uses is None else json.dumps(uses)),
        )  # fmt: skip

    def proof(self, statement_hash: str) -> dict | None:
        rows = self._q("select * from proofs where statement_hash = ?", (statement_hash,))
        if not rows:
            return None
        out = dict(rows[0])
        out["uses"] = None if out["uses"] is None else json.loads(out["uses"])
        return out

    def logic_usage(self) -> dict:
        """How many kept proofs use each of the program logic's theorems, and how
        many kept proofs used the logic at all, of how many that could."""
        rows = self._q("select uses from proofs where uses is not null")
        counts: dict[str, int] = {}
        using = 0
        for r in rows:
            names = json.loads(r["uses"])
            using += bool(names)
            for n in names:
                counts[n] = counts.get(n, 0) + 1
        ranked = sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))
        return {"proofs": len(rows), "using_logic": using,
                "theorems": [{"name": n, "proofs": c} for n, c in ranked]}  # fmt: skip

    # ── transcripts ───────────────────────────────────────────────────────────

    def transcript_path(self, jid: str, label: str) -> str:
        safe = hashlib.sha256(label.encode()).hexdigest()[:16]
        return os.path.join(self.dir, "transcripts", jid, f"{safe}.json")

    def put_transcript(self, jid: str, label: str, text: str) -> None:
        path = self.transcript_path(jid, label)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(text)

    def transcript(self, jid: str, label: str) -> str | None:
        path = self.transcript_path(jid, label)
        if not os.path.isfile(path):
            return None
        with open(path, encoding="utf-8") as fh:
            return fh.read()
