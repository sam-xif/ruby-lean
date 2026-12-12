"""The contract server on HTTP: a JSON API under /v1, and a page per snapshot.

    POST   /v1/snapshots                         {"files": {path: text}} → the snapshot
    GET    /v1/snapshots                         the latest snapshots
    GET    /v1/snapshots/{id}                    the snapshot's files
    GET    /v1/snapshots/{id}/contracts?entry=   the contracts the program states
    POST   /v1/snapshots/{id}/jobs               {"entry", "contracts", "mode", "proofs", "options"}
    GET    /v1/snapshots/{id}/jobs               the snapshot's jobs, newest first
    GET    /v1/jobs/{id}                         a job and its tasks
    GET    /v1/jobs/{id}/events?after=N          what happened since event N
    DELETE /v1/jobs/{id}                         cancel
    GET    /v1/jobs/{id}/contracts/{label}/lean        the proved Lean file
    GET    /v1/jobs/{id}/contracts/{label}/transcript  the agent's conversation
    GET    /v1/proofs/{statement_hash}           a proof the server keeps
    GET    /v1/logic-usage                       which program-logic theorems kept proofs use
    GET    /v1/health                            the server's commit, toolchain and settings
    GET    /v1/runtime                           the contracts runtime (runtime/contracts.rb)
    GET    /, /snapshots/{id}, /playground       the web page

With tokens configured every /v1 request needs `Authorization: Bearer <token>`;
the page asks for a token and keeps it in the browser.
"""

from __future__ import annotations

import hmac
import json
import os
import re
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, unquote, urlsplit

from ..paths import CONTRACTS
from .service import Service
from .store import BadRequest

WEB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "web")
RUNTIME = os.path.join(CONTRACTS, "runtime", "contracts.rb")
MAX_BODY = 32 << 20


def read_tokens(path: str) -> dict[str, str]:
    """`name token` per line; blank lines and `#` comments are skipped."""
    tokens = {}
    with open(path) as fh:
        for line in fh:
            line = line.split("#", 1)[0].strip()
            if line:
                name, token = line.split()
                tokens[token] = name
    return tokens


class Handler(BaseHTTPRequestHandler):
    service: Service
    tokens: dict[str, str] | None = None
    server_version = "contract-server/1"

    ROUTES = (
        ("GET", r"/v1/health", "health"),
        ("GET", r"/v1/runtime", "runtime"),
        ("POST", r"/v1/snapshots", "post_snapshot"),
        ("GET", r"/v1/snapshots", "get_snapshots"),
        ("GET", r"/v1/snapshots/(?P<sid>[0-9a-f]+)", "get_snapshot"),
        ("GET", r"/v1/snapshots/(?P<sid>[0-9a-f]+)/contracts", "get_contracts"),
        ("POST", r"/v1/snapshots/(?P<sid>[0-9a-f]+)/jobs", "post_job"),
        ("GET", r"/v1/snapshots/(?P<sid>[0-9a-f]+)/jobs", "get_jobs"),
        ("GET", r"/v1/jobs/(?P<jid>[0-9a-f]+)", "get_job"),
        ("DELETE", r"/v1/jobs/(?P<jid>[0-9a-f]+)", "delete_job"),
        ("GET", r"/v1/jobs/(?P<jid>[0-9a-f]+)/events", "get_events"),
        ("GET", r"/v1/jobs/(?P<jid>[0-9a-f]+)/contracts/(?P<label>[^/]+)/lean", "get_lean"),
        (
            "GET",
            r"/v1/jobs/(?P<jid>[0-9a-f]+)/contracts/(?P<label>[^/]+)/transcript",
            "get_transcript",
        ),
        ("GET", r"/v1/proofs/(?P<h>[0-9a-f]{64})", "get_proof"),
        ("GET", r"/v1/logic-usage", "get_logic_usage"),
        ("GET", r"/", "page"),
        ("GET", r"/snapshots/(?P<sid>[0-9a-f]+)", "page"),
        ("GET", r"/playground", "page"),
    )

    # ── dispatch ──────────────────────────────────────────────────────────────

    def do_GET(self) -> None:
        self._dispatch("GET")

    def do_POST(self) -> None:
        self._dispatch("POST")

    def do_DELETE(self) -> None:
        self._dispatch("DELETE")

    def log_message(self, fmt: str, *args) -> None:
        if os.environ.get("CONTRACTS_SERVER_QUIET") != "1":
            super().log_message(fmt, *args)

    def _dispatch(self, method: str) -> None:
        url = urlsplit(self.path)
        self.query = {k: v[-1] for k, v in parse_qs(url.query).items()}
        path = url.path.rstrip("/") or "/"
        matched_path = False
        for m, pattern, name in self.ROUTES:
            match = re.fullmatch(pattern, path)
            if not match:
                continue
            matched_path = True
            if m != method:
                continue
            if path.startswith("/v1/") and not self._authorized():
                return self._json({"error": "a valid bearer token is required"},
                                  HTTPStatus.UNAUTHORIZED)  # fmt: skip
            args = {k: unquote(v) for k, v in match.groupdict().items()}
            try:
                return getattr(self, name)(**args)
            except BadRequest as e:
                return self._json({"error": str(e)}, HTTPStatus.BAD_REQUEST)
            except KeyError as e:
                return self._json({"error": str(e.args[0]) if e.args else "not found"},
                                  HTTPStatus.NOT_FOUND)  # fmt: skip
        status = HTTPStatus.METHOD_NOT_ALLOWED if matched_path else HTTPStatus.NOT_FOUND
        self._json({"error": f"{method} {path}: {status.phrase.lower()}"}, status)

    def _authorized(self) -> bool:
        if self.tokens is None:
            self.client_name = None
            return True
        header = self.headers.get("Authorization", "")
        given = header[7:] if header.startswith("Bearer ") else ""
        for token, name in self.tokens.items():
            if hmac.compare_digest(given.encode(), token.encode()):
                self.client_name = name
                return True
        return False

    def _body(self) -> dict:
        length = int(self.headers.get("Content-Length") or 0)
        if length > MAX_BODY:
            raise BadRequest(f"the request body is larger than {MAX_BODY} bytes")
        try:
            body = json.loads(self.rfile.read(length) or b"{}")
        except json.JSONDecodeError as e:
            raise BadRequest(f"the body is not JSON: {e}") from None
        if not isinstance(body, dict):
            raise BadRequest("the body is a JSON object")
        return body

    def _send(self, data: bytes, content_type: str, status=HTTPStatus.OK) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        self.wfile.write(data)

    def _json(self, obj, status=HTTPStatus.OK) -> None:
        self._send(json.dumps(obj, indent=1).encode(), "application/json", status)

    def _text(self, text: str | None, what: str) -> None:
        if text is None:
            return self._json({"error": f"no {what}"}, HTTPStatus.NOT_FOUND)
        self._send(text.encode(), "text/plain; charset=utf-8")

    # ── handlers ──────────────────────────────────────────────────────────────

    def health(self) -> None:
        c = self.service.config
        self._json({"ok": True, **self.service.version, "agent": c.allow_agent,
                    "workers": c.workers, "max_turns": c.max_turns})  # fmt: skip

    def runtime(self) -> None:
        with open(RUNTIME, encoding="utf-8") as fh:
            self._send(fh.read().encode(), "text/plain; charset=utf-8")

    def post_snapshot(self) -> None:
        snap = self.service.create_snapshot(self._body())
        self._json(snap, HTTPStatus.CREATED if snap["new"] else HTTPStatus.OK)

    def get_snapshots(self) -> None:
        self._json(self.service.snapshots())

    def get_snapshot(self, sid: str) -> None:
        self._json(self.service.snapshot(sid))

    def get_contracts(self, sid: str) -> None:
        entry = self.query.get("entry")
        if not entry:
            raise BadRequest("?entry= names the program's entry file")
        self._json(self.service.contracts(sid, entry))

    def post_job(self, sid: str) -> None:
        self._json(self.service.create_job(sid, self._body(), self.client_name),
                   HTTPStatus.ACCEPTED)  # fmt: skip

    def get_jobs(self, sid: str) -> None:
        self._json(self.service.jobs_for(sid))

    def get_job(self, jid: str) -> None:
        self._json(self.service.job(jid))

    def delete_job(self, jid: str) -> None:
        self._json(self.service.cancel(jid))

    def get_events(self, jid: str) -> None:
        try:
            after = int(self.query.get("after", "0"))
        except ValueError:
            raise BadRequest("?after= is an event number") from None
        self._json(self.service.events(jid, after))

    def get_lean(self, jid: str, label: str) -> None:
        self._text(self.service.lean_file(jid, label), "proved Lean file for this contract")

    def get_transcript(self, jid: str, label: str) -> None:
        text = self.service.transcript(jid, label)
        if text is None:
            return self._json({"error": "no transcript for this contract"}, HTTPStatus.NOT_FOUND)
        self._send(text.encode(), "application/json")

    def get_proof(self, h: str) -> None:
        self._json(self.service.proof(h))

    def get_logic_usage(self) -> None:
        self._json(self.service.logic_usage())

    def page(self, sid: str | None = None) -> None:
        with open(os.path.join(WEB, "index.html"), "rb") as fh:
            self._send(fh.read(), "text/html; charset=utf-8")


def make_server(service: Service, host: str, port: int, tokens: dict[str, str] | None):
    handler = type("BoundHandler", (Handler,), {"service": service, "tokens": tokens})
    server = ThreadingHTTPServer((host, port), handler)
    server.daemon_threads = True
    return server
