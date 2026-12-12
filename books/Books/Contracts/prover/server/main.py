"""contracts-server: prove the contracts in uploaded Ruby programs, over HTTP.

    bin/contracts-server                         # localhost:8642, data in ./contracts-data
    bin/contracts-server --tokens tokens.txt --host 0.0.0.0
    bin/contracts-server --allow-agent           # also ask Claude for proofs

The server runs no uploaded code natively: programs are only parsed, run on the
model (an interpreter written in Lean with no real input or output), and stated
and proved in Lean, where a proof may not contain anything that runs code. The
agent, when allowed, uses the Anthropic credentials the SDK finds in the
server's environment (`ant auth login`, or ANTHROPIC_API_KEY); clients never
send any.
"""

from __future__ import annotations

import argparse
import ipaddress
import logging
import signal
import sys
import threading

from .. import lean
from .http import make_server, read_tokens
from .service import Config, Service


def _loopback(host: str) -> bool:
    if host == "localhost":
        return True
    try:
        return ipaddress.ip_address(host).is_loopback
    except ValueError:
        return False


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="contracts-server", description=__doc__.split("\n\n")[0])
    ap.add_argument("--data", default="contracts-data", help="where snapshots and results live")
    ap.add_argument("--host", default="127.0.0.1")
    ap.add_argument("--port", type=int, default=8642)
    ap.add_argument("--workers", type=int, default=2, help="contracts worked on at once")
    ap.add_argument("--lean-jobs", type=int, default=2, help="Lean processes at once")
    ap.add_argument("--tokens", help="file of `name token` lines; required off localhost")
    ap.add_argument("--allow-agent", action="store_true", help="let jobs ask Claude for proofs")
    ap.add_argument("--max-turns", type=int, default=60, help="the most turns a job may ask for")
    args = ap.parse_args(argv)

    tokens = read_tokens(args.tokens) if args.tokens else None
    if tokens is None and not _loopback(args.host):
        ap.error("listening beyond localhost needs --tokens")
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    lean.set_lean_slots(args.lean_jobs)
    service = Service(Config(data_dir=args.data, workers=args.workers,
                             allow_agent=args.allow_agent, max_turns=args.max_turns))  # fmt: skip
    service.start()
    server = make_server(service, args.host, args.port, tokens)
    # shutdown() waits for serve_forever() to return, so it must not run on its thread.
    signal.signal(signal.SIGTERM, lambda *_: threading.Thread(target=server.shutdown).start())
    host, port = server.server_address[:2]
    print(f"contracts-server on http://{host}:{port}/ (data in {service.store.dir})", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
        service.stop()
    return 0


if __name__ == "__main__":
    sys.exit(main())
