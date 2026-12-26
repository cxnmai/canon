"""Inventory production limits and probe boundaries on a supplied Canon binary."""
import argparse
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def inventory():
    # Include inline thresholds as well as named constants for human review.
    pattern = re.compile(r"\bconst [A-Z_]+: [ui]\d*\w* =|(?:[<>]=? |\.take\(|\.min\(|\.max\(|\.truncate\(|\.\.=?)[2-9\d][\d_]*")
    for source in sorted(ROOT.glob("crates/*/src/**/*.rs")):
        if source.name.startswith("tests"):
            continue
        for i, line in enumerate(source.read_text().splitlines(), 1):
            if pattern.search(line) and not line.lstrip().startswith("//"):
                print(f"{source.relative_to(ROOT)}:{i} {line.strip()}")


def probes():
    for k in (4, 10, 100, 10**32):
        yield f"balance-{k}", "check", (
            f"num x: total\nnum y: loss\nnum z: rest\nprem Size: x = {k}\nprem Loss: y = 2\nprem Sum: z + y = x\n"
        )
    for k in (12, 13, 20):
        yield f"count-{k}", "read", f"'a -> bool p: property\nprem P: count x. (p x) >= {k}\n"
    for k in (26, 27, 40):
        names = [f"x{i}" for i in range(k)]
        yield f"distinct-{k}", "read", "".join(f"'a {n}: {n}\n" for n in names) + f"prem D: distinct {' '.join(names)}\n"
    for k in (12, 13, 80):
        names = [f"e{i}" for i in range(k)]
        yield f"event-{k}", "read", "".join(f"{n}: {n}\n" for n in names) + f"prem P: chance ({' and '.join(names)}) = 1%\n"


def run(binary, strict):
    failed = False
    with tempfile.TemporaryDirectory() as root:
        for name, command, source in probes():
            path = Path(root) / (name + ".cn")
            path.write_text(source)
            start = time.monotonic()
            try:
                p = subprocess.run([binary, command, path], capture_output=True, text=True, timeout=30)
                ok = p.returncode == 0 and (command == "read" or "kernel-certified model" in p.stdout)
                detail = "" if ok else (p.stderr or p.stdout).strip()[:200]
            except subprocess.TimeoutExpired:
                ok, detail = False, "timeout"
            print(json.dumps(dict(case=name, passed=ok, seconds=round(time.monotonic()-start, 4), detail=detail)))
            failed |= not ok
    return int(failed and strict)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", nargs="?")
    parser.add_argument("--strict", action="store_true", help="fail on any rejected probe")
    args = parser.parse_args()
    if args.binary:
        raise SystemExit(run(args.binary, args.strict))
    inventory()
