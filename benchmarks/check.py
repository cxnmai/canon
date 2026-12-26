"""Compare obtaining both reports in separate and combined CLI calls."""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import time


def run(binary, path, *flags):
    result = subprocess.run([binary, "check", *flags, path], capture_output=True)
    if result.returncode not in (0, 1):
        raise RuntimeError((path, result.stderr, result.stdout))
    return result.returncode, result.stdout


def verify(before, after, path):
    plain = run(before, path, "--all")
    structured = run(before, path, "--json")
    code, data = run(after, path, "--json", "--all")
    obj = json.loads(data)
    if (code, obj.pop("report").encode()) != plain:
        raise ValueError(f"{path}: changed report or exit status")
    if (code, obj) != (structured[0], json.loads(structured[1])):
        raise ValueError(f"{path}: changed JSON or exit status")
    if run(after, path, "--all") != plain or run(after, path, "--json") != structured:
        raise ValueError(f"{path}: changed standalone output")
    if run(after, path, "--all", "--json") != (code, data):
        raise ValueError(f"{path}: option order matters")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--runs", type=int, default=7)
    parser.add_argument("--files", nargs="+", type=Path)
    args = parser.parse_args()
    os.environ["NO_COLOR"] = "1"
    paths = args.files or sorted(Path("examples").glob("*.cn"))
    if not paths or args.runs < 0:
        parser.error("run from the repository root with a nonnegative run count")
    for path in paths:
        verify(args.before, args.after, path)
    print(f"Verified {len(paths)} files", flush=True)
    if not args.runs:
        return
    samples = [[], []]
    for trial in range(args.runs):
        for side in (trial % 2, 1 - trial % 2):
            start = time.perf_counter_ns()
            for path in paths:
                if side:
                    run(args.after, path, "--all", "--json")
                else:
                    run(args.before, path, "--all")
                    run(args.before, path, "--json")
            samples[side].append((time.perf_counter_ns() - start) / 1e6)
    for label, values in zip(("separate", "combined"), samples):
        print(f"{label} median {statistics.median(values):.2f} ms",
              "samples (ms)", *(round(v, 2) for v in values))
    print(f"Speedup {statistics.median(samples[0])/statistics.median(samples[1]):.2f}x")


if __name__ == "__main__":
    main()
