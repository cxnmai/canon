"""Compare two canon binaries on the example files and the docs' arguments.

First every output must be byte-identical, exit codes included. Then each file
is timed on both binaries in turn, alternating which goes first, one process
at a time. Prints the median of each file and of the whole pass.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile
import time

VERIFIED = (["check", "--all", "--json"], ["check", "--why"], ["check"], ["lint"])


def run(binary, path, command):
    result = subprocess.run([binary, *command, path], capture_output=True)
    return result.returncode, result.stdout, result.stderr


def snippets(directory):
    """Every runnable `cn` snippet of the language docs, each in a file."""
    paths = []
    for page in sorted(Path("crates/canon-cli/docs").glob("*.md")):
        found = re.findall(r"^```cn(?: inconsistent)?\n(.*?)^```$", page.read_text(), re.S | re.M)
        for i, text in enumerate(found):
            path = Path(directory) / f"{page.stem}-{i}.cn"
            path.write_text(text)
            paths.append(path)
    return paths


def verify(args, paths):
    def same(job):
        path, command = job
        if run(args.before, path, command) != run(args.after, path, command):
            raise ValueError(f"{path}: `{' '.join(command)}` changed")

    jobs = [(p, c) for p in paths for c in VERIFIED]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(same, jobs))
    print(f"Verified {len(jobs)} outputs of {len(paths)} files", flush=True)


def measure(args, paths):
    times = {p: ([], []) for p in paths}
    for trial in range(args.runs):
        for path in paths:
            for side in (trial % 2, 1 - trial % 2):
                start = time.perf_counter_ns()
                run((args.before, args.after)[side], path, args.command.split())
                times[path][side].append((time.perf_counter_ns() - start) / 1e6)
    return times


def row(name, before, after):
    b, a = statistics.median(before), statistics.median(after)
    print(f"| {name} | {b:.1f} | {a:.1f} | {b / a:.2f}× |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--docs", action="store_true", help="the docs' arguments instead of examples/")
    parser.add_argument("--command", default="check --all --json", help="what to time")
    parser.add_argument("--top", type=int, default=20, help="files listed, slowest baseline first")
    parser.add_argument("--raw", action="store_true", help="also print every sample of the listed files")
    parser.add_argument("--files", nargs="+", type=Path)
    args = parser.parse_args()
    args.before, args.after = args.before.resolve(), args.after.resolve()
    os.environ["NO_COLOR"] = "1"
    with tempfile.TemporaryDirectory() as directory:
        paths = args.files or (snippets(directory) if args.docs else sorted(Path("examples").glob("*.cn")))
        if not paths or args.runs < 0:
            parser.error("run from the repository root with a nonnegative run count")
        verify(args, paths)
        if not args.runs:
            return
        times = measure(args, paths)
    print(f"\n`{args.command}`, median of {args.runs} (ms)\n\n| File | Before | After | Speedup |\n| --- | ---: | ---: | ---: |")
    order = sorted(paths, key=lambda p: -statistics.median(times[p][0]))
    for path in order[:args.top]:
        row(path.stem, *times[path])
    row(f"all {len(paths)}", *([sum(t) for t in zip(*(times[p][side] for p in paths))] for side in (0, 1)))
    slower = [p.stem for p in paths if statistics.median(times[p][1]) > statistics.median(times[p][0])]
    print(f"\nSlower: {', '.join(slower) or 'none'}")
    if args.raw:
        print()
        for path in order[:args.top]:
            for label, samples in zip(("before", "after"), times[path]):
                print(f"{path.stem} {label}", *(round(s, 1) for s in samples))


if __name__ == "__main__":
    main()
