# Getting both check reports

Use `canon check --all --json examples/follows.cn` when a caller needs
structured results and the full explanation. Save the decoded `report`
string directly to preserve its trailing newline. Errors still use the
existing JSON error object. A caller that needs only one format can keep
using its current command.

## Reproduce the comparison

Run from the repository root with Python 3, Git and the pinned Rust toolchain.
Use separate build directories so that each binary comes from its own tree.

```sh
base=$(mktemp -d)
git archive c4491f6e309b945859684a95c85d79fd9e700412 | tar -x -C "$base"
(cd "$base" && cargo build --locked --release -p canon-cli)
cargo build --locked --release -p canon-cli
before="$base/target/release/canon"
after=target/release/canon
python3 benchmarks/check.py "$before" "$after" --runs 0
python3 benchmarks/check.py "$before" "$after" --runs 7 --files examples/follows.cn examples/readings.cn examples/debate.cn examples/numbers.cn examples/schemes.cn
python3 benchmarks/check.py "$before" "$after" --runs 3 --files examples/chances.cn
```

The first command with `--runs 0` checks all public examples, including
the slower `rates.cn`. Verification also warms up the selected workload.
It checks exit codes, the report bytes, parsed JSON after removing `report`,
both flag orders, and each standalone output against the baseline.

Each sample times one pass over the selected files. The baseline runs
`--all` and `--json` separately per file. The candidate runs both flags
together. The harness alternates which side runs first and measures wall
time including startup and captured output. The ratio divides the baseline
median by the combined median. It measures the two-output workflow only.

## Profile with Rust hotpath

```sh
python3 benchmarks/hotpath.py c4491f6 examples/follows.cn examples/chances.cn
python3 benchmarks/hotpath.py HEAD examples/follows.cn examples/chances.cn
```

The script builds a temporary archive of a local revision, instruments
selected Rust functions with hotpath 0.34.0, and prints a table after each
command. It requires `tar` and access to the profiling dependencies. The
metrics server is disabled. On the baseline, combining flags produced
only JSON, so compare the first two baseline tables with the third
candidate table. Function times are inclusive and overlap. Keep these
builds separate from elapsed-time measurements.

## Measurements

Linux x86-64 on an Intel Xeon Platinum 8573C with a two-CPU quota,
Rust 1.101.0, uninstrumented release builds. Baseline `c4491f6` and
candidate `ae6a1a4` were run in the same workspace with local builds paused.

| Workload | Samples per side | Separate median | Combined median | Speedup |
| --- | ---: | ---: | ---: | ---: |
| follows, readings, debate, numbers, schemes | 7 | 1527.72 ms | 1053.34 ms | 1.45× |
| chances | 3 | 9790.37 ms | 5763.33 ms | 1.70× |

Wall time varied on this shared host, particularly for the short runs.
Treat the ratios as indicative. Raw times in milliseconds follow in trial order.

```text
five files, separate   1127.34 1111.89 1108.18 1777.61 2082.45 1761.88 1527.72
five files, combined    772.66  797.41  785.94 1053.34 1504.11 1611.75 1173.92
chances, separate      7053.47 9790.37 10037.11
chances, combined      4863.28 6599.79  5763.33
```

### What hotpath found

The baseline columns count calls in the two original processes. The last
column counts calls in a single combined process.

| File | Function | Text | JSON | Combined |
| --- | --- | ---: | ---: | ---: |
| follows | `Logic::prove` | 15 | 5 | 15 |
| follows | `canon_audit::find` | 9 | 0 | 9 |
| chances | `Logic::prove` | 27 | 14 | 27 |
| chances | `canon_audit::find` | 8 | 1 | 8 |
| chances | `chance::solve` | 8 | 1 | 8 |

Each combined invocation ran `check::rows` and `lint::lint` once.
On `chances.cn`, `Logic::prove` accounted for 94% and 96% of the two
baseline profiles and 92% of the combined profile. Reusing the rows
eliminates 14 proof calls while preserving all three audit reports.
For this input, further investigation should start inside `Logic::prove`.
