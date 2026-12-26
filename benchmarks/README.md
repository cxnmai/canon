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

# Checking arguments faster

`speed.py` compares two builds on real arguments: the 15 files of
`examples/` and the 118 runnable snippets of the language docs (`--docs`).
It first requires `check --all --json`, `check --why`, `check` and `lint` to
give the same bytes and exit code on every file, then times each file on both
builds in turn, alternating which goes first.

```sh
base=$(mktemp -d)
git archive e9e3cd8 | tar -x -C "$base"
(cd "$base" && cargo build --locked --release -p canon-cli)
cargo build --locked --release -p canon-cli
before="$base/target/release/canon"
after=target/release/canon
python3 benchmarks/speed.py "$before" "$after" --runs 0         # compare outputs only
python3 benchmarks/speed.py "$before" "$after" --raw
python3 benchmarks/speed.py "$before" "$after" --raw --docs
```

## Results

Linux x86-64, Intel Xeon at 2.10 GHz, 4 CPUs, Rust 1.100.1, release builds,
wall time of one process including startup. Baseline `e9e3cd8`, the
single-pass change above. All 532 outputs were identical. The host is
shared: single samples of the short files vary by up to a factor of two.

Examples:

`check --all --json`, median of 3 (ms)

| File | Before | After | Speedup |
| --- | ---: | ---: | ---: |
| rates | 14292.8 | 1112.9 | 12.84× |
| triage | 4427.3 | 283.9 | 15.59× |
| chances | 2528.9 | 155.6 | 16.25× |
| duties | 413.4 | 61.0 | 6.78× |
| groups | 345.9 | 33.8 | 10.22× |
| numbers | 285.3 | 33.1 | 8.61× |
| gap | 59.7 | 14.2 | 4.22× |
| schemes | 55.4 | 12.1 | 4.57× |
| readings | 44.1 | 8.9 | 4.94× |
| confidence | 23.4 | 6.5 | 3.63× |
| debate | 17.0 | 7.0 | 2.41× |
| design | 16.6 | 7.4 | 2.26× |
| follows | 15.8 | 4.6 | 3.45× |
| presumably | 10.2 | 4.5 | 2.28× |
| define | 5.1 | 2.3 | 2.24× |
| all 15 | 22111.9 | 1719.4 | 12.86× |

The docs' arguments, twelve slowest:

`check --all --json`, median of 3 (ms)

| File | Before | After | Speedup |
| --- | ---: | ---: | ---: |
| limits-7 | 24627.1 | 1228.4 | 20.05× |
| numbers-5 | 19204.0 | 1900.7 | 10.10× |
| mistakes-6 | 7168.7 | 568.0 | 12.62× |
| mistakes-1 | 5019.5 | 430.5 | 11.66× |
| chances-1 | 4745.7 | 441.3 | 10.75× |
| chances-7 | 4614.8 | 296.1 | 15.58× |
| formulas-3 | 3740.5 | 568.5 | 6.58× |
| chances-5 | 3562.0 | 363.0 | 9.81× |
| mistakes-0 | 3375.2 | 347.6 | 9.71× |
| chances-0 | 2584.9 | 151.9 | 17.02× |
| chances-2 | 2482.5 | 225.0 | 11.03× |
| numbers-4 | 1776.8 | 189.2 | 9.39× |
| all 118 | 93154.5 | 8000.9 | 11.64× |

No example was slower. Two snippets of about 2 ms, `confidence-3` and
`words-4`, had slower medians here; over 100 alternated runs they took 1.85
and 1.66 ms before, 1.80 and 1.62 ms after, so files that small gain nothing
that matters.

Peak resident memory grows by the theorems kept: 10.6 to 14.4 MiB on
`rates`, 8.4 to 11.7 MiB on the docs' `numbers-5`, unchanged at 15.2 MiB on
`limits-7`.

## Where the time went

Each stage added to the ones before it, median of 3 in ms. (The `rates`
baseline is from the table above.)

| Stage | rates | triage | chances | numbers |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 14293 | 4490 | 2527 | 303 |
| Kernel: nodes know their hash, whether anything in them can change, and where they were checked | 6572 | 1824 | 818 | 111 |
| Rules proved once as a schema, then instantiated | 4835 | 1151 | 614 | 60 |
| Sums, truth values, linear facts and refutations remembered | 2555 | 446 | 167 | 46 |
| Numerals read without allocating, no proofs that nothing changed, equality by hash | 1214 | 326 | 174 | 38 |
| Whole proof searches remembered, cheaper tableau branches | 1144 | 307 | 159 | 27 |

What profiling and counting calls showed on the baseline:

- The kernel walked every term in full to check it, substitute in it or list
  its variables, though most of it had been checked before and held nothing
  to replace.
- `sym`, `mp`, `conj`, `spec` and the like rebuilt the same derivation from
  definitions on every call.
- On `rates`, 288,876 evaluations of arithmetic asked 2,723 distinct
  questions, and 4,646 evaluations of truth values asked 558.
- On the docs' `numbers-5` and `limits-7`, reports asked for whole proofs
  they had already searched for.

What is left is spread thin: on the two slowest snippets about a quarter of
the instructions are memory allocation and no function takes a tenth.

## Raw samples

Milliseconds, in trial order.

```text
rates before 14389.7 14292.8 13380.2
rates after 1112.9 1044.2 1120.8
triage before 4220.9 4427.3 4695.6
triage after 384.4 283.9 243.9
chances before 2528.9 2091.8 2585.3
chances after 125.5 156.5 155.6
duties before 414.2 411.2 413.4
duties after 92.0 45.7 61.0
groups before 307.9 345.9 352.0
groups after 33.7 33.8 34.1
numbers before 283.1 298.6 285.3
numbers after 31.2 33.4 33.1
gap before 53.4 59.7 70.3
gap after 11.7 14.2 14.7
schemes before 58.8 53.4 55.4
schemes after 12.1 11.4 18.1
readings before 62.1 42.6 44.1
readings after 10.4 8.9 7.1
confidence before 23.0 23.4 28.6
confidence after 6.5 9.2 5.5
debate before 16.8 17.0 21.2
debate after 5.8 7.1 7.0
design before 16.6 16.9 16.6
design after 7.5 5.7 7.4
follows before 13.1 15.8 16.6
follows after 3.8 4.9 4.6
presumably before 9.9 10.2 10.2
presumably after 4.4 6.6 4.5
define before 4.2 5.1 5.1
define after 2.3 2.3 2.3

limits-7 before 24627.1 25182.9 23503.1
limits-7 after 1228.4 1309.6 1173.5
numbers-5 before 19494.1 19204.0 18506.9
numbers-5 after 1900.7 1656.7 1903.0
mistakes-6 before 8114.3 7168.7 7030.1
mistakes-6 after 583.0 517.8 568.0
mistakes-1 before 5391.9 5019.5 4800.6
mistakes-1 after 433.4 430.5 418.7
chances-1 before 4745.7 4725.0 4895.0
chances-1 after 408.8 457.2 441.3
chances-7 before 4614.8 4907.3 4018.7
chances-7 after 284.6 316.5 296.1
formulas-3 before 3740.5 3627.5 3828.8
formulas-3 after 567.3 585.3 568.5
chances-5 before 3260.0 3562.0 3691.2
chances-5 after 400.5 359.0 363.0
mistakes-0 before 3362.8 3375.2 3475.1
mistakes-0 after 387.0 347.6 327.9
chances-0 before 2765.8 2515.9 2584.9
chances-0 after 151.9 161.0 134.7
chances-2 before 2482.5 2230.7 2577.3
chances-2 after 225.0 207.7 244.3
numbers-4 before 1772.0 1998.2 1776.8
numbers-4 after 263.0 154.1 189.2
```

## Limit inventory and boundary probes

Run `python3 benchmarks/limits.py` for a source index of candidate constants and inline cutoffs. This lexical scan includes incidental numbers and misses computed limits. Review changes against the following map of the initial implementation at 410d59e. Numbers here describe that baseline.

| Area | Source under crates | Pressure and effect |
| --- | --- | --- |
| Safety | canon-kernel term/type depth 2000, canon-syntax parser nesting 2500 | Recursion and stack. Keep guards until traversal is iterative. |
| Representation | canon-syntax percent 30 digits, canon-logic arithmetic and chance | Fixed-width intermediates. Reject overflow or abandon a tactic. Wider search cannot fix it. |
| Expansion | canon-logic count 12 and distinct 26 | Pairwise comparisons grow quadratically. Charge generated work before constructing terms. |
| Event grouping | canon-logic chance 12 atoms, 32 cases, 400 terms | Full truth tables are exponential. Only distinguishable cases need weights. |
| Input alternatives | canon-cli load 16 reading combinations, 64 automatic and 1024 explicit instances | Combinatorial expansion. Preserve coverage of all required readings. |
| Models | canon-cli main and deductive domains 3 and 5, apart 8. canon-audit lib 2²² ground variables, 3000 on wider searches, binder top 60, 4096 number samples | Incomplete search. Failure to certify a model leaves consistency open. |
| Arithmetic | canon-logic linear 3000 rows and 60000 combinations, arith multiplication cost and instances, over_numbers depth 6 | Elimination, proof growth and instantiation. Prefer solving before sampling. |
| Deduction | canon-logic auto, tableau, intuit, rewrite and count | Truth tables, branch splits, depth, fuel and witness enumeration. An exhausted tactic can yield to another. |
| Analysis | canon-audit supports and canon-argue 32 calls each, bridges 400 candidates, canon-cli bounds, diff, lint | Optional findings may be incomplete even when a verdict is certified. |
| Performance | canon-logic schema cache, arith remembered values, linear subsumption, kernel shallow types | Cache sizes and algorithm switches are separate from user input constraints. |

Run `python3 benchmarks/limits.py target/release/canon` for one JSON record per probe. Add `--strict` to require every probe to pass. Compare the same build profile on the same machine. Timings include process startup. The balance cases require a certified model. Other probes measure loading and rendering only, so passing does not imply tractable proof search.

At 410d59e only balance 4, count 12, distinct 26 and event 12 passed. Larger balances returned unknown and the other seven inputs failed to load. Keep these failure modes separate from logical refutations.
