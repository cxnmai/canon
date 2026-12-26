# Verdicts

`canon check` gives every goal one verdict. A verdict is not a grade for
the conclusion. It says how the conclusion stands to your premises: whether
it follows from them, not whether they are true.

There are two kinds of goal, and each has its own verdicts:

- A **deductive** goal asks whether the conclusion follows from the
  premises, with no room for exceptions.
- A **weighed** goal asks what is left standing once rules, exceptions and
  objections have been weighed against each other.

A goal is deductive when no `rule` or `obj` stands above it in the file.
Once one does, every goal below it is weighed. (`canon docs rules` explains
those lines.)

## Deductive verdicts

```cn
rain: it is raining
wet: the street is wet
cold: it is cold
prem Rule: rain => wet
prem Cold: cold => wet
prem Rain: rain
clm Wet: wet
rfte Dry: not wet
rfte Chilly: cold
```

```output check --why
Wet     proved           The street is wet.
  Follows from Rule and Rain.
  Not used: Cold.

Dry     refuted          The street is not wet.
  Its opposite follows from Rule and Rain.
  For example, with every premise true:
    It is raining.
    The street is wet.
    It is not cold.

Chilly  does not follow  It is cold.
  Every premise can be true while it is false, for example if:
    It is raining.
    The street is wet.
    It is not cold.

example.cn: all expectations met.
```

- **proved**: the claim follows from the premises. There is no way for
  every premise to be true and the claim false. `--why` lists the premises
  the proof uses, and the ones it never needed.
- **refuted**: the opposite of the claim follows from the premises. If the
  premises are true, the claim is false.
- **does not follow**: the claim does not follow, and Canon has a
  counterexample: a situation where every premise is true and the
  claim is false. `--why` prints it. This is not a finding that the claim is
  false, only that the premises do not settle it.
- **unknown**: Canon found neither a proof nor a counterexample.

Proofs and counterexamples are checked by a small trusted core before Canon
reports them (`canon docs trust`). A verdict never rests on a guess.

## Unknown

Canon searches for counterexamples among situations with up to three things
of each type. When a claim only fails in a larger situation, or when the
search cannot handle a word, the verdict is `unknown`. `--why` says which:

```cn
'person -> 'person -> bool parent: is a parent of
prem Always: every p. some q. parent q p
prem Never: every p. not parent p p
prem Chain: every p. every q. every r. parent p q and parent q r => parent p r
qstn Children: every p. some q. parent p q
```

```output check --why
Children  unknown  For every p, there is some q such that p is a parent of q.
  Premise consistency unknown: no model with up to 3 thing(s).
  No proof found, and no counterexample with up to 5 thing(s).

example.cn: all expectations met.
```

No finite group of people can have a parent for everyone with nobody their
own ancestor, so every situation Canon tries breaks a premise. The premises
can still all be true in an endless line of ancestors, and the claim is
false in some of them. Canon could not find that, and it could not prove the claim.
`unknown` means exactly this: look further, or add a premise.

A word that takes numbers (`num -> bool`) is the other reason. Canon still
proves what follows, but it cannot search for counterexamples (see
`canon docs limits`).

## When the premises contradict each other

If no situation makes every premise true, every claim follows, and so does
its opposite. A proof from such premises says nothing about the claim.
Canon says so in the verdict:

```cn inconsistent
rain: it is raining
wet: the street is wet
cold: it is cold
prem Rule: rain => wet
prem Cold: cold => wet
prem Rain: rain
prem Dry: not rain
clm Wet: wet
```

```output check --why
Wet  proved, but the premises contradict each other  The street is wet.   ✗ inconsistent premises
  WARNING: premises Rain and Dry contradict each other, so anything follows from the premises; this verdict says nothing about the claim.
  Follows from Rain and Dry.
  Not used: Rule and Cold.

1 warning: run `canon lint example.cn`.
example.cn: some expectations failed.
```

The deduction still holds in classical logic. A contradiction makes
`clm` and `rfte` fail, even if the matching conclusion can be derived.
A `qstn` reports the conflict without imposing an expectation.

## Checking consistency

Canon checks the premises for each goal and reading, including the
assumptions behind earlier claims named in `from`. Defeasible rules are
not treated as facts. A conflict outside the selected premises can still
trigger a lint warning without invalidating the goal.

- `consistent` means the kernel certified a model. A counterexample to
  the claim also witnesses consistency of its premises.
- `inconsistent` means Canon proved a contradiction.
- `unknown` means neither search succeeded. Canon flags this uncertainty
  and still evaluates the goal's expectation on its own merits.

Before writing a goal, run `canon check FILE` on the premises alone.
Each reading must have a certified model for the check to pass. Use
`--proof` to see the assignments. The JSON object has an empty `goals`
array and a `premise_checks` array with the premise labels, consistency,
details and assignments for each reading.

## How sure

When some premises carry a confidence (`prem Rain (90%): rain`), a proved
claim says how sure you can be of it:

- **proved, at least 80% sure**: even in the worst case the uncertain
  premises allow, the claim is at least this likely.
- **proved, but the confidences give no lower bound**: the doubts of the
  premises the proof needs add up to 100% or more, so nothing can be
  promised.

These are still proofs: the claim follows from the premises. The percentage
is about the premises. `canon docs confidence` has the rule.

## Weighed verdicts

```cn
bird: Tweety is a bird
penguin: Tweety is a penguin
flies: Tweety flies
swims: Tweety swims
prem Bird: bird
prem Penguin: penguin
rule Birds: bird => flies
rule Penguins: penguin => not flies
qstn Clash: flies
rfte Swims: swims
pref Penguins over Birds
clm Grounded: not flies
rfte Flies: flies
```

```output check --why
Clash     undecided    Tweety flies.
  Undecided: arguments for and against it stand off, and no preference settles them.
  Lines of support: via Birds: contested by Bird + Penguin + Penguins.

Swims     unsupported  Tweety swims.
  Unsupported: nothing stated supports it; its opposite is not accepted either.

Grounded  accepted     It is not the case that Tweety flies.
  Accepted: 1 line of support stands.

Flies     rejected     Tweety flies.
  Rejected: its opposite is accepted, resting on Penguin and Penguins; every line of support is taken out.
  Lines of support: via Birds: taken out by Bird + Penguin + Penguins.

1 warning: run `canon lint example.cn`.
example.cn: all expectations met.
```

- **accepted**: a line of reasoning for the claim stands, and nothing
  accepted stands against it.
- **rejected**: the opposite of the claim is accepted, and every line of
  support for the claim is taken out.
- **unsupported**: nothing accepted supports the claim, and its opposite is
  not accepted either. Nothing was said for or against it. The warning
  above is the same fact: no earlier line mentions `swims`.
- **undecided**: arguments for and against it stand off and no preference
  settles them.

The first goal, `Clash`, is undecided because it sees only the lines above
it, and the preference comes below. `Grounded` and `Flies` see the
preference. `--why` names the lines of support and which objections matter;
`canon docs rules` explains how they are weighed.

An accepted claim is not a proof. It stands as long as the rules and
exceptions it rests on stand, and `--questions` lists what could still
overturn it.

## Expectations and exit status

The keyword on a goal says what you expect, and `check` compares:

| Goal | Met by | Not met by |
|---|---|---|
| `clm` | proved, accepted | everything else |
| `rfte` | refuted, does not follow, rejected, unsupported | proved, unknown, accepted, undecided |
| `qstn` | any verdict | nothing |

`rfte` is short for refute: a goal you expect not to follow. An unknown or
undecided goal does not meet it, since neither says the claim fails.

A goal that misses its expectation is marked on its row, for example
`✗ expected to follow (clm)`, and the last line says so:

```text
Early  does not follow  It is cold.   ✗ expected to follow (clm)
  Every premise can be true while it is false, for example if:
    It is raining.
    The street is wet.
    It is not cold.

g1.cn: some expectations failed.
```

The exit status is 0 when every goal meets its expectation, 1 when some
goal does not, and 2 when the file cannot be read or has an error. A file
without goals returns 1 for inconsistent or unverified premises. Lint
warnings alone do not change the status.

## Verdicts for programs

`canon check --json FILE` prints the same results as one JSON object: each
goal with its verdict, `consistency`, whether it met its expectation, the premises it
rests on and the counterexample. The exit status is the same, and a file
that does not load gives an object with an `error`. The format is marked
`unstable`: it may change while Canon is young.

Use `canon check --all --json FILE` to get both formats in one pass. The
extra `report` field contains the uncoloured output of `canon check --all`,
including its final newline. Input errors still return the error object.

## What a revision changed

`canon diff OLD NEW` compares two versions of an argument. It matches lines
by label and lists those added, removed and changed; then the goals whose
verdict moved, and the changed line that moved it (the one that, put back
as it was, brings the old verdict back):

```text
Lines:
  ~ prem Rain: rain or snow
      was: prem Rain: rain
Verdicts:
  Wet: proved -> does not follow, because of Rain
```

A change in confidence, a conditional proof or a contradiction warning
can change the displayed verdict even when both versions say `proved`.
Canon tries undoing up to 24 changed lines per verdict.

The exit status is 0 when no verdict moved, 1 when one did, and 2 when a
file cannot be read.

## See also

- `canon docs goals`: `prem`, `clm`, `rfte`, `qstn`
- `canon docs rules`: rules, exceptions, objections and preferences
- `canon docs confidence`: how sure a conclusion can be
- `canon docs readings`: a goal checked under several readings
- `canon docs limits`: what Canon cannot search or decide
