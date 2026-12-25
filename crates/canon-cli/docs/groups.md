# Groups

"Four in five teachers vote." That is a rate for a group, and it says
something about each member without being certain of any: Ann is a
teacher, so she probably votes. Canon turns such a rate into an uncertain
premise about each named person, so you get verdicts like "proved, at
least 80% sure".

## A rate for a group

`chance x. (A given B)` says how often `A` holds among the things where `B`
does: among teachers, a picked one votes 80% of the time. The `x.` after
`chance` names the thing picked; what type `x` has is worked out from how
the statement uses it, as in `every x.` (`canon docs formulas`).

```cn
'person ann: Ann
'person bo: Bo
'person -> bool teacher: is a teacher
'person -> bool retired: is retired
'person -> bool votes: votes
prem Most: chance x. (votes x given teacher x) = 80%
  "Four in five teachers vote."
prem Fewer: chance x. (votes x given teacher x and retired x) = 30%
prem Ann: teacher ann
prem Bo: teacher bo and retired bo
clm AnnVotes: votes ann
clm BoAbstains: not votes bo
rfte BoVotes: votes bo
```

## Applied to named things

Canon applies each rate to every thing of that type the file names, as an
uncertain premise. `canon read` shows them, labelled with the premise and
the thing:

```output read
line 6   prem Most                  The chance that a person who is a teacher votes is 80%.
                                    source: "Four in five teachers vote."
line 6   prem Most:ann (80% sure)   If Ann is a teacher, then Ann votes.
line 6   prem Most:bo (80% sure)    If Bo is a teacher, then Bo votes.
line 8   prem Fewer                 The chance that a person who is a teacher and is retired votes is 30%.
                                    not in the source
line 8   prem Fewer:ann (70% sure)  If Ann is a teacher and Ann is retired, then Ann does not vote.
line 8   prem Fewer:bo (70% sure)   If Bo is a teacher and Bo is retired, then Bo does not vote.
line 9   prem Ann                   Ann is a teacher.
                                    not in the source
line 10  prem Bo                    Both Bo is a teacher and Bo is retired.
                                    not in the source
line 11  clm AnnVotes               Ann votes.
line 12  clm BoAbstains             Bo does not vote.
line 13  rfte BoVotes               Bo votes.
built in: prem Chances: chances are shares of the cases there are, and there are some.
```

`Most:ann` is 80% sure and says "if Ann is a teacher, then Ann votes".
Together with `Ann`, that proves `votes ann`, and Adams' rule from
`canon docs confidence` gives the guarantee:

```output check --why
AnnVotes    proved, at least 80% sure  Ann votes.
  Follows from Most:ann and Ann.
  Not in the source: Ann.
  Not used: Fewer and Bo.
  How sure: at least 80%; each premise's doubt counts against it: Most:ann 20%.

BoAbstains  proved, at least 70% sure  Bo does not vote.
  Follows from Fewer:bo and Bo.
  Not in the source: Bo.
  Not used: Most and Ann.
  How sure: at least 70%; each premise's doubt counts against it: Fewer:bo 30%.

BoVotes     refuted                    Bo votes.
  Its opposite follows from Fewer:bo and Bo.
  Not in the source: Bo.
  For example, with every premise true:
    Ann is a teacher, is not retired, and votes.
    Bo is a teacher, is retired, and does not vote.

example.cn: all expectations met.
```

The rate does not say what happens to any one person; the guarantee is
only that Ann votes if the rate holds for her. `Most:ann` is the same kind
of premise as `(80%)` on any other premise, and a rate premise's own
confidence lowers it further:

```cn
'person ann: Ann
'person -> bool teacher: is a teacher
'person -> bool votes: votes
prem Most (90%): chance x. (votes x given teacher x) = 80%
prem Ann: teacher ann
clm AnnVotes: votes ann
```

```output check --why
AnnVotes  proved, at least 70% sure  Ann votes.
  Follows from Most:ann and Ann.
  How sure: at least 70%; each premise's doubt counts against it: Most:ann 30%.

example.cn: all expectations met.
```

A rate above 100% is an error.

## Above and below 50%

Only rates above 50% are applied, and they are applied for the side that
most of the group is on. A rate below 50% says most of the group does
*not* have the property, so it gives the negation:

```cn
'person ann: Ann
'person -> bool teacher: is a teacher
'person -> bool votes: votes
prem Few: chance x. (votes x given teacher x) = 20%
prem Ann: teacher ann
clm AnnAbstains: not votes ann
rfte AnnVotes: votes ann
```

```output check --why
AnnAbstains  proved, at least 80% sure  Ann does not vote.
  Follows from Few:ann and Ann.
  How sure: at least 80%; each premise's doubt counts against it: Few:ann 20%.

AnnVotes     refuted                    Ann votes.
  Its opposite follows from Few:ann and Ann.
  For example, with every premise true:
    Ann is a teacher and does not vote.

example.cn: all expectations met.
```

At exactly 50% nothing is applied: the group does not lean either way, so
Canon concludes nothing about its members.

## Narrower groups

Ann is a teacher, so the rate for teachers applies to her. Bo is a retired
teacher, and the file gives a rate for retired teachers too. The narrower
rate replaces the broader one: knowing more about Bo, Canon uses the rate
that fits him best. So `Fewer` applies to Bo and `Most` does not (see
`Not used: Most` in `BoAbstains` above).

This is decided for each goal, from the lines above it and in its reading
(`canon docs readings`). A goal sees only the lines above it, so the same
rate can apply to a thing for one goal and not for another:

```cn
'person bo: Bo
'person -> bool teacher: is a teacher
'person -> bool retired: is retired
'person -> bool votes: votes
prem Most: chance x. (votes x given teacher x) = 80%
prem Fewer: chance x. (votes x given teacher x and retired x) = 30%
prem Teacher: teacher bo
clm Before: votes bo
prem Retired: retired bo
clm After: not votes bo
```

```output check --why
Before  proved, at least 80% sure  Bo votes.
  Follows from Most:bo and Teacher.
  Not used: Fewer.
  How sure: at least 80%; each premise's doubt counts against it: Most:bo 20%.

After   proved, at least 70% sure  Bo does not vote.
  Follows from Fewer:bo, Teacher and Retired.
  Not used: Most.
  How sure: at least 70%; each premise's doubt counts against it: Fewer:bo 30%.

example.cn: all expectations met.
```

`Before` is checked when all Canon knows is that Bo is a teacher. By
`After` the file says he is retired, and the narrower rate takes over.
Likewise, if a premise has two readings, a goal is checked under each, and
a rate may apply under one reading and not the other.

A group is narrower too when the premises say so. Nothing in "smokes
heavily" contains "smokes", but `In` does the same work:

```cn
'person ann: Ann
'person bo: Bo
'person -> bool smoker: smokes
'person -> bool heavy: smokes heavily
'person -> bool ill: falls ill
prem In: every x. heavy x => smoker x
prem Most: chance x. (ill x given smoker x) = 30%
prem Heavy: chance x. (ill x given heavy x) = 70%
prem Ann: heavy ann
prem Bo: smoker bo
clm AnnIll: ill ann
rfte BoIll: ill bo
```

```output check --why
AnnIll  proved, at least 70% sure  Ann falls ill.
  Follows from Heavy:ann and Ann.
  Not used: In, Most and Bo.
  How sure: at least 70%; each premise's doubt counts against it: Heavy:ann 30%.

BoIll   refuted                    Bo falls ill.
  Its opposite follows from Most:bo and Bo.
  For example, with every premise true:
    Ann smokes, smokes heavily, and falls ill.
    Bo smokes, does not smoke heavily, and does not fall ill.

1 warning: run `canon lint example.cn`.
example.cn: all expectations met.
```

The narrower rate replaces the broader one even when it decides nothing,
at exactly 50%. Then nothing follows either way:

```cn
'person bo: Bo
'person -> bool teacher: is a teacher
'person -> bool retired: is retired
'person -> bool votes: votes
prem Most: chance x. (votes x given teacher x) = 80%
prem Half: chance x. (votes x given teacher x and retired x) = 50%
prem Bo: teacher bo and retired bo
qstn Votes: votes bo
```

```output check
Votes  does not follow  Bo votes.
example.cn: all expectations met.
```

## What `lint` says

`lint` reports two situations that make a rate hard to apply.

If a thing is in the narrower group only through an uncertain premise,
Canon does not apply the broader rate to it either, however unsure the
membership is:

```cn
'person bo: Bo
'person -> bool teacher: is a teacher
'person -> bool retired: is retired
'person -> bool votes: votes
prem Most: chance x. (votes x given teacher x) = 80%
prem Fewer: chance x. (votes x given teacher x and retired x) = 30%
prem Bo (90%): teacher bo
prem Retired (60%): retired bo
clm BoAbstains: not votes bo
```

```output lint
line 6: `bo` may be in the group of rate Fewer, but only through premises that are not certain, so Canon does not apply rate Most to `bo`: it leaves out a broader rate whenever the narrower group's membership follows, however sure the premises are.
example.cn: 1 warning.
```

The goal then rests on the narrower rate, and on both uncertain
premises, so its bound is low (here at least 20% sure).

If a thing is in two groups whose rates point different ways and neither
lies inside the other, the rate among those in both groups is needed, and
the premises contradict each other:

```cn
'person bo: Bo
'person -> bool teacher: is a teacher
'person -> bool retired: is retired
'person -> bool votes: votes
prem Most: chance x. (votes x given teacher x) = 80%
prem Fewer: chance x. (votes x given retired x) = 30%
prem Bo: teacher bo and retired bo
```

```output lint
premises Most:bo, Fewer:bo and Bo contradict each other (the kernel derives a contradiction), so anything follows from the premises.
  Bo is in groups whose rates point different ways (Most and Fewer), and neither group lies inside the other: the chance for Bo needs the rate among those in both groups.
example.cn: 1 warning.
```

## Weighed goals

Goals that weigh rules and objections (`canon docs rules`) treat an
applied rate as a rule: it holds unless something defeats it, and a rule
that says the opposite contests it.

```cn
'person ann: Ann
'person -> bool teacher: is a teacher
'person -> bool votes: votes
prem Most: chance x. (votes x given teacher x) = 80%
prem Ann: teacher ann
rule Skip: teacher ann => not votes ann
qstn Votes: votes ann
```

```output check --why
Votes  undecided  Ann votes.
  Undecided: arguments for and against it stand off, and no preference settles them.
  Lines of support: via Most:ann: contested by Ann + Skip.
  Not used: Most.

example.cn: all expectations met.
```

Without the `Skip` rule nothing is weighed, and the goal is a plain
deduction again: `proved, at least 80% sure`. Once a goal weighs, confidences
play no part.

## Swapping a rate

"Most teachers vote" does not say that most voters are teachers. Canon
gives a rate the same note as for statements:

```cn
'person ann: Ann
'person -> bool teacher: is a teacher
'person -> bool votes: votes
prem Most: chance x. (votes x given teacher x) = 80%
rfte Swap: chance x. (teacher x given votes x) = 80%
```

```output check --why
Swap  does not follow  The chance that a person who votes is a teacher is 80%.
  This looks like swapping a conditional: the premises give the chance that a person who is a teacher votes, which does not settle the chance that a person who votes is a teacher.
  Every premise can be true while it is false, for example if:
    Ann is not a teacher and does not vote.
    In about 42.1% of cases, both the one picked does not vote and the one picked is not a teacher.
    In about 10.5% of cases, both the one picked does not vote and the one picked is a teacher.
    In about 5.26% of cases, both the one picked votes and the one picked is not a teacher.
    In about 42.1% of cases, both the one picked votes and the one picked is a teacher.
  Here the chance that a person who votes is a teacher is about 88.9%.

example.cn: all expectations met.
```

## See also

- `canon docs chances`: chances of statements, and the arithmetic.
- `canon docs confidence`: Adams' rule and the guarantee.
- `canon docs rules`: weighed goals.
- `canon docs readings`: alternative readings of a premise.
- `canon docs limits`: what Canon cannot do.
