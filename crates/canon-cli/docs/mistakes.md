# Mistakes

Canon checks whether a conclusion follows. It also says when an argument
looks like a known mistake in reasoning. These notes are about the
argument, never about the topic: the verdict stands on its own, and a note
only says which mistake the claim resembles.

Where a note comes from decides where you see it:

- `canon check --why` prints notes beside the verdict of a goal.
- `canon lint` prints problems visible without checking any goal. `check`
  ends with `1 warning: run canon lint FILE` when there are any.

Each finding below is a prompt to look again. A few come from keyword
matches (the source-quote checks); the rest come from Canon having worked
the problem out.

## Mistakes with chances

### Swapping a conditional

"Most sick people test positive" is not "most people who test positive are
sick". The first is a chance given `sick`, the second a chance given `pos`.

```cn
bool sick: the patient is sick
bool pos: the patient tests positive
prem Sens: chance (pos given sick) = 90%
rfte Swap: chance (sick given pos) = 90%
```

```output check --why swap.cn
Swap  does not follow  The chance that the patient is sick given that the patient tests positive is 90%.
  This looks like swapping a conditional: the premises give the chance that the patient tests positive given that the patient is sick, which does not settle the chance that the patient is sick given that the patient tests positive.
  Every premise can be true while it is false, for example if:
    In about 46.2% of cases, both it is not the case that the patient tests positive, and the patient is not sick.
    In about 5.13% of cases, both it is not the case that the patient tests positive, and the patient is sick.
    In about 2.56% of cases, both the patient tests positive and the patient is not sick.
    In about 46.2% of cases, both the patient tests positive and the patient is sick.
  Here the chance that the patient is sick given that the patient tests positive is about 94.7%.

swap.cn: all expectations met.
```

The counterexample is a situation where every premise is true. Canon also
prints what the claim's own chance comes to there.

### Ignoring how rare something is

The same swap, when the file does state how common the condition is, is
named base-rate neglect: the answer also depends on the base rate.

```cn
bool sick: the patient is sick
bool pos: the patient tests positive
prem Rare: chance (sick) = 1%
prem Sens: chance (pos given sick) = 90%
rfte Neglect: chance (sick given pos) = 90%
```

```output check --why base.cn
Neglect  does not follow  The chance that the patient is sick given that the patient tests positive is 90%.
  This looks like base-rate neglect: the premises give the chance that the patient tests positive given that the patient is sick, but the claim is about the chance that the patient is sick given that the patient tests positive, which also depends on the chance that the patient is sick.
  Every premise can be true while it is false, for example if:
    In about 99% of cases, both the patient is not sick and it is not the case that the patient tests positive.
    In 0.05% of cases, both the patient is not sick and the patient tests positive.
    In 0.1% of cases, both the patient is sick and it is not the case that the patient tests positive.
    In 0.9% of cases, both the patient is sick and the patient tests positive.
  Here the chance that the patient is sick given that the patient tests positive is about 94.7%.

base.cn: all expectations met.
```

### Rating "A and B" above "A"

Every case where both hold is a case where the first holds. This is the
conjunction fallacy (the "Linda problem"). The goal here is refuted by logic
alone, and the note says why.

```cn
bool bank: Linda is a bank teller
bool fem: Linda is a feminist
rfte Linda: chance (bank) < chance (bank and fem)
```

```output check --why linda.cn
Linda  refuted  The chance that Linda is a bank teller is less than the chance that both Linda is a bank teller and Linda is a feminist.
  This looks like the conjunction fallacy: the chance that both Linda is a bank teller and Linda is a feminist can never be more than the chance that Linda is a bank teller, since every case where both hold is a case where the first holds.
  Its opposite follows from no premise at all: the claim is false by logic alone.
  For example, with every premise true:
    In about 33.3% of cases, both Linda is not a bank teller and Linda is not a feminist.
    In about 33.3% of cases, both Linda is a bank teller and Linda is not a feminist.
    In about 33.3% of cases, both Linda is a bank teller and Linda is a feminist.
  Here the chance that Linda is a bank teller is about 66.7%.
  Here the chance that both Linda is a bank teller and Linda is a feminist is about 33.3%.

linda.cn: all expectations met.
```

The same note comes with `lint` when premises rate "A and B" above "A":
they contradict each other.

```cn
bool bank: Linda is a bank teller
bool fem: Linda is a feminist
prem Few: chance (bank) = 10%
prem Many: chance (bank and fem) = 20%
qstn Q: chance (fem) = 50%
```

```output lint linda_premises.cn
premises Few and Many contradict each other (the kernel derives a contradiction), so anything follows from the premises.
  This looks like the conjunction fallacy: the chance that both Linda is a bank teller and Linda is a feminist can never be more than the chance that Linda is a bank teller, since every case where both hold is a case where the first holds.
linda_premises.cn: 1 warning.
```

### Swapping a group's conditional

The same swap with a rate about a group (see `canon docs groups`):

```cn
'person -> bool teacher: is a teacher
'person -> bool votes: votes
prem Most: chance x. (votes x given teacher x) = 80%
rfte Back: chance x. (teacher x given votes x) = 80%
```

```output check --why group_swap.cn
Back  does not follow  The chance that a person who votes is a teacher is 80%.
  This looks like swapping a conditional: the premises give the chance that a person who is a teacher votes, which does not settle the chance that a person who votes is a teacher.
  Every premise can be true while it is false, for example if:
    In about 42.1% of cases, both the one picked does not vote and the one picked is not a teacher.
    In about 10.5% of cases, both the one picked does not vote and the one picked is a teacher.
    In about 5.26% of cases, both the one picked votes and the one picked is not a teacher.
    In about 42.1% of cases, both the one picked votes and the one picked is a teacher.
  Here the chance that a person who votes is a teacher is about 88.9%.

group_swap.cn: all expectations met.
```

### Groups whose rates point different ways

Ann is a teacher and a runner. Most teachers vote; few runners do. Neither
group lies inside the other, so neither rate settles Ann: you would need the
rate among people who are both.

```cn
'person ann: Ann
'person -> bool teacher: is a teacher
'person -> bool runner: is a runner
'person -> bool votes: votes
prem Teachers: chance x. (votes x given teacher x) = 80%
prem Runners: chance x. (votes x given runner x) = 20%
prem Ann: teacher ann and runner ann
qstn Q: votes ann
```

```output lint clash.cn
premises Teachers:ann, Runners:ann and Ann contradict each other (the kernel derives a contradiction), so anything follows from the premises.
  Ann is in groups whose rates point different ways (Teachers and Runners), and neither group lies inside the other: the chance for Ann needs the rate among those in both groups.
clash.cn: 1 warning.
```

`Teachers:ann` is the rate `Teachers` applied to Ann. If one group lies inside the other, as retired teachers do inside teachers,
the narrower rate replaces the broader one and there is no clash.

### A plain statement that says nothing about how often

In a file with chances, `not (a and b)` is about the case in hand. It does
not make `a` and `b` exclusive among all the cases, so chances may still say
they overlap.

```cn
bool a: it rains
bool b: it is windy
prem Hit: chance (a) = 30%
prem Hit2: chance (b) = 40%
prem Ex: not (a and b)
qstn Q: chance (a or b) = 70%
```

```output lint exclusive.cn
line 5: prem Ex is about the actual case only; it says nothing about how often `a` and `b` hold among the cases. To say that, state a chance: `chance (…) = 100%` for what always holds, `chance (…) = 0%` for what never does.
exclusive.cn: 1 warning.
```

To say they never happen together, state `chance (a and b) = 0%`.

## Premises that cannot all be true

### Contradictory premises

When premises contradict each other, anything follows from them, so every
claim is "proved" and says nothing. Canon names the premises that clash.

```cn
'person dana: Dana
'person -> bool citizen: is a citizen
prem Yes: citizen dana
prem No: not citizen dana
qstn Q: citizen dana
```

```output lint contradiction.cn
premises Yes and No contradict each other (the kernel derives a contradiction), so anything follows from the premises.
contradiction.cn: 1 warning.
```

`check` marks the verdicts too: `proved, but the premises contradict each
other`. A `clm` or `rfte` then fails, whatever its verdict; a `qstn` only
reports the conflict.

### Doubts that cannot all hold

When premises with confidences contradict, their doubts must add up to at
least 100%. Canon says whether yours do (see `canon docs confidence`).

```cn
bool a: it rains
prem Yes (70%): a
prem No (20%): not a
qstn Q: a
```

```output lint doubts.cn
premises Yes and No contradict each other (the kernel derives a contradiction), so anything follows from the premises.
  The confidences allow this: their doubts add to 110%, so at least one of these premises is false.
doubts.cn: 1 warning.
```

### Duties that cannot all be met

Duties that cannot be met together, or a permission against a prohibition,
conflict. What rules out meeting two duties together has to be stated with
`always`, and that step is the one most often stated more strongly than
its source says, so `lint` names it:

```cn
bool refunded: the customer is refunded
bool credited: the customer is credited
prem Refund: ought refunded
prem Credit: ought credited
prem Excl: always (refunded => not credited)
  "A refund excludes credit."
qstn Q: ought refunded
```

```output lint duties.cn
premises Refund, Credit and Excl conflict: no situation meets every duty and permission they state (the kernel derives a contradiction), so anything follows from the premises.
  Check Excl: it says something holds in every situation (`always`), and the conflict rests on it.
duties.cn: 1 warning.
```

A duty for when another duty is broken (Chisholm's paradox) often conflicts
only because of how `ought` is placed. Canon then shows the reading
without the conflict:

```cn
bool help: the neighbour is helped
bool tell: the neighbour is told
prem Help: ought help
prem Broken: not help
prem Then: not help => ought not tell
prem Rule: ought (help => tell)
qstn Q: ought tell
```

```output lint chisholm.cn
premises Help, Broken, Then and Rule conflict: no situation meets every duty and permission they state (the kernel derives a contradiction), so anything follows from the premises.
  The conflict depends on how Rule is read: with the modal on its consequent only, it no longer conflicts: If the neighbour is helped, then it is required that the neighbour is told.
chisholm.cn: 1 warning.
```

## Premises that do not match their source

A premise can carry the words it comes from, on the next line in quotes
(`canon docs goals`). `lint` compares the two with simple keyword checks.

### A hedged claim stated as a fact

"Usually" and "probably" mean the claim can be wrong. A plain `prem` cannot
be wrong in Canon, so make it a `rule` (see `canon docs rules`).

```cn
'person dana: Dana
'person -> bool citizen: is a citizen
'person -> bool voter: votes
prem Rule: every p. citizen p => voter p
  "Citizens usually vote."
prem Dana: citizen dana
clm Votes: voter dana
```

```output lint hedge.cn
line 4: prem Rule: the source hedges ("usually"), but it is stated as a plain premise. If it can be wrong, make it a `rule`.
hedge.cn: 1 warning.
```

### A formula that leaves out part of the quote

The quote says "every", "some", "not" or "if", or states a duty with
"must" or "may", and the formula has no such operator.

```cn
'person dana: Dana
'person -> bool citizen: is a citizen
'person -> bool voter: votes
prem Rule: citizen dana => voter dana
  "Every citizen votes."
prem Dana: citizen dana
clm Votes: voter dana
```

```output lint quote.cn
line 4: prem Rule: the source says "every", but the formula has no `every`. Compare them with `canon read`.
quote.cn: 1 warning.
```

Compare them with `canon read`. A finding here is a prompt to compare, not
proof of a mistake: the quote and the formula may say the same thing in
other words.

## Rules and claims that cannot work

### A rule that can never apply

A rule's condition has to be established by something stated. When nothing
stated can, the rule supports nothing. Canon only says so when it has a
certified situation where everything stated holds and the condition fails,
and it names what is missing.

```cn
'person dana: Dana
'person -> bool minor: is a minor
'person -> bool citizen: is a citizen
'person -> bool voter: votes
rule Votes: every p. citizen p => voter p
prem Dana: minor dana
qstn Q: voter dana
```

```output lint dead_rule.cn
line 5: rule Votes can never apply: nothing stated establishes its condition (certified: everything stated holds in a model where it fails).
  Missing: Some person is a citizen.
dead_rule.cn: 1 warning.
```

### An exception that can never apply

An exception that contradicts itself, or that uses the rule's variable when
no named thing could be one, defeats nothing.

```cn
'person dana: Dana
'person -> bool citizen: is a citizen
'person -> bool voter: votes
'person -> bool exiled: is exiled
rule Votes: every p. citizen p => voter p
unl Votes: exiled p and not exiled p
prem Dana: citizen dana
qstn Q: voter dana
```

```output lint dead_exception.cn
line 6: unl Votes can never apply: it contradicts itself.
dead_exception.cn: 1 warning.
```

An exception that uses the rule's variable (`penguin p`) is weighed once
for each named thing. With no named thing there is nothing to defeat:

```cn
'person -> bool bird: is a bird
'person -> bool penguin: is a penguin
'person -> bool flies: flies
rule Fly: every p. bird p => flies p
unl Fly: penguin p
prem B: some p. bird p and not penguin p
qstn Q: some p. flies p
```

```output lint no_instance.cn
line 5: unl Fly can never apply: no word names a thing that `p` could stand for, so rule Fly has no instance to defeat.
no_instance.cn: 1 warning.
```

### A claim about words nothing mentions

If nothing stated before a claim mentions a word in it, nothing can support
the claim.

```cn
'person dana: Dana
'person -> bool citizen: is a citizen
'person -> bool voter: votes
prem Dana: citizen dana
qstn Votes: voter dana
```

```output lint new_word.cn
line 5: qstn Votes mentions `voter` (votes), which nothing stated before it mentions, so nothing can support it.
new_word.cn: 1 warning.
```

### A statement after the last goal

A goal sees only the lines above it.

```cn
bool a: it rains
bool b: the ground is wet
prem Rain: a
clm C: a
prem Wet: a => b
```

```output lint after_goal.cn
line 5: prem Wet comes after every goal, so no goal considers it (goals see only earlier lines).
after_goal.cn: 1 warning.
```

### A word never used

```cn
bool a: it rains
bool b: the ground is wet
prem Rain: a
clm C: a
```

```output lint unused.cn
line 2: the word `b` is never used.
unused.cn: 1 warning.
```

### A narrower group that is not certain

Canon drops a broader group's rate for a thing once it follows that the
thing is in a narrower group with its own rate. If that follows only
through uncertain premises, `lint` says so, because the broader rate is
dropped however sure those premises are.

```cn
'person bo: Bo
'person -> bool teacher: is a teacher
'person -> bool retired: is retired
'person -> bool votes: votes
prem Most: chance x. (votes x given teacher x) = 80%
prem Fewer: chance x. (votes x given teacher x and retired x) = 30%
prem Teach: teacher bo
prem Ret (90%): retired bo
qstn Q: votes bo
```

```output lint uncertain_group.cn
line 6: `bo` may be in the group of rate Fewer, but only through premises that are not certain, so Canon does not apply rate Most to `bo`: it leaves out a broader rate whenever the narrower group's membership follows, however sure the premises are.
uncertain_group.cn: 1 warning.
```

## See also

- `canon docs verdicts`: what each verdict guarantees
- `canon docs chances` and `canon docs groups`: the chances behind the first
  notes
- `canon docs goals`: source quotes
- `canon docs limits`: what Canon cannot say or decide yet
