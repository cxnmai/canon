# Readings

Ordinary sentences are often ambiguous. "Anyone with the right of abode
becomes a citizen" may mean that all of them do, or only that some do. Canon
lets you write each reading as its own premise and checks your goals under
every one, so the answer never depends on a reading you did not notice.

## One premise, two readings

Give a premise the same label twice, each time with a reading name in
brackets:

```cn
-- One premise, two readings: the goal is checked under each.
'person dana: Dana
'person -> bool abode: has the right of abode
'person -> bool citizen: becomes a citizen
prem Rule [Strict]: every p. abode p => citizen p
prem Rule [Loose]: some p. abode p and citizen p
prem Abode: abode dana
qstn Citizen: citizen dana
```

The two `Rule` lines are alternatives for one premise, not two premises.
`canon read` shows both, marked with their readings:

```output read example.cn
line 5  prem Rule [Strict]  Every person that has the right of abode becomes a citizen.
line 6  prem Rule [Loose]   Some person that has the right of abode becomes a citizen.
line 7  prem Abode          Dana has the right of abode.
line 8  qstn Citizen        Dana becomes a citizen.
```

`check` gives one row for each reading. The reading is named in brackets
after the goal's label:

```output check example.cn
Citizen [Strict]  proved           Dana becomes a citizen.
Citizen [Loose]   does not follow  Dana becomes a citizen.
  Citizen: the verdict depends on how Rule is read.

example.cn: all expectations met.
```

The line under the rows names the premise whose reading decides. Dana's
citizenship follows only if the rule was meant strictly. A reading name is one word, and belongs to one label.
A premise with no reading in brackets holds under every reading.

## Several ambiguous premises

Each label with readings varies independently. A goal is checked under every
combination: one reading for each such label above it. The row names the
readings in file order.

```cn
'person dana: Dana
'person -> bool abode: has the right of abode
'person -> bool citizen: becomes a citizen
'person -> bool voter: votes
prem Rule [Strict]: every p. abode p => citizen p
prem Rule [Loose]: some p. abode p and citizen p
prem Vote [All]: every p. citizen p => voter p
prem Vote [Some]: some p. citizen p and voter p
prem Abode: abode dana
qstn Votes: voter dana
```

Two labels with two readings each make four rows:

```output check vote.cn
Votes [Strict, All]   proved           Dana votes.
Votes [Strict, Some]  does not follow  Dana votes.
Votes [Loose, All]    does not follow  Dana votes.
Votes [Loose, Some]   does not follow  Dana votes.
  Votes: the verdict depends on how Rule and Vote are read.

vote.cn: all expectations met.
```

When the verdicts differ, the last line says which premises decide them. If
every combination gives the same verdict, the ambiguity does not matter and
there is nothing to add.

`--why` gives the proof or the counterexample under each combination, and
for weighed goals the same rows appear (see `canon docs rules`).

## Pick readings on a goal

Put readings in brackets after a goal's label to check it under those
only. Labels it does not name still vary.

```cn
'person dana: Dana
'person -> bool abode: has the right of abode
'person -> bool citizen: becomes a citizen
'person -> bool voter: votes
prem Rule [Strict]: every p. abode p => citizen p
prem Rule [Loose]: some p. abode p and citizen p
prem Vote [All]: every p. citizen p => voter p
prem Vote [Some]: some p. citizen p and voter p
prem Abode: abode dana
clm Votes [Strict, All]: voter dana
rfte Others [Loose]: voter dana
```

`Votes` names one reading of each label, so it gets one row. `Others` names
only `Rule`, so `Vote` still varies:

```output check vote.cn
Votes [Strict, All]   proved           Dana votes.
Others [Loose, All]   does not follow  Dana votes.
Others [Loose, Some]  does not follow  Dana votes.
vote.cn: all expectations met.
```

A name that belongs to no premise is an error.

## The cap

A goal is checked under at most 16 combinations. Five labels with two
readings each make 32, so Canon refuses and asks you to pick:

```cn fragment
prem P0 [X0]: a
prem P0 [Y0]: b
prem P1 [X1]: a
prem P1 [Y1]: b
-- ... P2, P3 and P4 the same way
qstn G: a
```

```text
line 15: `G` would be checked under 32 combinations of readings, and at most 16
are checked at once; pick readings on the goal, like `qstn G [X0, X1, X2, X3, X4]`
```

Naming a reading for one label divides the count by its number of
readings. Pick only the readings your question is about.

## Contradictions under one reading

Contradictory premises make every conclusion follow, which says nothing
about the conclusion. `canon lint` looks for a contradiction under each
combination and names the readings that cause it:

```cn
protected: the territory is protected
acts: the legislature acts
fails: the legislature fails to act
prem Dred [Weak]: protected => not acts
prem Dred [Strong]: protected => not fails
prem Pop [Law]: acts
prem Pop [Fact]: fails
prem Prot: protected
qstn Q: acts
```

```output lint example.cn
premises Dred[Weak], Pop[Law] and Prot contradict each other under readings Weak and Law (the kernel derives a contradiction), so anything follows from the premises.
premises Dred[Strong], Pop[Fact] and Prot contradict each other under readings Strong and Fact (the kernel derives a contradiction), so anything follows from the premises.
example.cn: 2 warnings.
```

`check` marks the affected rows as proved "but the premises contradict each
other", so they are not read as an endorsement. With more than 16
combinations `lint` cannot look and says so.

## Other readings of one premise

`--fix` also tries readings you did not write. For a claim that does not
follow, it lists the ways of reading a premise that would make it follow:
both ways ("if and only if"), the other way round, with the quantifiers in
the other order, or with a modal over the whole statement or only its
consequent. For a proved claim it lists readings that would break the proof.

```cn
'person -> 'person -> bool admires: admires
prem All: every p. some q. admires p q
rfte Star: some q. every p. admires p q
```

"Everyone admires someone" does not give "someone is admired by everyone",
unless the first was meant the other way round:

```output check --why --fix example.cn
Star  does not follow  There is some q such that for every p, p admires q.
  Why:
    Every premise can be true while it is false (`--proof` shows such a model).
  Fix:
    It would also follow if a premise were read differently:
      ~ All with its quantifiers in the other order: There is some q' such that for every p, p admires q'.

example.cn: all expectations met.
```

If a suggested reading is really it, write it as a second reading of the
premise (`prem All [Other]: ...`) and the goal is checked under both.

## When choosing an action reveals the reading

Run `canon privacy examples/privacy.cn`. Treat readings as private cases
and the final unrestricted deductive questions as observable actions.
The decision maker knows the case. The observer knows the policy and
sees the chosen action. Case numbers after each arrow list where that
action is used. For the lottery draw uniformly among the actions listing
the actual case. A case counts if the observation is possible there.

The command checks a model for every case and requires a proof or
countermodel for each action. A countermodel rules out a guarantee,
even if the action might work. Confidence annotations do not change
deductive availability. Use distinct possible secrets and distinguishable
actions. Canon cannot check whether two labels hide the same secret or
whether an observer has other evidence.

The repeated count assumes fresh independent draws from the same policy
for the same case. It counts the fewest cases left by any possible finite
history. Drawing once and repeating that choice preserves the first
observation's guarantee if the available actions stay the same.

The posterior test additionally assumes a uniform prior over cases.
It finds the largest integer k such that every observation under the
displayed lottery leaves each case at probability at most 1/k. It
does not optimize the weights.

## See also

- `canon docs rules`: weighed goals, which vary readings the same way
- `canon docs verdicts`: what each verdict guarantees
- `canon docs goals`: `clm`, `rfte`, `qstn` and `from`
