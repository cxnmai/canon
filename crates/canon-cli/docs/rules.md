# Rules and weighing

Some reasoning is not "it follows" but "it holds, unless". Tutoring probably
works if scores rose, until someone shows another explanation. Canon has
four statements for this: `rule`, `unl`, `obj` and `pref`. A goal that has
any of them above it is not deduced but weighed.

## A rule that holds unless

A `rule` says that its conclusion holds, unless it is defeated. An `unl`
(short for "unless") names one thing that would defeat the rule:

```cn
tutored: our school runs the tutoring programme
rose: test scores rose
works: tutoring works at our school
other: something else explains the rise
small: the trial was too small
prem Tutored: tutored
prem Rose: rose
rule Works: tutored and rose => works
unl Works: other
unl Works: small
prem Controlled: not other
clm Benefit: works
```

The `unl` lines share the rule's label. A rule may have any number of them.
`canon read` shows the rule and each exception:

```output read example.cn
line 6   prem Tutored     Our school runs the tutoring programme.
line 7   prem Rose        Test scores rose.
line 8   rule Works       If our school runs the tutoring programme and test scores rose, then tutoring works at our school.
line 9   unl Works        Something else explains the rise.
line 10  unl Works        The trial was too small.
line 11  prem Controlled  It is not the case that something else explains the rise.
line 12  clm Benefit      Tutoring works at our school.
```

A weighed goal gets one of four verdicts, which `canon docs verdicts`
describes in full:

- `accepted`: it stands.
- `rejected`: its opposite stands.
- `unsupported`: nothing that stands supports it, and its opposite does not
  stand either.
- `undecided`: the arguments for and against it stand off.

```output check --why example.cn
Benefit  accepted  Tutoring works at our school.
  Accepted: 1 line of support stands. 1 critical question is still open and counts in its favour (`--questions` lists it).
  Answered (Works exception, by Controlled): Something else explains the rise.

example.cn: all expectations met.
```

## How weighing works

Every premise, rule and objection gives an argument. An argument stands
unless it is defeated by an argument that stands. That one sentence is the
whole method (it is called grounded semantics). Two cases follow from it:

- An argument nobody attacks stands.
- An argument whose only attacker is itself defeated stands again.

An argument is attacked by an objection to it, by an exception that is
established, and by an argument for the opposite conclusion. In the example
`Controlled` establishes that nothing else explains the rise, so the first
exception is answered. Nothing establishes `small`, and nothing refutes it.

An exception no line of the file establishes is presumed absent. Canon does
not hide that: it is a critical question, an open point on which the verdict
depends. Open questions count in the argument's favour, because a rule that
holds unless defeated is meant to hold when nobody shows a defeat.

## Critical questions

`--questions` lists the open ones and how to settle each. Paste one of the
two lines before the goal and run again:

```output check --questions example.cn
Benefit  accepted  Tutoring works at our school.
  The verdict (accepted) holds only while this question stays open: open questions count in the argument's favour.
  For each, decide whether it holds, and paste one of the two lines before the goal:
  [ ] Q1 (rule Works): The trial was too small.
        yes, it holds  ->  obj Q1: small
        no, it fails   ->  prem A1: not small
  Same meaning? The argument presumes each word below means the same in every place it is used:
  [ ] M1: is there one sense of "test scores rose" (`rose`) in which Rose and Works are both true?
        if not: the argument equivocates on it; give each sense its own word
  [ ] M2: is there one sense of "our school runs the tutoring programme" (`tutored`) in which Tutored and Works are both true?
        if not: the argument equivocates on it; give each sense its own word
  [ ] M3: is there one sense of "tutoring works at our school" (`works`) in which Works and the claim are both true?
        if not: the argument equivocates on it; give each sense its own word

example.cn: all expectations met.
```

The second kind of question is about the words. An argument that uses the
same word in two places presumes it means the same in both. If "works"
meant one thing in the rule and another in the claim, the argument would be
a trick. `--fix` shows the other side: what would change the verdict, such
as which open question, if true, would flip it.

## Premises come first

A premise outranks a rule or an objection that clashes with it. Here the
rule says the street is wet, and a premise says it is not:

```cn
rain: it rains
wet: the street is wet
prem Rain: rain
rule Drip: rain => wet
prem Wet: not wet
qstn Street: wet
```

```output check --why example.cn
Street  rejected  The street is wet.
  Rejected: its opposite is accepted, resting on Wet; every line of support is taken out.
  Lines of support: via Drip: taken out by Rain + Wet.

example.cn: all expectations met.
```

`pref A over B` reverses this for one clash. It says that `A` wins when
`A` and `B` disagree, and `A` and `B` are labels. A goal sees only the lines
above it, so a preference changes the goals below it:

```cn
rain: it rains
wet: the street is wet
prem Rain: rain
rule Drip: rain => wet
prem Wet: not wet
qstn Street: wet
pref Drip over Wet
qstn Again: wet
```

```output check example.cn
Street  rejected  The street is wet.
Again   accepted  The street is wet.
example.cn: all expectations met.
```

A preference that would make two lines outrank each other in a circle is an
error.

## Objections, replies and preferences

An `obj` is a counter-claim: an argument against something, with its own
label. A reply is another `obj` against the first. Objections and rules
are of equal standing, so when they clash and nothing says who wins, the
goal is `undecided`:

```cn
lane: the city opened a bus lane
faster: commutes got faster
keep: the city should keep the lane
roadworks: roadworks ending explains the faster commutes
prem Lane: lane
prem Faster: faster
rule Keep: lane and faster => keep
unl Keep: roadworks
obj Critic: roadworks
obj Reply: not roadworks
qstn Open: keep
pref Reply over Critic
clm Settled: keep
```

The critic says the roadworks explain the faster commutes, which defeats the
rule. The reply says they do not. Neither is a premise, so neither is
preferred. `--fix` says which preference would settle `Open`, and what each
would give:

```output check --why --fix example.cn
Open     undecided  The city should keep the lane.
  Why:
    Undecided: arguments for and against it stand off, and no preference settles them.
    Lines of support: via Keep: contested by Critic.
    Objections, each removed in turn: Critic: decisive (without it, accepted); Reply: decisive (without it, rejected).
  Fix:
    A preference would settle it:
      pref Keep over Critic   -> accepted
      pref Critic over Reply  -> unsupported
      pref Reply over Critic  -> accepted

Settled  accepted   The city should keep the lane.
  Why:
    Accepted: 1 line of support stands.
    Objections, each removed in turn: Critic: not decisive (without it, still accepted); Reply: decisive (without it, rejected).
    Answered (Keep exception, by Reply): Roadworks ending explains the faster commutes.
  Fix:
    Nothing found that would change this verdict.

example.cn: all expectations met.
```

`pref Reply over Critic` is the third suggestion, written below `Open` so
that only `Settled` sees it. "Decisive" means that without that objection
the verdict would be different. A preference is a judgement you make, and
Canon offers the options without choosing for you.

## An exception about one thing

A rule over everything, `every x. ...`, is weighed once for each named
thing of its type when something stated can defeat it. A bird that does not
fly defeats "birds fly" for that bird and no other. An `unl` can use the rule's own variable, by the name the
rule gave it, to defeat the rule only for the things it holds for:

```cn
'thing watch: Paley's watch
'thing eye: the eye
'thing -> bool complex: is intricately ordered
'thing -> bool designed: was designed
'thing -> bool grew: grew by itself, without a maker
prem Watch: complex watch
prem Eye: complex eye
prem Grew: grew eye
rule Design: every x. complex x => designed x
unl Design: grew x
clm WatchMade: designed watch
rfte EyeMade: designed eye
```

`grew x` defeats the rule for the eye, which grew by itself, and leaves it
standing for the watch. An `unl` without the rule's variable, like `other`
above, defeats the rule for everything. The rule is weighed once per
thing, and each is labelled in the output: `Design, for the eye`.

```output check --why example.cn
WatchMade  accepted     Paley's watch was designed.
  Accepted: 1 line of support stands. 1 critical question is still open and counts in its favour (`--questions` lists it).
  Not used: Eye.

EyeMade    unsupported  The eye was designed.
  Unsupported: every line of support is taken out; its opposite is not accepted either.
  Lines of support: via Design, for the eye: taken out by the exception to Design, for the eye (The eye grew by itself, without a maker).
  Not used: Watch.

example.cn: all expectations met.
```

`EyeMade` is `unsupported`, not `rejected`: the exception takes away the
reason to believe the eye was designed, but nothing shows it was not.
`rfte` is met by `rejected`, `unsupported`, `refuted` and `does not follow`,
so the file meets its expectations.

A premise can say there is a thing without naming it. The rule is weighed
for that thing too, which Canon calls after the premise:

```cn
'bird pingu: Pingu
'bird -> bool young: is young
'bird -> bool flies: flies
rule Fly: every x : 'bird. flies x
prem Pingu: not flies pingu
prem Other: some x. young x
clm Some: some x. young x and flies x
```

```output check --why
Some  accepted  Some bird that is young flies.
  Accepted: 1 line of support stands.
  Not used: Pingu.

example.cn: all expectations met.
```

## Kinds of argument

Arguments of one kind are open to the same questions: is the expert biased,
are the two cases really alike? Write the kind once, as a definition with
gaps (`canon docs define`), and give its exceptions with `unl`. Every rule
that uses the definition then has them:

```cn
'person ann: Ann
'person bo: Bo
'person -> bool expert: is an expert on the matter
'person -> bool biased: has a stake in the answer
safe: the bridge is safe
annsays: Ann says that the bridge is safe
bosays: Bo says that the bridge is not safe
def testimony := \w : 'person. \said : bool. \c : bool. expert w and said => c
unl testimony: biased w
prem Both: expert ann and expert bo
prem Said: annsays and bosays
prem Stake: biased bo
rule Ann: testimony ann annsays safe
rule Bo: testimony bo bosays (not safe)
clm Safe: safe
```

```output check --why
Safe  accepted  The bridge is safe.
  Accepted: 1 line of support stands. 1 critical question is still open and counts in its favour (`--questions` lists it).

example.cn: all expectations met.
```

The exception uses the gap's name, `w`, and each rule fills it with its own
person. The rule can also be about everything: `rule R: every p. testimony p
(...) (...)`. `canon docs rules --example schemes` prints a file with some
common kinds, to copy or to `use`.

## Choosing lines with `from`

`from` limits a weighed goal to the lines it names, objections included, and
an earlier `clm` can be one of them (`canon docs goals`):

```cn
bird: Tweety is a bird
penguin: Tweety is a penguin
flies: Tweety flies
prem Bird: bird
prem Penguin: penguin
rule Fly: bird => flies
rule Swim: penguin => not flies
qstn All: flies
clm Only from Bird, Fly: flies
```

```output check
All   undecided  Tweety flies.
Only  accepted   Tweety flies.
example.cn: all expectations met.
```

A preference or an `unl` comes along with the lines it is about.

## Limits

- A rule over everything reaches only the things the file names or says
  there are. A universe with more things than that is not weighed.
- Weighing ignores confidences (`canon docs confidence`): a premise is an
  argument, however sure you are of it.
- Readings combine as in deduction: a weighed goal is checked under every
  combination, with the same rows (`canon docs readings`).
- When the premises contradict each other, the row says so instead of
  reading as an endorsement. `canon lint` also reports an exception that
  contradicts itself or that no named thing could meet.

## See also

- `canon docs verdicts`: what each verdict guarantees
- `canon docs readings`: several readings of one premise
- `canon docs goals`: `clm`, `rfte`, `qstn` and `from`
- `canon docs confidence`: how sure a premise is, for deduced goals
