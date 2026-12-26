# Limits

What Canon cannot say or decide yet. Each limit says what you see when you
meet it, and what to do instead. A limit that gives an error stops the file
from loading; one that gives `unknown` leaves the goal open, and never
claims more than Canon found.

## Choosing search budgets

Run `canon budgets` to list the effective values. Put each override before
the command. They apply only to this invocation. For example,

```sh
canon --budget readings=32 check file.cn
canon --budget linear_rows=6000 --budget linear_combinations=120000 check file.cn
canon --budget support_calls=unlimited check --proof file.cn
```

Positive integers work for every setting. For work on a finite collection,
`unlimited` uses the largest representable counter. Search ranges, recursion
and rewrite fuel still need positive integers. Run the same flags with
`budgets` to record the policy used for a result. Larger values can cost
exponential time or exhaust memory. Try one change at a time.

- `readings` controls the full product of alternatives for a goal or a
  premises-only check. Canon reports an error when the product exceeds it.
- `domain` and `wider_domain` control model sizes. Counts can require a
  larger initial domain. `ground_vars` and `wider_vars` budget SAT variables.
  `number_tries` controls sampled assignments per size. `binder_top` sets
  the largest value tried for quantified numbers, subject to the input.
- `number_steps` and `number_branch_steps` control numerical proof depth.
  `number_candidates`, `small_numbers` and `number_facts` control the
  candidate pool. `multiply_cost` budgets digit operations.
- `proof_instances`, `quantifier_lemmas`, `equality_lemmas`, `sequents`,
  `choice_depth`, `rewrite_fuel` and the `tableau_` settings control proof
  search. `linear_` settings control arithmetic elimination and cuts.
- `rule_instances` affects whether a rule is weighed per instance. This
  can change defeasible conclusions. `explicit_instances` budgets rules
  with named exceptions. `argument_calls` and `support_calls` budget
  alternative arguments and proof supports.
- `chance_terms`, `chance_rows`, `chance_alternatives` and `chance_ways`
  control probability expansion and model search. Percentage literals
  require a representable integer mantissa and power-of-ten denominator.

Changing a budget never supplies a missing proof. Unsuccessful model search
can leave consistency unknown even with all samples tried.

### Deep syntax

`canon --budget depth=4096 read FILE` gives the whole command a larger
worker stack. The default kernel guard is 2000 levels, counting types.
The parser permits at least 2500 levels including redundant parentheses.
Both guards follow the requested depth above those defaults. The setting
must be at least 2000 and below the maximum unsigned 32-bit integer.

The worker reserves 32 KiB of virtual stack per requested level. This is
headroom for recursive operations, not a guarantee about platform stack
usage. Address space or thread limits can prevent startup. Raise depth
only as needed. The setting cannot disable the recursion guard.

## What you cannot say

### Chances inside `every` and `some`

A chance is how often something happens among the cases. It cannot sit
under a quantifier:

```cn error
'person -> bool tall: is tall
prem P: every p. chance (tall p) = 50%
```

```output check chance_quantifier.cn
chance_quantifier.cn: line 2: chances inside `every` or `some` are not supported yet
```

Say it about a group (`chance x. (tall x given adult x) = 50%`, see
`canon docs groups`), or about each named thing. In the same way a chance
cannot contain `ought`, `may` or `always`, and a definition (`def`) cannot
use chances or duties; state them as premises.

### "Because"

Canon has no word for "because". It checks what follows from what, not what
explains what. Say `if`: `a => b`, and for a presumption, `rule`
(`canon docs rules`).

```cn error
bool a: it rains
bool b: the ground is wet
prem P: b because a
```

```output check because.cn
because.cn: line 3: `because` is no word of the formula language; a reason is a premise of its own, and what it supports a goal
  prem P: b because a
            ^
```

## What Canon assumes unless told

### Different names may be the same thing

`ann` and `bo` are two words. Canon does not take them to be two people
unless you say so:

```cn
'person ann: Ann
'person bo: Bo
'person -> bool tall: is tall
prem P: tall ann
qstn Different: not (ann = bo)
qstn Same: ann = bo
```

```output check --why same.cn
Different  does not follow  Ann is not Bo.
  Every premise can be true while it is false, for example if:
    Here Ann and Bo are the same.
    Ann is tall.
  No counterexample was found in which different names are different things.

Same       does not follow  Ann is Bo.
  Every premise can be true while it is false, for example if:
    Ann is tall.
    Bo is not tall.

2 warnings: run `canon lint same.cn`.
same.cn: all expectations met.
```

The counterexample to `Different` is a situation where Ann and Bo are one
person. If the premises tell them apart (say `not tall bo`), Canon proves
they differ. Canon looks first for a counterexample that keeps the names
apart, and shows one that does not only when it finds no other, as here.
When it matters, state `prem Apart: distinct ann bo`.

### Facts may differ in a situation where every duty is met

A fact stated without `always` is about the case as it is. The situations
`ought` talks about (where every duty is met) may differ from it. See
`canon docs duties`:

```cn
bool paid: the bill is paid
bool open: the shop is open
prem A: ought paid
prem B: open
qstn Q: always open
```

```output check --why always.cn
Q  does not follow  In every situation, the shop is open.
  Every premise can be true while it is false, for example if:
    The bill is not paid.
    The shop is open.
    In a situation where every duty is met:
      The bill is paid.
      The shop is not open.
    Situations where every duty is met may differ from the facts stated; write `always (...)` for a fact that cannot change.

always.cn: all expectations met.
```

Write `always open` for a fact that holds in every situation.

### A plain `not (a and b)` says nothing about chances

In a file with chances, `not (a and b)` is about the case in hand and does
not make `a` and `b` exclusive among the cases. State
`chance (a and b) = 0%` for that. `canon lint` warns when it sees it; see
`canon docs mistakes`.

## Where the search runs out

### Model search: three things per type, or a few more

To say that a claim does not follow, Canon looks for a situation where the
premises hold and the claim fails, with up to 3 things of each type, and up
to 5 in a file with few words and no numbers. A counterexample found is
certified. When none is found, the verdict is `unknown`, and the row says
what was searched. It means: not proved, and nothing refutes it among
situations that small. It does not mean the claim fails. Here the claim
fails only where there are endlessly many people, since each has a parent
and no one is their own ancestor:

```cn
'person -> 'person -> bool above: is an ancestor of
prem Parent: every p. some q. above q p
prem Self: every p. not above p p
prem Chain: every p q r. above p q and above q r => above p r
qstn Child: every p. some q. above p q
```

```output check --why endless.cn
Child  unknown  For every p, there is some q such that p is an ancestor of q.
  Premise consistency unknown: no model with up to 3 thing(s).
  No proof found, and no counterexample with up to 5 thing(s).

endless.cn: all expectations met.
```

Name the things your argument is about, and keep the number of different
things it needs small.

### Numbers are tried only near the values the file mentions

A number word nothing fixes is tried at some values near the numbers the
file mentions, never at every number. A counterexample with numbers is
certified; the absence of one is not a proof. Products of number words are
the clearest case: Canon decides them when the premises fix the values, and
otherwise says what it tried:

```cn
num x: the x
prem P: x * x = 49
qstn C: x = 7
```

```output check --why square.cn
C  unknown  The x is 7.
  No proof found, and no counterexample; numbers were only tried at some values, not all.

square.cn: all expectations met.
```

### Statements about every number

There are endlessly many numbers, so Canon settles a statement about every
or some number by proof alone. It tries the numbers the argument speaks of,
and does not reason by counting up from 0:

```cn
def even := \n : num. some k : num. n = 2 * k
def odd := \n : num. some k : num. n = 2 * k + 1
qstn All: every n : num. even n or odd n
```

```output check --why numbers.cn
All  unknown  every n. even n or odd n
  No proof found, and no counterexample; numbers were only tried at some values, not all.

numbers.cn: all expectations met.
```

A number that is even and odd at once is refuted, though (`canon docs
numbers`): `unknown` here says only that no proof was found.

### Very large products

Canon evaluates numbers up to about 38 digits (the size of a 128-bit
number). A product beyond that cannot be evaluated, and the goal stays
`unknown`:

```cn
num x: the x
num y: the y
prem P: x * y = 100000000000000000000000000000000000000000000
qstn C: x = 0
```

```output check --why large.cn
C  unknown  The x is 0.
  Premise consistency unknown: no model search was possible: cannot evaluate x * y = 100000000000000000000000000000000000000000000.
  No proof found, and no counterexample search was possible: cannot evaluate x * y = 100000000000000000000000000000000000000000000.

large.cn: all expectations met.
```

### Functions of numbers or of functions

A word may take things and statements and give a thing, a number or a
statement (`'person -> 'person boss: the boss of`). Canon also reads a word
that takes a number (`num -> bool`), and proves what follows from premises
about it, but the model search cannot handle it: a claim that does not
follow comes out `unknown`, not `does not follow`.

```cn
num n: the bill
num -> bool lucky: is a lucky number
prem P: lucky n
qstn C: lucky 7
```

```output check --why function.cn
C  unknown  7 is a lucky number.
  Premise consistency unknown: no model search was possible: lucky has a type the search cannot handle (a function of numbers or of functions).
  No proof found, and no counterexample search was possible: lucky has a type the search cannot handle (a function of numbers or of functions).

function.cn: all expectations met.
```

### Counting things in groups

Canon proves what follows from a few things being counted: that two of them
are the same, or that one is left over. For example, among three days,
if two are workdays then exactly one is left over:

```cn
'day -> bool work: is a workday
prem Week: count x. (work x or not work x) = 3
prem Work: count x. (work x) = 2
qstn Off: count x. (not work x) = 1
```

```output check --why
Off  proved  There is exactly 1 day that is not a workday.
  Follows from Week and Work.

example.cn: all expectations met.
```

Larger counts can exceed the search bounds. State such totals as numbers instead (`week = work + off`, `canon docs
numbers`).

### Belief, knowledge and other words about statements

A word may take a statement (`'p -> bool -> bool believes: believes that`),
and Canon reads `believes ann rain` as "Ann believes that it rains". To
Canon a statement is only true or false, so any two true statements are the
same statement. It never shows that someone believes one truth and not
another:

```cn
'p ann: Ann
'p -> bool -> bool believes: believes that
rain: it rains
wet: the ground is wet
prem R: rain and wet
prem A: believes ann rain
qstn C: believes ann wet
```

```output check --why belief.cn
C  unknown  Ann believes that the ground is wet.
  No proof found, and no counterexample with up to 5 thing(s).

1 warning: run `canon lint belief.cn`.
belief.cn: all expectations met.
```

`canon lint` says so for every word of this kind. An argument that turns on
this difference (Ann believes the morning star is
bright, not that the evening star is) cannot be told in this way. Use a word
of its own for each thing believed, or a type of claims (`'claim -> bool
true_: is true`, `'p -> 'claim -> bool believes: believes`).

## Where the rules reach

### Chances linked through at most 12 statements

Statements are linked when chances share events. At most 12 may be linked;
a thirteenth gives an error: "chances here link 13 different statements
through the events they share". Split the file into arguments with fewer
linked statements, or state fewer chances.

There is also a limit of 32 distinguishable cases in a group. Even within
those limits, the search for a distribution can run out of space while
combining inequalities. Failure to find a distribution is inconclusive.

### Readings: 16 combinations by default

A goal is checked under every combination of readings of the premises above
it. By default more than 16 combinations is an error that asks you to pick readings on
the goal: `qstn Q [A0, A1, A2]: ...` (`canon docs readings`).

### Rules reach only the things the file speaks of

A rule that can be defeated is weighed for each thing the file names, and
for a thing a premise says there is (`some p. ...`). One it only counts, or
mentions inside a larger statement, is out of reach:

```cn
'person ann: Ann
'person -> bool bird: is a bird
'person -> bool penguin: is a penguin
'person -> bool flies: flies
rule Fly: every p. bird p => flies p
unl Fly: penguin p
prem Ann: bird ann and penguin ann
prem Others: count p. (bird p and not penguin p) >= 2
qstn Q: some p. flies p
```

```output check --why instances.cn
Q  unsupported  Some person flies.
  Unsupported: every line of support is taken out; its opposite is not accepted either.
  Lines of support: via Fly, for Ann: taken out by the exception to Fly, for Ann (Ann is a penguin).
  Not used: Others.

instances.cn: all expectations met.
```

Name the thing the premise is about, or say that there is one (`some p.
bird p and not penguin p`). The same goes for a rule that other statements
contradict for some thing. By default such a rule is weighed for at most 64 things (or
pairs of things); with more, it is weighed as a whole, and one
counterexample defeats it for all.
An exception that names a variable needs separate instances. If more
than the default 1024 would be needed for one rule, Canon reports an error.

### Confidence and weighed goals

Goals that weigh `rule` and `obj` lines (`accepted`, `rejected`, ...) ignore
the confidence of premises. The confidence of a premise reaches only
deductive goals (`canon docs confidence`).

## See also

- `canon docs verdicts`: what `unknown` and `does not follow` guarantee
- `canon docs trust`: what Canon checks and what it cannot
- `canon docs mistakes`: warnings from `canon lint`
- `canon docs numbers`, `canon docs chances`, `canon docs rules`
