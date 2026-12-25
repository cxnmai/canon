# Limits

What Canon cannot say or decide yet. Each limit says what you see when you
meet it, and what to do instead. A limit that gives an error stops the file
from loading; one that gives `unknown` leaves the goal open, and never
claims more than Canon found.

## What you cannot say

### Quantifying over numbers

`every` and `some` range over things, not numbers. Number words and
arithmetic work in premises and claims, but not under a quantifier:

```cn error
num n: a number
prem P: every k : num. k = k
clm C: n = n
```

```output check number_quantifier.cn
number_quantifier.cn: line 2: premise `P` quantifies over numbers (`every`/`some` over a `num`), which is not supported yet
```

State what you need about each number word instead (`canon docs numbers`).
A fact about every person's age is a rule over the people (`every p. ...`
with `age p` inside), not over the numbers.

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

### Model search: up to three things per type

To say that a claim does not follow, Canon looks for a situation where the
premises hold and the claim fails, with up to 3 things of each type. A
counterexample found is certified. When none is found, the verdict is
`unknown`, and the row says what was searched. It means: not proved, and
nothing refutes it among situations that small. It does not mean the claim
fails. Here both claims fail only in situations with four people:

```cn
'person -> bool a: is a
'person -> bool b: is b
'person -> bool c: is c
'person -> bool d: is d
prem P1: some p. a p and not b p and not c p and not d p
prem P2: some p. b p and not a p and not c p and not d p
prem P3: some p. c p and not a p and not b p and not d p
prem P4: some p. d p and not a p and not b p and not c p
qstn Q: not (every p. a p or b p or c p or d p)
qstn R: some p. a p and b p
```

```output check --why four.cn
Q  unknown  It is not the case that every person is a, is b, is c, or is d.
  No proof found, and no counterexample with up to 3 thing(s).

R  unknown  Some person that is a is b.
  No proof found, and no counterexample with up to 3 thing(s).

four.cn: all expectations met.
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

### Whole numbers and fractions

Canon reasons about sums and comparisons of number words as if they could be
fractions, and adds some whole-number reasoning on top. Some claims that
need whole numbers are not proved:

```cn
num x: the x
num y: the y
prem P: 2 * x + 2 * y = 7
qstn C: x = 0
```

```output check --why parity.cn
C  unknown  The x is 0.
  No proof found, and no counterexample; numbers were only tried at some values, not all.

parity.cn: all expectations met.
```

No whole numbers satisfy `P`, so every claim follows from it; Canon does not
see that here. Some such cases are seen (from `3 * x = 1`, Canon proves any claim about
`x`), but `canon lint` does not report those premises as contradictory. If a claim
about numbers looks too easy to prove, check that the premises can hold
together by working a case by hand.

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
  No proof found, and no counterexample search was possible: lucky has a type the search cannot handle (a function of numbers or of functions).

function.cn: all expectations met.
```

### Counting things in groups

Canon proves what follows from a few things being counted: that two of them
are the same, or that one is left over. An argument that splits a group and
adds up the parts is mostly beyond the search:

```cn
'day -> bool work: is a workday
prem Week: count x. (work x or not work x) = 3
prem Work: count x. (work x) = 2
qstn Off: count x. (not work x) = 1
```

```output check --why
Off  unknown  There is exactly 1 day that is not a workday.
  No proof found, and no counterexample with up to 5 thing(s).

example.cn: all expectations met.
```

State such totals as numbers instead (`week = work + off`, `canon docs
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
  No proof found, and no counterexample with up to 3 thing(s).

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

### Readings: at most 16 combinations

A goal is checked under every combination of readings of the premises above
it. More than 16 combinations is an error that asks you to pick readings on
the goal: `qstn Q [A0, A1, A2]: ...` (`canon docs readings`).

### Exceptions with a variable reach only named things

`unl Fly: penguin p` defeats the rule for each thing the file names. A thing
no word names is out of reach, so a rule with such an exception supports
nothing about it:

```cn
'person -> bool bird: is a bird
'person -> bool penguin: is a penguin
'person -> bool flies: flies
rule Fly: every p. bird p => flies p
unl Fly: penguin p
prem B: some p. bird p and not penguin p
qstn Q: some p. flies p
```

```output check --why instances.cn
Q  unsupported  Some person flies.
  Unsupported: nothing stated supports it; its opposite is not accepted either.

1 warning: run `canon lint instances.cn`.
instances.cn: all expectations met.
```

Name the thing the premise is about (`'person ann: Ann`, `bird ann`). The
same goes for a rule that other statements contradict for some thing. Such a
rule is weighed for at most 64 things (or pairs of things); with more, it is
weighed as a whole, and one counterexample defeats it for all.

### Confidence and weighed goals

Goals that weigh `rule` and `obj` lines (`accepted`, `rejected`, ...) ignore
the confidence of premises. The confidence of a premise reaches only
deductive goals (`canon docs confidence`).

## See also

- `canon docs verdicts`: what `unknown` and `does not follow` guarantee
- `canon docs trust`: what Canon checks and what it cannot
- `canon docs mistakes`: warnings from `canon lint`
- `canon docs numbers`, `canon docs chances`, `canon docs rules`
