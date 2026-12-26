# Numbers

Canon works with whole numbers: 0, 1, 2 and up, with no upper limit. A word
declared `num` stands for one. Canon computes with them, so a conclusion can
rest on arithmetic.

## Words with values

```cn
num start: the year work starts
num deadline: the deadline year
late: the project is late
num review: the review year
prem Start: start = 2029
prem Gap: deadline = start + 5
prem Rule: 2033 < deadline => late
clm Late: late
rfte Early: deadline < 2034
prem Before: review + 2 <= deadline
clm ReviewBy: review <= 2032
```

The operations are `+`, `*` and `-`, and the comparisons are `=`, `<`, `<=`,
`>` and `>=`. Numbers compare as numbers: `<=` is "at most", `>`
is "more than".

```output check example.cn
Late      proved   The project is late.
Early     refuted  The deadline year is less than 2034.
ReviewBy  proved   The review year is at most 2032.
example.cn: all expectations met.
```

## Subtraction

No number is below 0, so `a - b` says something only when `b` is at most
`a`. The premises above have to give that, or the line is an error:

```cn
num budget: the budget
num spent: the spending
prem Within: spent <= budget
prem Left: budget - spent >= 40
prem Budget: budget = 100
clm Most: spent <= 60
```

```output read
line 3  prem Within  The spending is at most the budget.
line 4  prem Left    40 plus the spending is at most the budget.
line 5  prem Budget  The budget is 100.
line 6  clm Most     The spending is at most 60.
```

`read` shows how Canon takes it: what is taken away is added to the other
side. A condition that comes first on the same line counts too: `every p.
age p >= 18 => age p - 18 <= 5`.

```cn error
num budget: the budget
num spent: the spending
prem Left: budget - spent >= 40
```

```output read
example.cn: line 3: premise `Left` takes away more than there may be: `-` needs `spent <= budget` here, and the premises above do not give it; state it, like `prem Enough: spent <= budget`
```

`-` goes in a comparison in a premise, a rule or a goal. It cannot stand in a
definition, a duty, a chance or a count.

## Values from premises

A premise `w = e` gives the word `w` the value of `e`, once the words in `e`
have values. Here `start` is 2029, so `deadline` is 2034, so `Late` is
proved. The same holds for an equation inside `and`, and for a number about
a thing:

```cn
'person dana: Dana
'person -> num age: the age of
num apps: applications
prem Age: age dana = 3 * 5 + 3
prem Pile: apps = 9 and 0 <= age dana + 2
clm Adult: 18 <= age dana
clm Nine: apps + 1 = 10
```

`age` is a word from a person to a number. `age dana` is 18, from the
arithmetic alone. Canon then computes with that value, so `18 <= age dana`
is proved:

```output check --why example.cn
Adult  proved  The age of Dana is at least 18.
  Premise consistency unknown: no model with up to 3 thing(s); numbers were only tried at some values, not all.
  Follows from Age.
  Not used: Pile.

Nine   proved  Applications plus 1 is 10.
  Premise consistency unknown: no model with up to 3 thing(s); numbers were only tried at some values, not all.
  Follows from Pile.
  Not used: Age.

example.cn: all expectations met.
```

## Numbers nothing fixes

A number with no value from the premises is an unknown, and Canon reasons
about unknowns by their sums and bounds. From `x + y = 40` and `8 <= y` it
proves `x <= 32`, and finds a counterexample to `x <= 31`:

```cn
num x: the first share
num y: the second share
prem Total: x + y = 40
prem Floor: 8 <= y
clm Cap: x <= 32
rfte Tight: x <= 31
```

```output check --why example.cn
Cap    proved           The first share is at most 32.
  Follows from Total and Floor.

Tight  does not follow  The first share is at most 31.
  Every premise can be true while it is false, for example if:
    The first share is 32.
    The second share is 8.

example.cn: all expectations met.
```

The comparisons can come from rules too (`every c. listed c => notice =
60`). A product `x * y`, or `age p` for a person that is not named, counts
as one unknown unless premises give it a value.

## Every number

`every n : num.` and `some n : num.` speak of all whole numbers. The type is
written out unless a word fixes it:

```cn
'item lamp: the lamp
'item -> num price: the price of
'item -> bool dear: is dear
prem Dear: every x : 'item. every n : num. price x = n and n > 10 => dear x
prem Lamp: price lamp = 12
clm C: dear lamp
clm Least: some n : num. every m : num. n <= m
rfte Most: every n : num. n > price lamp
```

```output check --why
C      proved   The lamp is dear.
  Follows from Dear and Lamp.

Least  proved   There is some n such that for every m, n is at most m.
  Follows from no premise at all: it is true by logic alone.
  Not used: Dear and Lamp.

Most   refuted  For every n, the price of the lamp is less than n.
  Its opposite follows from no premise at all: the claim is false by logic alone.
  For example, with every premise true:
    The lamp is dear.

example.cn: all expectations met.
```

Definitions about numbers work too, so parity can be said and used:

```cn
def even := \n : num. some k : num. n = 2 * k
def odd := \n : num. some k : num. n = 2 * k + 1
num left: the left pile
num right: the right pile
prem Left: odd left
prem Right: odd right
clm Both: even (left + right)
rfte Same: left = right
```

```output check --why
Both  proved           even(the left pile plus the right pile).
  Follows from Left and Right.

Same  does not follow  The left pile is the right pile.
  Every premise can be true while it is false, for example if:
    The left pile is 1.
    The right pile is 3.

example.cn: all expectations met.
```

## Limits

Numbers are whole, and Canon uses that: `x < y` means `x + 1 <= y`, and
twice a number is never odd:

```cn
num x: the number of pairs
num y: the number of shoes
prem Pairs: 2 * x = y
clm Odd: not (y = 5)
```

```output check --why
Odd  proved  The number of shoes is not 5.
  Follows from Pairs.

example.cn: all expectations met.
```

The method does not find everything that follows. When Canon has no proof
and no counterexample, the verdict is `unknown`, and says how the search
went. "Only tried at some values" is the sampling note. Canon cannot try
every number. A word a premise fixes takes that value. Any other is tried at
the values that solve the equations, and at values near the numbers the file
mentions. So `does not follow` always comes with a counterexample you can
check, but `unknown` means only "not found". Do not read it as "false".

## The bound that is missing

When a claim fails for want of a number, `--fix` looks for the weakest
single bound that makes it follow. For chances it counts in whole percents:

```cn
'person ann: Ann
'person -> num age: the age of
'person -> bool votes: may vote
prem Rule: every p. age p >= 18 => votes p
rfte C: votes ann
```

```output check --fix
C  does not follow  Ann may vote.
  It would follow with one more bound, the weakest that does it, for example:
    + The age of Ann is at least 18.

example.cn: all expectations met.
```

A bound that gives the claim by itself, or that contradicts the premises, is
not offered.

## What a proof rests on

`--proof` lists the postulates behind a proof. Numbers are built on two:
`INFINITY` (there are infinitely many things) and `SELECT` (a choice can be
made from any non-empty collection). Proofs that split cases also list
`EXCLUDED_MIDDLE` (every statement is true or false). A proof is only as
good as what it assumes, so Canon lists them:

```cn
num x: the first share
num y: the second share
prem Total: x + y = 40
prem Floor: 8 <= y
clm Cap: x <= 32
rfte Tight: x <= 31
```

```output check --proof example.cn
Cap    proved           The first share is at most 32.
  Claim: x <= 32
  Rests on: Total, Floor.
  Not used: none.
  Undeclared assumptions: none.
  Postulates: EXCLUDED_MIDDLE, INFINITY, SELECT.
  Declared premises consistent: certified model with 0 element(s): x := 0; y := 40.
  Total: needed, even given every other declared premise; certified countermodel with 0 element(s): x := 33; y := 8.
  Floor: needed, even given every other declared premise; certified countermodel with 0 element(s): x := 39; y := 1.
  Minimal: yes, and unique among the declared premises (every premise it rests on is needed).

Tight  does not follow  The first share is at most 31.
  Kernel-certified countermodel: every premise holds, the claim fails:
    x := 32
    y := 8

example.cn: all expectations met.
```

A countermodel gives values to the number words, and also to number words
about things (`age dana`). It is checked, not just found.

## See also

- `canon docs words`: declaring `num` words, and `time`
- `canon docs formulas`: `+`, `*` and the comparisons
- `canon docs chances`: probabilities are numbers too
- `canon docs trust`: what a proof guarantees
