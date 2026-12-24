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

The operations are `+` and `*`, and the comparisons are `=`, `<`, `<=`, `>`
and `>=`. There is no subtraction: write `review + 2 <= deadline`, not
`deadline - review >= 2`. Numbers compare as numbers: `<=` is "at most", `>`
is "more than".

```output check example.cn
Late      proved   The project is late.
Early     refuted  The deadline year is less than 2034.
ReviewBy  proved   The review year is at most 2032.
example.cn: all expectations met.
```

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
  Follows from Age.
  Not used: Pile.

Nine   proved  Applications plus 1 is 10.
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

## Limits

Canon's number reasoning is not complete for whole numbers. It knows that
`x < y` means `x + 1 <= y`, and it splits an equation into its two bounds,
so `x + y = 1` gives `x = 0 or x = 1`. That twice a number is never odd is
beyond it. When Canon has no proof and no counterexample, the verdict is
`unknown`, and says how the search went:

```cn
num x: the number of pairs
num y: the number of shoes
prem Pairs: 2 * x = y
qstn Odd: not (y = 5)
```

```output check --why example.cn
Odd  unknown  The number of shoes is not 5.
  No proof found, and no counterexample; numbers were only tried at some values, not all.

example.cn: all expectations met.
```

"Only tried at some values" is the sampling note. Canon cannot try every
number. A word a premise fixes takes that value. Any other is tried at the
values that solve the equations, and at values near the numbers the file
mentions. So `does not follow` always comes with a counterexample you can
check, but `unknown` means only "not found". Do not read it as "false".

A premise that no whole number satisfies, such as `2 * x = 1`, is not
always recognised as a contradiction. A conclusion proved from it says
nothing, and `lint` may not warn. Write numbers so that every premise has a
solution.

Statements cannot yet quantify over numbers: there is no `every n : num.`.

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

- `canon docs words`: declaring `num` words
- `canon docs formulas`: `+`, `*` and the comparisons
- `canon docs chances`: probabilities are numbers too
- `canon docs trust`: what a proof guarantees
