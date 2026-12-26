# Formulas

A formula says something about your words. It is built from words with a
few connectives and two quantifiers. `canon read` prints every formula as an
English sentence, so you can check that it says what you meant.

## Connectives

```cn inconsistent
'person dana: Dana
'person -> bool citizen: is a citizen
'person -> bool voter: votes
rain: it is raining
wet: the street is wet
cold: it is cold
prem Not: not rain
prem And: rain and wet
prem Or: rain or cold
prem If: rain => wet
prem Same: wet = cold
prem Apply: citizen dana
```

```output read
line 7   prem Not    It is not raining.
line 8   prem And    Both it is raining and the street is wet.
line 9   prem Or     Either it is raining or it is cold.
line 10  prem If     If it is raining, then the street is wet.
line 11  prem Same   The street is wet exactly when it is cold.
line 12  prem Apply  Dana is a citizen.
```

| Write | Read | True when |
|---|---|---|
| `not A` | A is not so | A is false |
| `A and B` | both A and B | both are true |
| `A or B` | either A or B | at least one is true (both is allowed) |
| `A => B` | if A, then B | A is false, or B is true |
| `A = B` | A exactly when B | both are true, or both are false |

`A => B` says nothing when A is false: "if it rains the street is wet" is
not broken by a dry day. `=` between statements says that they stand or fall
together. Between two things, `x = y` says they are the same thing.

A word followed by its arguments is a statement: `citizen dana`,
`parent dana eli`. Arguments come in the order of the type, separated by
spaces (`canon docs words`).

`T` is the statement that is always true, and `F` the one that is never
true.

## Every and some

`every x. FORMULA` says the formula holds whatever `x` stands for.
`some x. FORMULA` says it holds for at least one `x`.

```cn inconsistent
'person -> bool citizen: is a citizen
'person -> bool voter: votes
'person -> 'person -> bool parent: is a parent of
prem Rule: every p. citizen p => voter p
prem Exception: some p. citizen p and not voter p
prem Parents: every p. some q. parent q p
```

```output read
line 4  prem Rule       Every citizen votes.
line 5  prem Exception  There is a citizen that does not vote.
line 6  prem Parents    For every p, there is some q such that q is a parent of p.
```

The letter after `every` or `some` is a name for the thing the formula talks
about. It is not a declared word and means nothing outside its formula.
`every p. citizen p => voter p` is the usual way to say "every citizen
votes": `every` with `=>`. And `some p. citizen p and not voter p` is the
usual way to say "some citizen does not vote": `some` with `and`.

### What `x` ranges over

Canon works out the type of `x` from how the formula uses it. In
`citizen p`, `p` must be a person, so the quantifier is about people. A
comparison with a thing fixes it too: `some x. x = dana`.

Sometimes nothing fixes it. Then write the type after the name:

```cn error
'person dana: Dana
prem Same: every x. every y. x = y
```

```output read
example.cn: line 2: the formula does not fix the type of `x`; write it: `x : ty.`
  prem Same: every x. every y. x = y
                   ^
```

```cn
'person dana: Dana
prem Same: every x : 'person. every y : 'person. x = y
```

```output read
line 2  prem Same  For every x, for every y, x is y.
```

## Counting

`count x. (...)` is how many things meet a condition. Compare it with a
written-out number, using `=`, `<`, `>`, `<=` or `>=`. Like `chance x. (...)`,
it takes its condition in brackets.

```cn
'person ann: Ann
'person bo: Bo
'person -> bool judge: is a judge
'person -> bool dissents: dissents
prem Bench: count x. (judge x) = 3
prem Alone: count x. (judge x and dissents x) <= 1
prem Ann: judge ann and dissents ann
prem Bo: judge bo and dissents bo
clm Same: ann = bo
clm Someone: some x. judge x and not dissents x
```

```output check
Same     proved  Ann is Bo.
Someone  proved  There is a judge that does not dissent.
example.cn: all expectations met.
```

Counts and `distinct` generate definitions. Listing different witnesses takes
one comparison per pair. A cover can use just one test per witness.
`CANON_EXPANSION_TERMS` sets the estimated work budget per definition
(default 2048). Kernel depth and proof search still limit large inputs.

A count is not a number word. It cannot be
added, or compared with another count or with a `num`. `canon docs limits`
says which arguments about counts are too hard for the search.

## Different things

Two names may name one thing (`canon docs limits`). `distinct` says that
all the things listed after it are different:

```cn
'person ann: Ann
'person bo: Bo
'person cy: Cy
prem Diff: distinct ann bo cy
clm Two: not (ann = cy)
```

```output read
line 4  prem Diff  Ann, Bo and Cy are all different.
line 5  clm Two    Ann is not Cy.
```

It is short for `not (ann = bo) and not (ann = cy) and not (bo = cy)`.

## Grouping

Without parentheses, the connectives bind in this order, tightest first:

1. a word with its arguments: `citizen p`
2. `=`
3. `not`
4. `and`
5. `or`
6. `=>`

So `not rain and wet` is `(not rain) and wet`, and `rain or wet and cold` is
`rain or (wet and cold)`. Use parentheses whenever you doubt it; they cost
nothing and `canon read` shows how Canon grouped:

```cn
rain: it is raining
wet: the street is wet
cold: it is cold
prem A: not rain and wet
prem B: rain or wet and cold
prem C: (rain or wet) and cold
prem D: rain => wet => cold
prem E: (rain => wet) => cold
prem F: not (rain and wet)
```

```output read
line 4  prem A  Both it is not raining and the street is wet.
line 5  prem B  Either it is raining or both the street is wet and it is cold.
line 6  prem C  Both either it is raining or the street is wet, and it is cold.
line 7  prem D  If it is raining, then if the street is wet, then it is cold.
line 8  prem E  If (if it is raining, then the street is wet), then it is cold.
line 9  prem F  It is not the case that both it is raining and the street is wet.
```

Two things to watch:

- `=>` groups to the right: `A => B => C` is `A => (B => C)`. A chain of
  `=>` is rarely what you mean. `=` takes no chain at all: write
  `(A = B) and (B = C)`.
- `every` and `some` reach as far right as they can. In `every p. citizen p
  => rain` the `rain` is inside, and Canon reads it as "for every citizen,
  it is raining". To close the quantifier first, write
  `(every p. citizen p) => rain`.

## Lambdas

`\x. FORMULA` makes a small function of `x`. You only need it in a `def`,
which gives a name to a formula with a gap in it (`canon docs define`).
Everywhere else, write the formula itself.

## What `read` prints

`canon read` picks the plainest English that is still exact:

- `A and B` as `both A and B`, and `A or B` as `either A or B`;
- `every p. citizen p => voter p` as `Every citizen votes.`, because a word
  whose meaning starts with `is a` can serve as a noun;
- anything it cannot say that way as `for every p, ...` or `there is some p
  such that ...`;
- a group inside a group in parentheses, so the grouping is never a guess.

If a sentence is not what you meant, change the formula and read again.
Check before anything else.

## See also

- `canon docs words`: the words a formula is built from
- `canon docs goals`: where a formula goes, as a premise or a claim
- `canon docs define`: new words made from formulas
- `canon docs numbers`: `+`, `*`, `<` and the rest, for number words
- `canon docs duties`: `ought`, `may` and `always`
