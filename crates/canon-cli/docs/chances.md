# Chances

A chance says how often something happens: one case in a hundred, or nine
in ten. Canon does exact arithmetic with chances, so it can tell you what
follows from them, and warn you when a conclusion is a well-known mistake.

## chance (A) and chance (A given B)

`chance (A)` is how often `A` holds among the cases. `chance (A given B)`
is how often `A` holds among the cases where `B` does. The parentheses are
always written. This is the classic test example:

```cn
sick: the patient has the disease
pos: the test comes back positive
prem Rare: chance (sick) = 1%
  "One person in a hundred has the disease."
prem Hit: chance (pos given sick) = 99%
prem Miss: chance (pos given not sick) = 5%
rfte Doom: 50% < chance (sick given pos)
clm Low: chance (sick given pos) < 20%
clm Sum: chance (sick) + chance (not sick) = 100%
```

```output read
line 3  prem Rare  The chance that the patient has the disease is 1%.
                   source: "One person in a hundred has the disease."
line 5  prem Hit   The chance that the test comes back positive given that the patient has the disease is 99%.
                   not in the source
line 6  prem Miss  The chance that the test comes back positive given that the patient does not have the disease is 5%.
                   not in the source
line 7  rfte Doom  The chance that the patient has the disease given that the test comes back positive is more than 50%.
line 8  clm Low    The chance that the patient has the disease given that the test comes back positive is less than 20%.
line 9  clm Sum    The chance that the patient has the disease plus the chance that the patient does not have the disease is 100%.
built in: prem Chances: chances are shares of the cases there are, and there are some.
```

The disease is rare, the test catches almost every case and wrongly flags
one healthy person in twenty. A positive result sounds alarming, but:

```output check --why
Doom  refuted  The chance that the patient has the disease given that the test comes back positive is more than 50%.
  This looks like base-rate neglect: the premises give the chance that the test comes back positive given that the patient has the disease, but the claim is about the chance that the patient has the disease given that the test comes back positive, which also depends on the chance that the patient has the disease.
  Its opposite follows from Rare and Miss.
  Not in the source: Miss.
  For example, with every premise true:
    In about 94.1% of cases, both the patient does not have the disease and it is not the case that the test comes back positive.
    In 4.95% of cases, both the patient does not have the disease and the test comes back positive.
    In 0.01% of cases, both the patient has the disease and it is not the case that the test comes back positive.
    In 0.99% of cases, both the patient has the disease and the test comes back positive.
  Here the chance that the patient has the disease given that the test comes back positive is about 16.7%.

Low   proved   The chance that the patient has the disease given that the test comes back positive is less than 20%.
  Follows from Rare and Miss.
  Not in the source: Miss.
  Not used: Hit.

Sum   proved   The chance that the patient has the disease plus the chance that the patient does not have the disease is 100%.
  Follows from no premise at all: it is true by logic alone.
  Not used: Rare, Hit and Miss.

example.cn: all expectations met.
```

Of every 10,000 people, 100 are sick and 99 of them test positive; of the
9,900 healthy people, 495 test positive. So only 99 of 594 positive tests
are real, about one in six. That is what the counterexample table says
(see "Counterexamples" below). `canon docs chances --example chances`
prints this file.

`A` and `B` are ordinary statements, built with `and`, `or`, `not` and
`=>`, about the words you have declared.

## Comparing chances

A chance is a number between 0% and 100%. Compare it with a percentage, or
with another chance, using `=`, `<`, `<=`, `>` and `>=`. Percentages are
exact to any number of decimals (`0.00014%`). You can also add chances and
multiply them by numbers:

```cn
rain: it rains
wet: the roads are wet
prem A: chance (rain) = 30%
prem B: chance (wet given rain) = 90%
prem Dry: chance (wet given not rain) = 10%
clm Cmp: chance (wet given rain) > chance (wet given not rain)
clm Total: chance (wet) = 34%
clm Times: chance (wet given rain) * 10 = 9
```

```output check --why
Cmp    proved  The chance that the roads are wet given that it does not rain is less than the chance that the roads are wet given that it rains.
  Follows from B and Dry.
  Not used: A.

Total  proved  The chance that the roads are wet is 34%.
  Follows from A, B and Dry.

Times  proved  The chance that the roads are wet given that it rains times 10 is 9.
  Follows from B.
  Not used: A and Dry.

example.cn: all expectations met.
```

A plain number stands for that many times 100%, so `chance (x) * 3 = 1`
says the chance of `x` is exactly a third. `Total` adds the two ways
the roads get wet: 30% of the cases rain, and 90% of those are wet; 70% do
not, and 10% of those are wet. That is 27% + 7% = 34%, which Canon works
out for you.

## Products and different conditions

Canon can compare chances that are multiplied together, or that have
different conditions, when the premises fix the values it needs:

```cn
rain: it rains
wet: the roads are wet
prem Both: chance (rain and wet) = 40%
prem Wet: chance (wet) = 50%
prem Rain: chance (rain) = 60%
rfte Independent: chance (rain and wet) = chance (rain) * chance (wet)
clm Gap: chance (rain and wet) > chance (rain) * chance (wet)
```

```output check
Independent  refuted  The chance that both it rains and the roads are wet is the chance that it rains times the chance that the roads are wet.
Gap          proved   The chance that it rains times the chance that the roads are wet is less than the chance that both it rains and the roads are wet.
example.cn: all expectations met.
```

Here rain and wet roads go together more than if they were independent,
and Canon shows `Independent` is refuted. When the premises do not fix the
values, Canon does not guess; it refuses the file and names the chances
no premise fixes:

```cn error
rain: it rains
wet: the roads are wet
prem A: chance (wet given rain) = 90%
prem B: chance (wet given not rain) = 10%
clm P: chance (rain and wet) = chance (rain) * chance (wet)
```

```output read
example.cn: line 5: Canon can compare chances that are multiplied or have different conditions only when a premise states the value of all but one of them, like `chance (A) = 5%`; no premise states chance (rain and wet) or chance (rain) or chance (wet)
```

## A condition must be possible

`chance (A given B)` only makes sense if `B` can happen. A premise that
uses it says so: it implies `chance (B) > 0%`.

```cn
rain: it rains
wet: the roads are wet
prem A: chance (wet given rain) = 90%
clm Possible: chance (rain) > 0%
```

```output check --why
Possible  proved  The chance that it rains is more than 0%.
  Follows from A.

example.cn: all expectations met.
```

If one premise uses a condition and another says it never happens, the
premises contradict each other, and `lint` reports it. A claim about a condition that cannot
happen is refuted, whatever number it names:

```cn
rain: it rains
wet: the roads are wet
prem Never: chance (rain) = 0%
rfte Wet: chance (wet given rain) = 90%
```

```output check --why
Wet  refuted  The chance that the roads are wet given that it rains is 90%.
  Its opposite follows from Never.
  For example, with every premise true:
    In 100% of cases, both it does not rain and the roads are not wet.
  Here the chance that the roads are wet given that it rains has no value: no case meets its condition.

example.cn: all expectations met.
```

## What Canon assumes

Canon adds one premise to every file with chances, `Chances`: chances are
shares of the cases there are, and there are some. It is why chances add
up to 100%, and why a case that is both `A` and `B` is also `A`. `canon
read` prints it as `built in: prem Chances`, so you cannot name a premise `Chances`.

## Counterexamples as case tables

When a claim about chances does not follow, the counterexample is a table
of cases. Each line says what share of the cases has one combination of
your statements, and the lines add to 100%; the last lines say what the
claim's chances come to there. Here is a classic slip, swapping a
conditional: nine in ten rainy days have wet roads, so nine in ten wet
roads come from rain?

```cn
rain: it rains
wet: the roads are wet
prem A: chance (wet given rain) = 90%
rfte Swap: chance (rain given wet) = 90%
```

```output check --why
Swap  does not follow  The chance that it rains given that the roads are wet is 90%.
  This looks like swapping a conditional: the premises give the chance that the roads are wet given that it rains, which does not settle the chance that it rains given that the roads are wet.
  Every premise can be true while it is false, for example if:
    In about 46.2% of cases, both the roads are not wet and it does not rain.
    In about 5.13% of cases, both the roads are not wet and it rains.
    In about 2.56% of cases, both the roads are wet and it does not rain.
    In about 46.2% of cases, both the roads are wet and it rains.
  Here the chance that it rains given that the roads are wet is about 94.7%.

example.cn: all expectations met.
```

When a claim looks like one of three well-known mistakes, the row says so,
in addition to the counterexample:

- **Swapping a conditional**: from `chance (wet given rain)` to
  `chance (rain given wet)`. The two can be far apart.
- **Base-rate neglect**: judging `chance (sick given pos)` from how good
  the test is while ignoring how rare the disease is. `Doom` above is this.
- **The conjunction fallacy**: rating `A and B` as more likely than `A`.
  Every case where both hold is a case where the first holds, so it can
  never be:

```cn
rain: it rains
wet: the roads are wet
rfte Conj: chance (rain and wet) > chance (rain)
```

```output check --why
Conj  refuted  The chance that it rains is less than the chance that both it rains and the roads are wet.
  This looks like the conjunction fallacy: the chance that both it rains and the roads are wet can never be more than the chance that it rains, since every case where both hold is a case where the first holds.
  Its opposite follows from no premise at all: the claim is false by logic alone.
  For example, with every premise true:
    In about 33.3% of cases, both it does not rain and the roads are not wet.
    In about 33.3% of cases, both it rains and the roads are not wet.
    In about 33.3% of cases, both it rains and the roads are wet.
  Here the chance that it rains is about 66.7%.
  Here the chance that both it rains and the roads are wet is about 33.3%.

example.cn: all expectations met.
```

`lint` names the conjunction fallacy too when your premises commit it.

## Chances and duties

A comparison of chances is about how often things happen among the cases,
so it holds in every situation, like an `always` fact. It can be the
condition of a duty, or part of what a duty requires. A duty cannot go
inside `chance (...)`: write it outside.

```cn
sick: the patient has the disease
pos: the test comes back positive
treat: the clinic treats the patient
prem Rare: chance (sick) = 1%
prem Hit: chance (pos given sick) = 99%
prem Miss: chance (pos given not sick) = 5%
prem Rule: chance (sick given pos) > 10% => ought treat
  "A positive result that is right more than one time in ten is followed up."
clm Follow: ought treat
rfte Certain: chance (sick given pos) > 50%
clm Permitted: may treat
```

```output check --why
Follow     proved   It is required that the clinic treats the patient.
  Follows from Rare, Hit, Miss and Rule.
  Not in the source: Rare, Hit and Miss.

Certain    refuted  The chance that the patient has the disease given that the test comes back positive is more than 50%.
  Its opposite follows from Rare and Miss.
  Not in the source: Rare and Miss.
  For example, with every premise true:
    The clinic treats the patient.
    In about 94.1% of cases, both the patient does not have the disease and it is not the case that the test comes back positive.
    In 4.95% of cases, both the patient does not have the disease and the test comes back positive.
    In 0.01% of cases, both the patient has the disease and it is not the case that the test comes back positive.
    In 0.99% of cases, both the patient has the disease and the test comes back positive.
    In a situation where every duty is met:
      The clinic treats the patient.
  Here the chance that the patient has the disease given that the test comes back positive is about 16.7%.

Permitted  proved   It is permitted that the clinic treats the patient.
  Follows from Rare, Hit, Miss and Rule.
  Not in the source: Rare, Hit and Miss.

example.cn: all expectations met.
```

The chance given a positive test is about 17%, above the threshold of
10%, so treatment is required, though it is far from certain.

## More examples

`canon docs chances --example rates` compares admission rates: women are
admitted more often within each department, yet men more often overall,
because the groups differ in size. `--example triage` is the file above.

## Limits

- Large linked events can exhaust the case or decision budget. See `canon docs limits`.
- Chances cannot sit inside `every` or `some`. To talk about a group, use
  `canon docs groups`.
- `ought`, `may` and `always` cannot go inside `chance (...)`.

## See also

- `canon docs groups`: how often something holds in a group of things.
- `canon docs confidence`: how sure you are of a premise (not a chance).
- `canon docs duties`: `ought`, `may` and `always`.
- `canon docs numbers`: arithmetic on whole numbers.
- `canon docs limits`: everything Canon cannot do.
