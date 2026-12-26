# Goals

An argument has two kinds of lines: premises, which you take as given, and
goals, which ask something of them. Every one of these lines starts with a
keyword and a label.

| Line | Meaning |
|---|---|
| `prem Label: FORMULA` | a premise: taken as true |
| `clm Label: FORMULA` | a claim: you expect it to follow |
| `rfte Label: FORMULA` | a refutation: you expect it not to follow |
| `qstn Label: FORMULA` | a question: you only want the verdict |

`rfte` is short for refute. The formula is written with your words
(`canon docs formulas`). Premises are the only lines that say what is so;
a goal never changes what the premises say.

```cn
rain: it is raining
wet: the street is wet
cold: it is cold
prem Rule: rain => wet
prem Cold: cold => wet
prem Rain: rain
clm Wet: wet
rfte Chilly: cold
qstn Both: wet and cold
```

```output check
Wet     proved           The street is wet.
Chilly  does not follow  It is cold.
Both    does not follow  Both the street is wet and it is cold.
example.cn: all expectations met.
```

## What you expect

A `clm` is met when the claim is proved. An `rfte` is met when it is not:
the claim does not follow, or it is refuted. Neither is met when the
premises contradict each other, since then anything follows. A `qstn` is
always met; it reports the verdict and expects nothing. `canon docs verdicts` has the full
table and the exit status.

Use `rfte` for a conclusion that sounds plausible but should not follow, as
in a fallacy. Then `check` fails if someone later adds a premise that makes
it follow.

## Labels

A label starts with a capital letter and is one word. Every label names one
line: using `Rule` for two lines is an error, and so is a goal named like a
premise.

```cn error
rain: it is raining
prem Rain: rain
clm Rain: rain
```

```output read
example.cn: line 3: `Rain` is already declared
```

Verdicts, `--why` and `from` lists all refer to lines by label, so choose
names a reader can follow: `Rule`, `Abode`, `Citizen`.

Words start lowercase, labels uppercase (`canon docs words`). The one
exception to one line per label is a premise with several readings, which
share a label (`canon docs readings`).

## A goal sees only the lines above it

Canon reads the file top to bottom. A goal uses the premises written
before it, and nothing after:

```cn
rain: it is raining
wet: the street is wet
prem Rule: rain => wet
rfte Early: wet
prem Rain: rain
clm Late: wet
```

```output check --why
Early  does not follow  The street is wet.
  Every premise can be true while it is false, for example if:
    It is not raining.
    The street is not wet.

Late   proved           The street is wet.
  Follows from Rule and Rain.

example.cn: all expectations met.
```

`Early` does not follow because `Rain` is not yet stated. `Late` has both.
Put premises first and goals last unless you want to see how a verdict
changes as premises are added.

## Choosing premises with `from`

`from` lists the premises a goal may use, by label:

```cn
rain: it is raining
wet: the street is wet
cold: it is cold
prem Rule: rain => wet
prem Rain: rain
prem Cold: cold => wet
clm Wet from Rule, Rain: wet
rfte Alone from Rule: wet
```

```output check --why
Wet    proved           The street is wet.
  Follows from Rule and Rain.

Alone  does not follow  The street is wet.
  Every premise can be true while it is false, for example if:
    It is not raining.
    The street is not wet.

example.cn: all expectations met.
```

Without `from`, a goal uses every premise above it. With it, only the ones
named, and only if they are above the goal. Naming a line that does not
exist yet is an error. Use `from` to test whether a conclusion holds on a
narrower base, for instance to compare two sets of premises.

## Building on an earlier claim

`from` can also name an earlier `clm`, which makes it a step on the way:

```cn
rain: it is raining
wet: the street is wet
slip: people slip
prem Rain: rain
prem Rule: rain => wet
prem Slip: wet => slip
clm Wet from Rain, Rule: wet
clm Fall from Wet, Slip: slip
```

```output check --why
Wet   proved  The street is wet.
  Follows from Rain and Rule.

Fall  proved  People slip.
  Follows from Wet and Slip.

example.cn: all expectations met.
```

A claim is used only where `from` names it; a goal without `from` uses the
premises alone. When the claim it is built on is not proved, a goal is not
met either, and says so:

```cn fragment
clm Early from Rain: wet
clm Later from Early, Slip: slip
```

```text
Early  does not follow         The street is wet.   ✗ expected to follow (clm)
Later  proved, if Early holds  People slip.   ✗ Early is not proved
```

Splitting a long argument into steps like this also makes each step easier
for Canon to prove.

## Source quotes

Most arguments come from a text. Keep the author's words beside the formula:
put them in double quotes after the statement, on the same line or indented
on the next.

```cn
'person dana: Dana
'person -> bool abode: has the right of abode
'person -> bool excluded: is excluded
'person -> bool citizen: becomes a citizen
prem Rule: every p. abode p and not excluded p => citizen p
  "Anyone with the right of abode who is not excluded becomes a citizen."
prem Abode: abode dana "Dana has the right of abode."
prem Clean: not excluded dana
clm Citizen: citizen dana
  "Dana becomes a citizen."
```

```output read
line 5  prem Rule    Every person that has the right of abode and is not excluded becomes a citizen.
                     source: "Anyone with the right of abode who is not excluded becomes a citizen."
line 7  prem Abode   Dana has the right of abode.
                     source: "Dana has the right of abode."
line 8  prem Clean   Dana is not excluded.
                     not in the source
line 9  clm Citizen  Dana becomes a citizen.
                     source: "Dana becomes a citizen."
```

Once a file quotes its source anywhere, a premise or rule without a quote is
one you added: `read` marks it `not in the source`, and `--why` lists the
added lines a result depends on. An argument often needs a step its author
left unsaid, and this shows which. The verdict is the same either way.

A quote is for the reader. Canon never parses it, and a quote is never a
premise by itself: only the formula counts. `read` prints the quote under
the English, so a reader can compare the three: the source, Canon's
English, and the formula.

`canon lint` compares them in a rough way. It reports a quote that says
`not`, `every`, `some`, `if` or `ought` when the formula has no such
operator, and a quote that hedges ("usually", "probably") on a plain `prem`:

```cn
'person -> bool abode: has the right of abode
'person -> bool citizen: becomes a citizen
prem Rule: every p. abode p => citizen p
  "Anyone with the right of abode who is not excluded becomes a citizen."
```

```output lint
line 3: prem Rule: the source says "not", but the formula has no `not`. Compare them with `canon read`.
example.cn: 1 warning.
```

A finding is a prompt to look again, not a proof of a mistake. Here the
source has an exception and the formula dropped it, so the formula claims
more than the source does.

## See also

- `canon docs verdicts`: what each goal's result means
- `canon docs formulas`: what goes after the colon
- `canon docs rules`: `rule`, `unl`, `obj` and `pref`
- `canon docs readings`: more than one formula for a source
- `canon docs start --example gap`: an argument with a source quote
