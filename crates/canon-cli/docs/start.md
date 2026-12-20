# Start

A Canon file holds one argument: the words it uses, the premises it starts
from, and the conclusions it claims. Canon reads every line back in English,
then checks each conclusion.

## Write an argument

Save this as `vote.cn`:

```cn
'person dana: Dana
'person -> bool citizen: is a citizen
'person -> bool voter: votes
prem Rule: every p. citizen p => voter p
prem Dana: citizen dana
clm Votes: voter dana
```

The first three lines declare words. `dana` is a thing of type `'person`,
whose English name is "Dana". `citizen` and `voter` are true or false of a
person; after the colon comes what they mean in English. The `prem` lines
are premises, each with a label: every citizen votes, and Dana is a citizen.
The `clm` line is a claim, a conclusion you expect to follow: Dana votes.

## See what Canon understood

`canon read` prints each statement in English. Read it before anything else:
if a line does not say what you meant, fix the formula first.

```output read vote.cn
line 4  prem Rule  Every citizen votes.
line 5  prem Dana  Dana is a citizen.
line 6  clm Votes  Dana votes.
```

## Check it

`canon check` prints one row per goal: its label, its verdict, and the goal
in English.

```output check vote.cn
Votes  proved  Dana votes.
vote.cn: all expectations met.
```

`--why` adds what each verdict rests on. A proved claim lists exactly the
premises the proof uses:

```output check --why vote.cn
Votes  proved  Dana votes.
  Follows from Rule and Dana.

vote.cn: all expectations met.
```

## When a claim does not follow

Change the argument: Dana votes, so is she a citizen? That is a common slip,
reasoning backwards along a rule. Save this as `backwards.cn`, with the goal
marked `rfte`, short for refute: a goal you expect not to follow.

```cn
'person dana: Dana
'person -> bool citizen: is a citizen
'person -> bool voter: votes
prem Rule: every p. citizen p => voter p
prem Dana: voter dana
rfte Citizen: citizen dana
```

`--why` shows a counterexample, a situation where every premise is true and
the claim is false. `--fix` says what would make it follow:

```output check --why --fix backwards.cn
Citizen  does not follow  Dana is a citizen.
  Why:
    Every premise can be true while it is false, for example if:
      Dana is not a citizen and votes.
  Fix:
    It would follow with one more premise, for example:
      + Every person that votes is a citizen.   (the same as Rule read both ways ("if and only if"))

backwards.cn: all expectations met.
```

Each goal says what you expect, so `check` can tell you when you are wrong:
it exits with status 0 when every goal meets its expectation, and 1 when one
does not. A `qstn` goal asks without expecting either answer.

## Next

- `canon docs verdicts`: what each verdict guarantees.
- `canon docs words`, `formulas` and `goals`: the language, line by line.
- `canon docs start --example gap` prints a longer example with a source
  quote; `--run gap` shows it checked.
- `canon docs` lists every topic.
