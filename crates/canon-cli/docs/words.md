# Words

Every name a formula uses is a word you declare first, with its type and
what it means in English. The same line serves Canon, which checks with the
type, and the reader, who sees the English.

```cn
raining: it is raining
'person dana: Dana
'person eli: Eli
'person -> bool citizen: is a citizen
'person -> bool voter: votes
'person -> 'person -> bool parent: is a parent of
'person -> num age: the age of
num limit: the voting age
prem Statement: raining
prem Property: citizen dana and not voter dana
prem Relation: parent dana eli
prem Number: limit <= age eli
```

```output read
line 9   prem Statement  It is raining.
line 10  prem Property   Both Dana is a citizen and Dana does not vote.
line 11  prem Relation   Dana is a parent of Eli.
line 12  prem Number     The voting age is at most the age of Eli.
```

## Declaring a word

A declaration is `TYPE name: meaning`. The name starts with a lowercase
letter and holds letters, digits and `_`. A name can be declared once, and
only above the lines that use it. The meaning is English text, up to the end
of the line.

The type says what kind of word it is:

| Type | The word is | Example |
|---|---|---|
| `bool` | a statement, true or false | `raining: it is raining` |
| `'person` | a thing of that kind | `'person dana: Dana` |
| `'person -> bool` | a property of such things | `'person -> bool voter: votes` |
| `'person -> 'person -> bool` | a relation between two | `... parent: is a parent of` |
| `num` | a whole number | `num limit: the voting age` |
| `time` | a moment | `time coup: the coup` |
| `'person -> num` | a number for each thing | `... age: the age of` |

A statement can leave out its type: `raining: it is raining` means
`bool raining: it is raining`.

## Things and types

A type that starts with `'` is a kind of thing: `'person`, `'country`,
`'drug`. Name it by using it; there is nothing to declare. Choose a plain
English noun, since Canon uses it in sentences: `Every person is an
adult.`, not `Every thing is an adult.` (a name of one letter, like `'p`,
reads as "thing").

Canon knows nothing about a kind of thing beyond what the file says. Two
words of different kinds cannot be compared or substituted for each other.
Two words of the same kind may be equal, or not, unless a premise says so.

## Properties and relations

A word of type `'person -> bool` is true or false of a person: `citizen
dana`. A word of type `'person -> 'person -> bool` is true or false of two:
`parent dana eli`. Arguments follow the word, separated by spaces, in the
order of the type.

An arrow chain ending in `bool` is a property or relation, as many
arguments as arrows. It can take any kind of thing: `'person -> 'drug ->
bool prescribed: is prescribed`.

The first argument is the subject of the sentence. Mark with `_` where the
others go; without a mark, a second one goes at the end:

```cn
'person ann: Ann
'person bo: Bo
'thing book: the book
'person -> 'thing -> 'person -> bool gives: gives _ to _
'person -> 'person -> bool calls: calls _ back
prem Gift: gives ann book bo
prem Call: not calls bo ann
```

```output read
line 6  prem Gift  Ann gives the book to Bo.
line 7  prem Call  Bo does not call Ann back.
```

## Numbers

`num` is a whole number: 0, 1, 2, and so on. A word of type `'person ->
num` gives one for each person, written `age dana`. Numbers have their own
page: `canon docs numbers`.

## Times

`time` is a moment. Times are compared with `<` ("is before"), `<=`, `>`
and `>=`, and they are in a line: of two different times, one is before the
other. Canon assumes nothing else about them, such as a first time, a last
one, or a time between any two.

```cn
time plot: the plot
time coup: the coup
time trial: the trial
prem First: plot < coup
prem Then: coup < trial
clm Order: plot < trial
rfte Between: some t : time. coup < t and t < trial
```

```output check --why
Order    proved           The plot is before the trial.
  Follows from First and Then.

Between  does not follow  There is some t such that both the coup is before t and t is before the trial.
  Every premise can be true while it is false, for example if:
    In order of time: the plot, the coup, the trial.

example.cn: all expectations met.
```

A word can give a time for each thing: `'person -> time born: the birth of`,
then `born ann < born bo`. Times are not numbers: they cannot be added, or
compared with a `num`.

## What a meaning does

`canon read` builds English from the meanings, so write them to fit.

- A property or relation takes a **verb phrase**, which goes between the
  subjects: `is a citizen`, `votes`, `is a parent of`. Dana is a citizen.
  Dana votes. Dana is a parent of Eli. Canon also negates them correctly:
  `Eli is not a citizen`, `Dana does not vote`.
- A statement takes a **whole sentence**: `it is raining`.
- A thing takes its **name**: `Dana`.
- A number word takes a **noun phrase**: `the voting age`, `the age of`,
  shown as `the age of (Dana)`.

A property whose meaning starts `is a` or `is an` has one more use. Canon
turns it into a noun in sentences about every or some thing:

```cn
'person -> bool citizen: is a citizen
'person -> bool voter: votes
'person -> bool adult: is an adult
prem Rule: every p. citizen p and adult p => voter p
prem Some: some p. citizen p and not voter p
```

```output read
line 4  prem Rule  Every citizen that is an adult votes.
line 5  prem Some  There is a citizen that does not vote.
```

`Every citizen that is an adult votes.` reads better than `For every
person p such that ...`. The two forms mean the same.

A meaning that is a noun phrase does not work as a property. Compare:

```cn
'person dana: Dana
'person -> bool voter: a voter
prem Rule: voter dana
```

```output read
line 3  prem Rule  Dana a voter.
```

`Dana a voter.` is not English. Write `is a voter`. When a property or
relation has no meaning, Canon prints it as written, `voter(Dana)`: still
exact, but not for a reader.

## A second form, after `|`

Canon works out the other forms of a meaning itself: `does not vote` from
`votes`, `Ann and Bo vote` from `Ann votes`. Where its guess is not good
English, write the form after `|`:

- after a verb phrase or a sentence, how it is **denied**: `votes |
  abstains`;
- after a name, `they`, for a name of **several things**: `the famine deaths
  | they`.

```cn
'person bo: Bo
'group deaths: the famine deaths | they
'person -> bool voter: votes | abstains
'group -> bool foreseen: was foreseen
won: the vote was won | the vote was lost
prem Bo: not voter bo
prem Deaths: foreseen deaths
prem Lost: not won
```

```output read
line 6  prem Bo      Bo abstains.
line 7  prem Deaths  The famine deaths were foreseen.
line 8  prem Lost    The vote was lost.
```

This changes only what Canon prints. `not voter bo` is still the denial of
`voter bo`, whatever the two forms say, so write forms that are opposites.

## Names

- **Words** start with a lowercase letter: `dana`, `citizen`, `raining`.
- **Labels** start with a capital letter: `Rule`, `Citizen`. They name
  premises and goals (`canon docs goals`).
- The keywords `use`, `def`, `prem`, `clm`, `rfte`, `qstn`, `rule`, `unl`, `obj`
  and `pref` cannot be word names.
- Every name is declared once. A second `dana` is an error:

```cn error
'person dana: Dana
'person dana: Dana again
```

```output read
example.cn: line 2: `dana` is already declared
```

Canon tells a word from a label by the capital letter, so a statement with a
forgotten keyword (`Rule: ...`) is an error and not a new word.

## Words from another file

`use words.cn` takes the words and definitions of another file, as if they
were written in place of the line. Name the ones you want after a colon to
take only those:

```cn fragment
use words.cn
use law.cn: citizen, voter
```

The file is looked up from the folder of the file that uses it. Its premises
and goals stay behind; the exceptions of a definition (`canon docs rules`)
come with it. A definition needs the words it is made of, so when you name
one, name those too, or Canon says which are missing. A name that is
declared twice is an error, unless both come from the same line of the same
file.

`canon lint` reports an unused word only if you named it.

## Comments

`--` starts a comment that runs to the end of the line. Canon ignores it.

```cn
-- Dana is the only person here.
'person dana: Dana   -- the one we are talking about
'person -> bool citizen: is a citizen
prem Dana: citizen dana
```

A `--` inside a quoted source text is part of the quote, not a comment.

## Declared and unused

A word nothing uses is reported by `canon lint`, since it is probably left
over from an earlier version.

## See also

- `canon docs formulas`: what to write with the words
- `canon docs define`: new words made from old ones
- `canon docs numbers`: number words and arithmetic
- `canon docs goals`: premises, claims and their labels
