# Define

A `def` gives a name to a formula, so you can write it once and use it many
times. It adds no claim about the world: a name is only shorthand for what
it stands for.

```cn
-- A word defined from others.
def neither := \p : bool. \q : bool. not p and not q
rain: it is raining
snow: it is snowing
prem Dry: neither rain snow
clm NoRain: not rain
```

```output read
line 2  def neither  \p. \q. not p and not q
line 5  prem Dry     neither(it is raining, it is snowing).
line 6  clm NoRain   It is not raining.
```

```output check --why
NoRain  proved  It is not raining.
  Follows from Dry.

example.cn: all expectations met.
```

`canon docs define --example` prints this file, and `--run` checks it.

## A name for a formula

The simplest definition names a statement:

```cn
rain: it is raining
def stormy := rain and not rain
def calm := not stormy
prem Calm: calm
rfte Rain: rain
```

```output read
line 2  def stormy  rain and not rain
line 3  def calm    not (rain and not rain)
line 4  prem Calm   It is not the case that both it is raining and it is not raining.
line 5  rfte Rain   It is raining.
```

Where `stormy` appears, Canon uses `rain and not rain`. A definition can
use words declared above it and earlier definitions, never later ones.

## A name with gaps

A definition can take arguments. `\p : bool.` opens a gap named `p`, whose
type follows the colon; a second `\q : bool.` opens another. Whatever you
write after the name fills the gaps in order:

```cn
'person dana: Dana
'person eli: Eli
'person -> bool citizen: is a citizen
'person -> bool resident: lives here
def local := \p : 'person. citizen p and resident p
prem Dana: local dana
prem Eli: resident eli
clm Resident: resident dana
rfte Local: local eli
```

```output check --why
Resident  proved           Dana lives here.
  Follows from Dana.
  Not used: Eli.

Local     does not follow  Both Eli is a citizen and Eli lives here.
  Every premise can be true while it is false, for example if:
    Dana is a citizen and lives here.
    Eli is not a citizen and lives here.

example.cn: all expectations met.
```

So `local` is a new property: true of whoever is a citizen and lives here.
`local dana` means `citizen dana and resident dana`.

Write the type of each gap unless the body fixes it, as with `every x.` in
`canon docs formulas`. A gap Canon cannot type is an error that asks for
one.

## What `read` prints

`canon read` lists each `def` in its own line, as it was written, and shows a
use either spelled out or by its name with the arguments in brackets:
`neither(it is raining, it is snowing)`. Both mean the same.

## Rules

- A name is declared once, and cannot be a word already declared.
- A definition sees only the lines above it.
- Use lowercase, as for words (`canon docs words`).
- A `def` says nothing is true. To use a definition, write a `prem` or a
  goal that mentions it.

## See also

- `canon docs words`: the words a definition is made from
- `canon docs formulas`: what goes after `:=`
- `canon docs goals`: using defined words in premises and claims
