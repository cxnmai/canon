# Confidence

Not every premise is certain. Put a percentage after a premise's label to
say how sure you are of it, and Canon tells you how sure you can be of what
follows.

## Say how sure you are

```cn
'day d: the day of the trip
'day -> bool rain: it rains
'day -> bool wet: the roads are wet
'day -> bool late: we arrive late
'day -> bool sunny: the sun comes out

prem Rain (90%): rain d
prem Roads (95%): every x. rain x => wet x
prem Traffic: every x. wet x => late x
prem Sun (50%): sunny d
clm Late: late d
```

A premise without a percentage is certain. `canon read` shows the others
as "sure":

```output read
line 7   prem Rain (90% sure)   The day of the trip it rains.
line 8   prem Roads (95% sure)  Every day that it rains the roads are wet.
line 9   prem Traffic           Every day that the roads are wet we arrive late.
line 10  prem Sun (50% sure)    The day of the trip the sun comes out.
line 11  clm Late               The day of the trip we arrive late.
```

The claim follows from the premises, but not from certainty alone, so the
verdict says how sure Canon can be:

```output check --why
Late  proved, at least 85% sure  The day of the trip we arrive late.
  Follows from Rain, Roads and Traffic.
  Not used: Sun.
  How sure: at least 85%; each premise's doubt counts against it: Rain 10%, Roads 5%.

example.cn: all expectations met.
```

"At least 85% sure" is a guarantee, not an estimate: if each premise is as
likely as you say, the conclusion is at least that likely. `canon docs confidence --example` prints this file.

The percentage goes after the label, and after the reading if the premise
has one (`canon docs readings`):

```cn fragment
prem Rain [Strong] (90%): rain d
```

## Doubts add up

The rule behind the number is Adams' rule: **the doubt in a conclusion is
at most the doubts of the premises it needs, added together**. A premise
that is 90% sure has 10% doubt; one that is 95% sure has 5%. A conclusion
that needs both has at most 15% doubt, so it is at least 85% sure. Each
uncertain premise you lean on weakens the conclusion, and `--why` lists the
doubts it counted.

Confidence is exact, to any number of decimals:

```cn
rain: it rains
wet: the roads are wet
prem Rain (99.5%): rain
prem Roads (99.75%): rain => wet
clm Wet: wet
```

```output check --why
Wet  proved, at least 99.25% sure  The roads are wet.
  Follows from Rain and Roads.
  How sure: at least 99.25%; each premise's doubt counts against it: Rain 0.5%, Roads 0.25%.

example.cn: all expectations met.
```

A confidence is more than 0% and at most 100%. A premise that is 0% sure
would be one you believe false; state its opposite instead.

```cn error
rain: it rains
prem Rain (0%): rain
```

```output read
example.cn: line 2: a confidence is a percentage above 0 and up to 100, like `(90%)` or `(99.5%)`, got `(0%)`
```

## Premises that are not needed cost nothing

Canon first drops every uncertain premise the goal can be proved without.
In the trip example `Sun` is 50% sure but unused (`Not used: Sun`), so it
costs the conclusion nothing. Say how sure you are of everything you think
relevant; only the doubts of what a proof needs count.

## When the doubts are too large

If the doubts of the premises a claim needs add up to 100% or more, no
guarantee is left:

```cn
'day d: the day of the trip
'day -> bool rain: it rains
'day -> bool wet: the roads are wet
prem Rain (60%): rain d
prem Roads (30%): every x. rain x => wet x
clm Wet: wet d
```

```output check --why
Wet  proved, but the confidences give no lower bound  The day of the trip the roads are wet.
  Follows from Rain and Roads.
  How sure: no lower bound; the doubts of the premises it needs add to 110%: Roads 70%, Rain 40%.

example.cn: all expectations met.
```

The claim is still `proved`: it does follow from those premises. What is
missing is any lower bound on how sure you are of it; here 40% and 70%
doubt add to 110%. Read it as "it follows, but I cannot promise it".

## Conflicting premises

If premises contradict each other, they cannot all be true. `lint` says
whether the confidences allow that:

```cn inconsistent
rain: it rains
prem Rain (90%): rain
prem Dry (80%): not rain
```

```output lint
premises Rain and Dry contradict each other (the kernel derives a contradiction), so anything follows from the premises.
  The confidences can't all hold: premises that conflict need doubts adding to at least 100%, and these add to 30% (Rain 10%, Dry 20%).
example.cn: 1 warning.
```

Premises that cannot all be true have doubts that must add up to at least
100%, since one of them is certainly false. Here they add to only 30%, so
you claim more sureness than any consistent view can have. Lower a
confidence, or fix a premise. When the doubts do add up, `lint` still
reports the conflict, but notes that the confidences allow it:

```cn inconsistent
rain: it rains
prem Rain (60%): rain
prem Dry (30%): not rain
```

```output lint
premises Rain and Dry contradict each other (the kernel derives a contradiction), so anything follows from the premises.
  The confidences allow this: their doubts add to 110%, so at least one of these premises is false.
example.cn: 1 warning.
```

## Weighed goals ignore confidence

Goals that weigh rules and objections (`canon docs rules`) do not use
confidences. A rule is either in or defeated; a verdict there is
`accepted`, not "at least 90% sure":

```cn
rain: it rains
wet: the roads are wet
prem Rain (90%): rain
rule Roads: rain => wet
clm Wet: wet
```

```output check --why
Wet  accepted  The roads are wet.
  Accepted: 1 line of support stands.

example.cn: all expectations met.
```

## Confidence is not a chance

`(90%)` says how sure you are that a premise is true. A chance says what
a premise states about how often something happens: `chance (rain) = 90%`
is a claim about the world, itself true or false, and could be held with
`(95%)` confidence. They combine, but they are different things; see
`canon docs chances` and `canon docs groups`.

## See also

- `canon docs verdicts`: what `proved` guarantees.
- `canon docs chances`: how often things happen.
- `canon docs groups`: rates in a group, applied as uncertain premises.
- `canon docs rules`: weighed goals.
- `canon docs readings`: alternative readings of one premise.
- `canon docs mistakes`: other lint findings.
