# Duties

Three small words let an argument talk about what ought to be, not only
about what is: `ought` (required), `may` (permitted) and `always` (true
however things turn out). Canon reasons about them exactly as it reasons
about any statement, and it tells you when a set of duties cannot all be
kept.

## ought, may and always

```cn fragment
ought paid dana       -- Dana is required to pay
may paid dana         -- Dana is permitted to pay
always (...)          -- the statement holds in every situation
```

Each takes a statement after it, so `ought (a and b)` and
`ought (every x. owes x => pays x)` are fine. `ought` and `may` are about
what a rule, a law or a promise asks. `always` is for something that cannot
change, whatever anyone does or fails to do; see "Stating what cannot
happen together" below.

## A broken duty is not a contradiction

A statement without these words is about the case as it is. A duty says
how the case should be, not how it is. So you can state a duty and say it
is broken, and Canon accepts both:

```cn
'person dana: Dana
'person -> bool paid: pays the fine
prem Duty: ought paid dana
prem Fact: not paid dana
clm Owed: ought paid dana
clm Unpaid: not paid dana
```

```output check --why
Owed    proved  Dana ought to pay the fine.
  Follows from Duty.
  Not used: Fact.

Unpaid  proved  Dana does not pay the fine.
  Follows from Fact.
  Not used: Duty.

example.cn: all expectations met.
```

Duties and facts do not interfere: `Owed` rests on `Duty` alone, `Unpaid`
on `Fact` alone. Without this, nobody could ever say that someone broke a
rule.

## Negations

Every duty word can be negated, and each form has its own reading:

```cn inconsistent
'person dana: Dana
'person -> bool paid: pays the fine
prem Req: ought paid dana
prem Ban: ought not paid dana
prem Perm: may paid dana
prem Free: may not paid dana
prem Some: not always paid dana
```

```output read
line 3  prem Req   Dana ought to pay the fine.
line 4  prem Ban   Dana ought not to pay the fine.
line 5  prem Perm  Dana may pay the fine.
line 6  prem Free  Dana need not pay the fine.
line 7  prem Some  Not in every situation is it so that Dana pays the fine.
built in: prem Duties: the case's duties can all be met together.
```

(These premises contradict each other; they are here only to be read.)

- `ought not X`: X is forbidden.
- `may not X`: leaving X undone is permitted, so X is not required.
- `not (may X)` is the same as `ought not X`: if X is not even permitted,
  it is forbidden.
- `not (ought X)` is the same as `may not X`: if X is not required,
  leaving it undone is permitted.
- `not always X`: in some situation, X fails.

Canon applies these equivalences itself:

```cn
'person dana: Dana
'person -> bool paid: pays the fine
'person -> bool ate: eats lunch
prem Free: may not paid dana
prem Ban: ought not ate dana
clm NotRequired: not (ought paid dana)
clm NotPermitted: not (may ate dana)
```

```output check --why
NotRequired   proved  Dana need not pay the fine.
  Follows from Free.
  Not used: Ban.

NotPermitted  proved  Dana ought not to eat lunch.
  Follows from Ban.
  Not used: Free.

example.cn: all expectations met.
```

A `not` right in front of `ought`, `may` or `always` is rewritten this
way. What follows the word is an ordinary statement: `ought (a and b)`
requires both, `ought (a or b)` requires that at least one hold.

## Duties can be kept together or not

Canon adds one premise to every file with duties, `Duties`: the case's duties
can all be met together. You never write it, and `canon read` prints it as
`built in: prem Duties`. Two things follow.

An `ought` implies the matching `may`: whatever is required is allowed.

```cn
'person dana: Dana
'person -> bool paid: pays the fine
prem Duty: ought paid dana
clm Allowed: may paid dana
rfte Forbidden: ought not paid dana
```

```output check --why
Allowed    proved   Dana may pay the fine.
  Follows from Duty.

Forbidden  refuted  Dana ought not to pay the fine.
  Its opposite follows from Duty.
  For example, with every premise true:
    Dana pays the fine.
    In a situation where every duty is met:
      Dana pays the fine.

example.cn: all expectations met.
```

And duties that cannot be met together contradict each other, as do a
prohibition and a permission of the same thing:

```cn inconsistent
'person dana: Dana
'person -> bool pays: pays the fine
prem Go: may pays dana
prem Stay: ought not pays dana
```

```output lint
premises Go and Stay conflict: no situation meets every duty and permission they state (the kernel derives a contradiction), so anything follows from the premises.
example.cn: 1 warning.
```

A conflict is not the same as a broken duty. Here no way of acting could
satisfy both premises, so the premises themselves are inconsistent and
anything follows from them. `lint` finds it before you rely on it; it is
worth running `canon lint FILE` on every file with duties. When two rules
conclude clashing duties, they clash like any two rules and a `pref`
decides which wins (`canon docs rules`).

## Stating what cannot happen together

Canon does not know what your words mean, so it does not know that a
payment cannot be both credited and refunded, or that one cannot both leave
and stay. Say so, with `always`:

```cn inconsistent
'person dana: Dana
'person -> bool leaves: leaves the country
'person -> bool stays: stays in the country
prem Stay: ought stays dana
prem Go: may leaves dana
prem Excl: always (every x. leaves x => not stays x)
  "Nobody both leaves and stays."
```

```output lint
premises Stay, Go and Excl conflict: no situation meets every duty and permission they state (the kernel derives a contradiction), so anything follows from the premises.
  Check Excl: it says something holds in every situation (`always`), and the conflict rests on it.
example.cn: 1 warning.
```

Without `Excl` the duty to stay and the permission to leave could both
hold. With it, they cannot, and Canon reports the conflict. It names the
`always` premise the conflict rests on, because this step is the one most
often stated more strongly than the source says: ask whether the source
really rules the combination out. If the premise has a source quote
(the indented line under it), Canon says nothing more. Without one, it adds
"no source quote backs it".

## Counterexamples and the `always` hint

A duty talks about the situations where every duty is kept, which may
differ from the facts stated. A counterexample therefore shows two
pictures: the facts, and a situation where every duty is met. Take a claim
that needs `always` and leave it out:

```cn
'payment p: the payment
'payment -> bool late: arrives late
'payment -> bool credited: is credited to the appropriation
'payment -> bool refunded: is refunded
prem Credit: every x. not late x => ought credited x
  "A payment received on time shall be credited to the appropriation."
prem Refund: every x. late x => may refunded x
prem OnTime: not late p
prem Broken: not credited p
rfte NoRefund: ought not refunded p
```

```output check --why
NoRefund  does not follow  The payment ought not to be refunded.
  Every premise can be true while it is false, for example if:
    The payment does not arrive late, is not credited to the appropriation, and is not refunded.
    In a situation where every duty is met:
      The payment does not arrive late, is credited to the appropriation, and is refunded.
    Situations where every duty is met may differ from the facts stated; write `always (...)` for a fact that cannot change.

example.cn: all expectations met.
```

In the situation where the duty is met the payment is credited, and
nothing says it cannot also be refunded, so the claim does not follow. The
hint at the end names the remedy: write `always (...)` for a fact that
cannot change. Add this premise and the claim follows:

```cn fragment
prem Excl: always (every x. refunded x => not credited x)
```

`canon docs duties --example duties` prints the full example, which does
so.

## Duties for when a duty is broken

A duty that applies only once another is broken is easy to misstate.
Take "if I do not help, I ought not to tell", next to a duty to tell if I
help. Written with the `ought` over the whole conditional, the premises
conflict:

```cn inconsistent
help: I help
tell: I tell
prem Help: ought help
prem Broken: not help
prem Rep: not help => ought not tell
prem Tell: ought (help => tell)
```

```output lint
premises Help, Broken, Rep and Tell conflict: no situation meets every duty and permission they state (the kernel derives a contradiction), so anything follows from the premises.
  The conflict depends on how Tell is read: with the modal on its consequent only, it no longer conflicts: If I help, then it is required that I tell.
example.cn: 1 warning.
```

`ought (help => tell)` says that in every situation where the duties are
met, helping goes with telling. Together with `ought help` that makes
telling a duty, which clashes with `Rep`. What the source means is often
`help => ought tell`: if I do help, I ought to tell. That says nothing
once I fail to help, and the conflict disappears:

```cn
help: I help
tell: I tell
prem Help: ought help
prem Broken: not help
prem Rep: not help => ought not tell
prem Tell: help => ought tell
clm Silent: ought not tell
```

```output lint
example.cn: no warnings.
```

```output check
Silent  proved  It is required that it is not the case that I tell.
example.cn: all expectations met.
```

`lint` says when a different reading of a premise would remove a conflict,
as it did above. Check that the premise says what its source says.

## See also

- `canon docs rules`: rules that conclude duties, and which wins.
- `canon docs mistakes`: patterns Canon points out in arguments.
- `canon docs verdicts`: what proved, refuted and does not follow mean.
- `canon docs goals`: source quotes on premises.
