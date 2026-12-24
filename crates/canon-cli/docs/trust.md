# Trust

When Canon says `proved`, what do you have to take on faith? This page
lists it: a small piece of code, three assumptions, and your own premises.
Everything else is checked.

## The kernel is the only thing trusted

All the code that can make a theorem lives in one crate, `canon-kernel`:
under 2,000 lines, written in the LCF style (the design of the HOL and
Isabelle provers), with no `unsafe` code and no dependencies. A theorem (a
`Thm`) can only be built by the kernel's few primitive inference rules:
reflexivity, transitivity, abstraction, beta reduction, modus ponens for
equations, instantiation, and the ways of adding a definition or a
postulate. Code outside the kernel cannot forge one; the type system forbids
it.

Every other part of Canon is untrusted, because its output is checked:

- **Parsing and English.** Wrong parsing or wrong English cannot make a false
  theorem. It can make a theorem about something other than what you meant;
  see below.
- **Automation.** The prover that searches for proofs is untrusted. Whatever
  it finds is replayed through the kernel's rules, and a proof the kernel
  refuses is not a proof.
- **Model search.** When a claim does not follow, a search (a SAT solver) looks
  for a situation where every premise is true and the claim is false. The
  search is untrusted too. The situation is certified by evaluation: the
  kernel proves each premise true there and the claim false there, as
  theorems with no assumptions. A countermodel Canon prints is one the kernel
  agreed with.
- **Chance arithmetic.** Reasoning about chances is turned into counting
  over the kinds of case, and that counting is kernel-checked like any other
  proof.

So a bug in the untrusted parts can make Canon miss a proof or fail to find a
counterexample (verdict `unknown`, see `canon docs verdicts`). It cannot
turn a false claim into `proved`, or a claim that follows into a certified
counterexample.

## Three postulates

A theorem is true from its definitions plus the postulates it uses. The
kernel records which postulates every theorem uses. There are three:

- `INFINITY`: there are infinitely many things. Numbers are built on it.
- `SELECT`: choice, if something has a property then a chosen one has it.
  Numbers use it too.
- `EXCLUDED_MIDDLE`: every statement is true or false (`p or not p`).
  Classical reasoning needs it: proofs by contradiction, a formula that
  quantifies over true and false, and the counting behind chances.

`canon check --proof` lists them for each proved goal. A proof from plain
premises uses none:

```cn
'person dana: Dana
'person -> bool citizen: is a citizen
'person -> bool voter: votes
prem Rule: every p. citizen p => voter p
prem Dana: citizen dana
clm Votes: voter dana
```

```output check --proof plain.cn
Votes  proved  Dana votes.
  Claim: voter dana
  Rests on: Rule, Dana.
  Not used: none.
  Undeclared assumptions: none.
  Postulates: none.
  Declared premises consistent: certified model with 1 element(s): citizen := {person·1·0}; dana := person·1·0; voter := {person·1·0}.
  Rule: needed, even given every other declared premise; certified countermodel with 1 element(s): citizen := {person·1·0}; dana := person·1·0; voter := {}.
  Dana: needed, even given every other declared premise; certified countermodel with 1 element(s): citizen := {}; dana := person·1·0; voter := {}.
  Minimal: yes, and unique among the declared premises (every premise it rests on is needed).

plain.cn: all expectations met.
```

`Rests on` is the premises the proof used. `Not used` is the declared
premises it did not need. `Undeclared assumptions` is anything the proof
leaned on that you did not state; here, none. Each
premise it rests on is shown to be needed, by a certified countermodel with
that premise alone removed.

A proof about numbers rests on `INFINITY` and `SELECT`:

```cn
num age: Dana's age
prem Age: age = 3 * 5 + 3
clm Adult: 18 <= age
```

```output check --proof numbers.cn
Adult  proved  Dana's age is at least 18.
  Claim: 18 <= age
  Rests on: Age.
  Not used: none.
  Undeclared assumptions: none.
  Postulates: INFINITY, SELECT.
  Declared premises consistent: certified model with 0 element(s): age := 18.
  Age: needed, even given every other declared premise; certified countermodel with 0 element(s): age := 17.
  Minimal: yes, and unique among the declared premises (every premise it rests on is needed).

numbers.cn: all expectations met.
```

Reasoning that has to split a statement into true and false needs
`EXCLUDED_MIDDLE`. From "if it does not rain it pours" and "it does not
pour", it rains:

```cn
bool a: it rains
bool b: it pours
prem P: not a => b
prem Q: not b
clm C: a
```

```output check --proof classical.cn
C  proved  It rains.
  Claim: a
  Rests on: P, Q.
  Not used: none.
  Undeclared assumptions: none.
  Postulates: EXCLUDED_MIDDLE.
  Declared premises consistent: certified model with 0 element(s): a := T; b := F.
  P: needed, even given every other declared premise; certified countermodel with 0 element(s): a := F; b := F.
  Q: needed, even given every other declared premise; certified countermodel with 0 element(s): a := F; b := T.
  Minimal: yes, and unique among the declared premises (every premise it rests on is needed).

classical.cn: all expectations met.
```

The proof of a chance claim lists all three: a chance is a number, and a statement about chances is
settled by counting cases.

```cn
bool a: it rains
prem R: chance (a) = 30%
clm C: chance (not a) = 70%
```

```output check --proof chance.cn
C  proved  The chance that it does not rain is 70%.
  Claim: chance (not a) = 70%
  Rests on: R.
  Not used: Chances.
  Undeclared assumptions: none.
  Postulates: EXCLUDED_MIDDLE, INFINITY, SELECT.
  Declared premises consistent: certified model with 0 element(s): cell·0 := 7; cell·1 := 3.
  R: needed, even given every other declared premise; certified countermodel with 0 element(s): cell·0 := 10; cell·1 := 3.
  Minimal: yes, and unique among the declared premises (every premise it rests on is needed).

chance.cn: all expectations met.
```

A postulate is an assumption about logic and numbers, not about the world.
They are the ones every mathematician working with whole numbers and
classical logic already accepts.

## Premises Canon adds

Two premises are built in, and appear when a file needs them:

- `Duties`, in a file that uses `ought`, `may` or `always`: the case's duties can
  all be met together. This is what makes duties that cannot be met
  together contradict each other (`canon docs duties`).
- `Chances`, in a file that uses chances: chances are shares of the cases there
  are (`canon docs chances`). The chance proof above lists it as `Not
  used: C`: a proof does not always need it.

They are listed with your premises when a proof rests on them, as `Duties` does
here:

```cn
bool paid: the bill is paid
prem Pay: ought paid
clm Can: may paid
```

```output check --proof duty.cn
Can  proved  It is permitted that the bill is paid.
  Claim: may paid
  Rests on: Duties, Pay.
  Not used: none.
  Undeclared assumptions: none.
  Postulates: none.
  Definitions used: may_at, ought_at.
  Declared premises consistent: certified model with 1 element(s): actual := situation·1·0; ideal := {(situation·1·0, situation·1·0)}; paid := {situation·1·0}.
  Duties: needed, even given every other declared premise; certified countermodel with 1 element(s): actual := situation·1·0; ideal := {}; paid := {}.
  Pay: needed, even given every other declared premise; certified countermodel with 1 element(s): actual := situation·1·0; ideal := {(situation·1·0, situation·1·0)}; paid := {}.
  Minimal: yes, and unique among the declared premises (every premise it rests on is needed).

duty.cn: all expectations met.
```

## What the kernel does not check

Canon certifies what follows from your premises. It does not and cannot
check:

- **Whether a premise is true.** `prem Rule: every p. citizen p => voter p`
  is true in Canon because you said so. A proved claim is exactly as good as
  the premises it rests on, which `--why` lists. Confidence
  (`canon docs confidence`) lets you say how sure you are of one, and Canon
  then says how sure the conclusion is.
- **Whether a formula says what its English says.** The English that
  `canon read` prints is generated from the formula, not the other way
  round. If the formula is not what you meant, every verdict is about the
  wrong thing. Read the English before you read the verdicts.
- **Whether a formula matches its source.** A source quote after a premise
  is kept with it and printed by `read`, but Canon does not understand it.
  `canon lint` compares quote and formula by keywords and warns when the
  quote says "every", "not", "if", "must" or a hedge and the formula does
  not (`canon docs mistakes`). That is a prompt to compare, not a proof of
  agreement.
- **Defeasible reasoning is judgement.** `rule`, `obj`, `unl` and `pref`
  lines are your statements about what presumably holds and what wins a
  clash. Canon works out what is accepted from them, with each strict step
  checked, but the rules themselves are declared data (`canon docs rules`).

## See also

- `canon docs verdicts`: what each verdict guarantees
- `canon docs mistakes`: what `lint` can catch in a premise
- `canon docs limits`: what Canon cannot decide yet
- `canon docs numbers`, `canon docs duties`, `canon docs chances`
