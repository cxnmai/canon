# Features Canon could use

What stands between Canon and formalizing more real arguments, found by writing arguments from philosophy, law, science and everyday life as `.cn` files and noting where the language, the prover or the output got in the way. Every example here was run; the behaviour described is what Canon does today. `canon docs limits` lists the limits from the user's side.

The order is by how often a real argument ran into the gap, weighed against how much work it looks like.

## First

### 1. Lemmas: use a proved claim as a premise

Real arguments go in steps. Canon proves each goal from the premises alone, and `from` accepts only premises:

```
clm L: tall ann or tall bo
clm M from L: tall bo or tall ann     -- error: no premise `L` before this line
```

A step form (`step L from A, B: ...`) would let the file show the argument's structure, let Canon say *which step* fails, and make long arguments faster to prove. A step that is not proved must not silently support later ones: its failure should carry over to their verdicts. The kernel already composes such proofs (`disch`, then modus ponens).

### 2. Unstated premises

Arguments leave premises out. `--fix` proposes some, but nothing in the file can say "the author does not state this, I supply it". A marker (`prem Bridge [assumed]: ...`, or a keyword of its own) would let `read` list supplied premises apart from the source's, and let each goal say which of its supports the author never stated.

### 3. Different names, different things

`ann` and `bo` may be the same person unless a premise denies it. That is sound, but most authors mean two people. Two steps:

- prefer counterexamples where different names are different things, and say so when only a merged one exists;
- a line such as `distinct ann bo cy` instead of one `not (a = b)` per pair (ten for five names).

### 4. Counting: exactly, at least, at most, most

"At most one person can win", "exactly two witnesses", "most voters" have no short form. `at least 2 x. p x`, `exactly 1 x. p x` can be definitions over `some` and `=`. "Most" needs counting over a finite domain, or the existing `chance x. (...) > 50%`, which `canon docs groups` could point to.

### 5. Belief, knowledge and other attitudes

`believes ann rain` works, but Canon identifies any two statements with the same truth value (`canon docs limits`, "Belief, knowledge ..."), so it cannot tell believing one truth from believing another. Arguments about knowledge, intention, testimony and trust need that. Canon already treats duties with situations (`ought_at`); a relation per person over the same situations would give `knows ann (...)` and `believes ann (...)` with the same machinery. Until then, `lint` could warn about words that take statements.

### 6. Who says what

Debates, court opinions and papers with replies have speakers. `obj` marks an objection, not whose it is. With a speaker on a line (`prem [Smith] Rule: ...`), Canon could check each side for consistency, find the premises both sides accept, and name the exact statement they disagree about.

## Formulas

### 7. Conditional and personal duties

- `ought (A given B)` is rejected: `given` goes only inside a chance. Writing `B => ought A` or `ought (B => A)` runs into the known puzzles (Chisholm's; `lint` detects the conflict but the language has no form that avoids it). A two-place duty would.
- A duty has no bearer: "Ann ought to see to it that Bo is paid" and "Bo ought to be paid" are the same formula.
- All duties are absolute. Weighing one against another needs `rule` and `pref`.

### 8. Time

"Was", "will", "until", "since" have to be spelled out with a type of times and an order relation. At least an ordered type (`before`, `after`) with its laws built in would help causal and historical arguments; tense operators over the same machinery as duties would be the next step.

### 9. Numbers

- Quantifying over numbers is an error ("not supported yet"), so "every price above 10" cannot be stated.
- No subtraction, division, decimals or units. The error now shows how to rewrite `a - b = c`; `a - b` could be accepted wherever the premises give `b <= a`.
- Whole-number reasoning is partial: from `2 * x = y`, Canon does not see that `y = 5` is impossible. Parity and divisibility need a real integer procedure (Omega or cutting planes) with kernel-checked steps.

### 10. Chances

- No chances inside `every` or `some`, so "each patient has a 5% risk" must be stated per patient or for the group.
- A product or ratio of chances needs all but one of its values stated, so Simpson's paradox cannot be posed in general form.
- Independence has to be written as an equation; `independent a b` would be clearer and could be checked by `lint`.
- A group's rate gives way to a narrower group's only when the narrower condition contains the broader one (`smoker x and heavy x`). From `every x. heavy x => smoker x` Canon does not see it, and reports the two rates as contradicting each other.

### 11. Meanings

- Plurals: "The famine deaths does not cost ...". Canon cannot tell that a name is plural; a mark on the word would do.
- Past and compound verbs: only the first verb of a meaning is negated on the verb, and only in the present tense and with common auxiliaries. Everything else is "It is not the case that ...". An optional second form (`voter: votes | does not vote`) would settle every case.
- Tense, mood and stress of the source are lost; `read` cannot warn about it.

## Weighing (`rule`, `obj`, `unl`, `pref`)

### 12. Confidence in weighed goals

Confidences of premises are ignored once a goal weighs rules, and a rule cannot have one (`rule R (80%)` is an error). "Usually" in a source therefore gives either a strength with no exceptions or exceptions with no strength.

### 13. `from` and readings on rules

A weighed goal takes no `from`, and a rule cannot belong to a reading. Both work for premises, and arguments that need them for rules are common in law.

### 14. Things without names

A rule nothing contradicts supports claims about things the file does not name. Once one named bird does not fly, "birds normally fly" is weighed for the named things only, and "some bird flies" loses its support. An unnamed thing a premise speaks of (`some x. bird x`) could be given a name for the purpose.

### 15. Preferences with reasons

`pref A over B` is bare. Real arguments argue about priority ("the later law wins"). Preferences that can be concluded from rules, and defeated, would cover this.

### 16. Argument schemes

Expert opinion, analogy, precedent and cause from correlation come with well-known critical questions. A library of schemes that expands to a `rule` and its `unl` lines would save the user from remembering them.

## Counterexamples and explanations

### 17. Larger and endless situations

The model search stops at three things of each type. Two common needs go past it: arguments that count to four, and premises true only in an endless situation ("everyone has a parent, no one is their own ancestor"), where Canon can only say `unknown`. For the first, a larger bound when there are few words. For the second, a check for the usual patterns (an order without an end) with a kernel proof over the numbers.

### 18. Say why, not only from what

`Follows from A and B` names the premises but not the steps. The proof is there; a short chain in English ("Ann is a citizen, so Ann votes") would show readers where they disagree. Likewise "because" between statements: Canon checks that B follows from A, not that A explains B, and the language has no way to mark the difference.

### 19. Repairs for numeric and duty claims

`--fix` finds missing premises for claims about properties but often reports "Nothing found" for numbers and chances, where the missing premise is usually one bound.

## Working with Canon

### 20. Shared vocabularies

No file can use another's words. A `use words.cn` line would let several arguments about one text, or several versions of one argument, share meanings.

### 21. Machine-readable output

There is no `--json`. Editors, and programs that write `.cn` files and act on the result, have to read English.

### 22. Errors with a place in the line

Errors give the line. The parser knows the position in the formula too; showing it under the source line, and going on to report several errors at once, would shorten the loop.

### 23. Comparing two versions

When an argument is revised, the question is what changed: which verdicts moved, and because of which line. `canon diff old.cn new.cn` could answer it from what `check` already computes.

### 24. Speed of weighed goals

A weighed goal calls the prover many times. With duties and numbers in one file, one goal can take several seconds. Trying cheap checks first (do the premises even mention the words of the claim?) and keeping proofs between goals would help most.
