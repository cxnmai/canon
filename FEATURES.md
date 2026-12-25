# Features Canon could use

What stands between Canon and formalizing more real arguments, found by writing arguments from philosophy, law, science and everyday life as `.cn` files and noting where the language, the prover or the output got in the way. The behaviour described is what Canon does today. `canon docs limits` lists the limits from the user's side.

Easiest first: sorted by how many design decisions a feature needs, then by how much work it looks like. The sizes are estimates; nothing here has been prototyped. **(key)** marks the gaps that got in the way of real arguments most.

## Small, almost nothing to decide

The behaviour is clear and the code it touches is already there.

### 1. Warn about words that take statements

`believes ann rain` works, but Canon identifies any two statements with the same truth value (`canon docs limits`, "Belief, knowledge ..."). `lint` could say so whenever a file declares such a word.

*To decide:* nothing.

### 2. Distinct names in one line **(key)**

`ann` and `bo` may be the same person unless a premise denies it, and most authors mean two people. `distinct ann bo cy` would replace one `not (a = b)` per pair (ten for five names).

*To decide:* nothing beyond the keyword.

### 3. Independent events

Independence has to be written as an equation. `independent a b` would expand to `chance (a and b) = chance (a) * chance (b)`.

*To decide:* whether three or more events are independent in pairs or jointly.

### 4. Errors with a place in the line

Errors give the line. The parser knows the position in the formula too, and could show it under the source line.

*To decide:* nothing. Reporting several errors at once is a separate, larger step.

### 5. Counting: exactly, at least, at most **(key)**

"At most one person can win" and "exactly two witnesses" have no short form. `at least 2 x. p x` and `exactly 1 x. p x` can be definitions over `some` and `=`. ("Most" is different: it needs a finite count, or the existing `chance x. (...) > 50%`.)

*To decide:* the spelling.

## Few decisions, more work

What it should do is clear; getting there takes some engineering.

### 6. Prefer counterexamples where different names are different things **(key)**

A counterexample may make Ann and Bo one person even when another keeps them apart. Canon could look for the second kind first, and say so when only a merged one exists.

*To decide:* nothing.

### 7. Narrower groups that follow from a premise

A group's rate gives way to a narrower group's only when the narrower condition contains the broader one (`smoker x and heavy x`). From `every x. heavy x => smoker x` Canon does not see it, and reports the two rates as contradicting each other.

*To decide:* nothing.

### 8. Repairs for numeric claims

`--fix` finds missing premises for claims about properties but often reports "Nothing found" for numbers and chances, where the missing premise is usually one bound.

*To decide:* which bound to propose when several would do.

### 9. `from` and readings on rules

A weighed goal takes no `from`, and a rule cannot belong to a reading. Both work for premises, and arguments that need them for rules are common in law.

*To decide:* whether `from` also limits what may attack the claim.

### 10. Machine-readable output

There is no `--json`. Editors, and programs that write `.cn` files and act on the result, have to read English.

*To decide:* the format, and whether to promise it stays stable.

### 11. Speed of weighed goals

A weighed goal calls the prover many times. With duties and numbers in one file, one goal can take several seconds. Trying cheap checks first (do the premises even mention the words of the claim?) and keeping proofs between goals would help most.

*To decide:* nothing.

### 12. Whole-number reasoning

Whole-number reasoning is partial: from `2 * x = y`, Canon does not see that `y = 5` is impossible. Parity and divisibility need a real integer procedure (Omega or cutting planes) with kernel-checked steps.

*To decide:* nothing, but it is a large piece of work.

### 13. Larger and endless situations

The model search stops at three things of each type. Two common needs go past it: arguments that count to four, and premises true only in an endless situation ("everyone has a parent, no one is their own ancestor"), where Canon can only say `unknown`. For the first, a larger bound when there are few words. For the second, a check for the usual patterns (an order without an end) with a kernel proof over the numbers.

*To decide:* how long a search may take.

## Some design

The idea is settled, but the syntax or the meaning has a few real choices.

### 14. Lemmas: use a proved claim as a premise **(key)**

Real arguments go in steps. Canon proves each goal from the premises alone, and `from` accepts only premises:

```
clm L: tall ann or tall bo
clm M from L: tall bo or tall ann     -- error: no premise `L` before this line
```

A step form (`step L from A, B: ...`) would let the file show the argument's structure, let Canon say *which step* fails, and make long arguments faster to prove. A step that is not proved must not silently support later ones: its failure should carry over to their verdicts. The kernel already composes such proofs (`disch`, then modus ponens).

*To decide:* a new keyword or `clm` itself; what an unproved step does to later verdicts; whether weighed claims can be steps.

### 15. Unstated premises **(key)**

Arguments leave premises out. `--fix` proposes some, but nothing in the file can say "the author does not state this, I supply it". A marker (`prem Bridge [assumed]: ...`, or a keyword of its own) would let `read` list supplied premises apart from the source's, and let each goal say which of its supports the author never stated.

*To decide:* the marker, and whether it changes verdicts or only reports.

### 16. Meanings that Canon cannot inflect

- Plurals: "The famine deaths does not cost ...". Canon cannot tell that a name is plural; a mark on the word would do.
- Past and compound verbs: only the first verb of a meaning is negated on the verb, and only in the present tense and with common auxiliaries. Everything else is "It is not the case that ...". An optional second form (`voter: votes | does not vote`) would settle every case.
- Tense, mood and stress of the source are lost; `read` cannot warn about it.

*To decide:* how a word marks its plural and its negated form.

### 17. Subtraction, division, decimals, units

No subtraction, division, decimals or units. The error now shows how to rewrite `a - b = c`; `a - b` could be accepted wherever the premises give `b <= a`.

*To decide:* what `a - b` means when `b` is larger, and whether numbers stay whole.

### 18. Comparing two versions

When an argument is revised, the question is what changed: which verdicts moved, and because of which line. `canon diff old.cn new.cn` could answer it from what `check` already computes.

*To decide:* how lines are matched when labels change.

### 19. Shared vocabularies

No file can use another's words. A `use words.cn` line would let several arguments about one text, or several versions of one argument, share meanings.

*To decide:* paths, name clashes, and whether premises can be shared too.

### 20. Things without names

A rule nothing contradicts supports claims about things the file does not name. Once one named bird does not fly, "birds normally fly" is weighed for the named things only, and "some bird flies" loses its support. An unnamed thing a premise speaks of (`some x. bird x`) could be given a name for the purpose.

*To decide:* which unnamed things count, and what to call them in the output.

### 21. Say why, not only from what

`Follows from A and B` names the premises but not the steps. The proof is there; a short chain in English ("Ann is a citizen, so Ann votes") would show readers where they disagree.

*To decide:* how much of a proof to show, and in what order.

## Open design questions

These change what Canon's statements mean, so the semantics should be worked out first.

### 22. Who says what **(key)**

Debates, court opinions and papers with replies have speakers. `obj` marks an objection, not whose it is. With a speaker on a line (`prem [Smith] Rule: ...`), Canon could check each side for consistency, find the premises both sides accept, and name the exact statement they disagree about.

*To decide:* how speakers combine with readings and `obj`, and what counts as accepting a premise.

### 23. Belief, knowledge and other attitudes **(key)**

Canon cannot tell believing one truth from believing another, and arguments about knowledge, intention, testimony and trust need that. Canon already treats duties with situations (`ought_at`); a relation per person over the same situations would give `knows ann (...)` and `believes ann (...)` with the same machinery.

*To decide:* which laws hold (is what is known true? does knowing imply knowing that one knows?), and whether people believe everything that follows from their beliefs.

### 24. Conditional and personal duties

- `ought (A given B)` is rejected: `given` goes only inside a chance. Writing `B => ought A` or `ought (B => A)` runs into the known puzzles (Chisholm's; `lint` detects the conflict but the language has no form that avoids it). A two-place duty would.
- A duty has no bearer: "Ann ought to see to it that Bo is paid" and "Bo ought to be paid" are the same formula.
- All duties are absolute. Weighing one against another needs `rule` and `pref`.

*To decide:* which account of conditional duty to adopt; they disagree on the standard puzzles.

### 25. Confidence in weighed goals

Confidences of premises are ignored once a goal weighs rules, and a rule cannot have one (`rule R (80%)` is an error). "Usually" in a source therefore gives either a strength with no exceptions or exceptions with no strength.

*To decide:* how strengths combine with defeat; there is no agreed answer.

### 26. Preferences with reasons

`pref A over B` is bare. Real arguments argue about priority ("the later law wins"). Preferences that can be concluded from rules, and defeated, would cover this.

*To decide:* how a preference that is itself defeated affects the arguments it ordered.

### 27. Argument schemes

Expert opinion, analogy, precedent and cause from correlation come with well-known critical questions. A library of schemes that expands to a `rule` and its `unl` lines would save the user from remembering them.

*To decide:* which schemes, and whether users can define their own.

### 28. Chances under quantifiers, and unstated values

No chances inside `every` or `some`, so "each patient has a 5% risk" must be stated per patient or for the group.

A product or ratio of chances needs all but one of its values stated, so Simpson's paradox cannot be posed in general form.

*To decide:* what a chance about each thing means next to a chance about a random one. The second part needs reasoning beyond linear arithmetic.

### 29. Quantifying over numbers

Quantifying over numbers is an error ("not supported yet"), so "every price above 10" cannot be stated.

*To decide:* how much to allow, since the general case cannot be decided.

### 30. Time

"Was", "will", "until", "since" have to be spelled out with a type of times and an order relation. At least an ordered type (`before`, `after`) with its laws built in would help causal and historical arguments; tense operators over the same machinery as duties would be the next step.

*To decide:* an ordered type of times, or tense operators.

### 31. "Because"

Canon checks that B follows from A, not that A explains B, and the language has no way to mark the difference.

*To decide:* what an explanation is.
