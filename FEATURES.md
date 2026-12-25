# Features Canon could use

What stands between Canon and formalizing more real arguments, found by writing arguments from philosophy, law, science and everyday life as `.cn` files and noting where the language, the prover or the output got in the way. The behaviour described is what Canon does today. `canon docs limits` lists the limits from the user's side.

Two groups. **Ready to build** has features whose meaning is settled: what is left is syntax, a default or plain work, and each names the default to build unless someone objects. **Hold off** has features that could work in several quite different ways, where the choice changes what an argument means. Ready features run roughly from small to large; sizes are estimates, and nothing here has been prototyped. **(key)** marks the gaps that got in the way of real arguments most.

## Ready to build

### 1. Warn about words that take statements

`believes ann rain` works, but Canon identifies any two statements with the same truth value (`canon docs limits`, "Belief, knowledge ..."). `lint` could say so whenever a file declares such a word.

*Default:* warn once per word, in `lint`.

### 2. Distinct names in one line **(key)**

`ann` and `bo` may be the same person unless a premise denies it, and most authors mean two people. `distinct ann bo cy` would replace one `not (a = b)` per pair (ten for five names).

*Default:* exactly the pairwise `not (a = b)` premises, under one label.

### 3. Independent events

Independence has to be written as an equation. `independent a b` would expand to `chance (a and b) = chance (a) * chance (b)`.

*Default:* two events only; three or more stay equations until someone needs them.

### 4. Errors with a place in the line

Errors give the line. The parser knows the position in the formula too, and could show it under the source line.

*Default:* show the line with a mark under the position; still stop at the first error.

### 5. Counting: exactly, at least, at most **(key)**

"At most one person can win" and "exactly two witnesses" have no short form. `at least 2 x. p x` and `exactly 1 x. p x` can be definitions over `some` and `=`. ("Most" is different: it needs a finite count, or the existing `chance x. (...) > 50%`.)

*Default:* plain definitions over `some` and `=`, so different names still need `distinct` to count as different things.

### 6. Prefer counterexamples where different names are different things **(key)**

A counterexample may make Ann and Bo one person even when another keeps them apart. Canon could look for the second kind first, and say so when only a merged one exists.

*Default:* try for a counterexample that keeps the names apart; if only a merged one exists, show it and say so.

### 7. Narrower groups that follow from a premise

A group's rate gives way to a narrower group's only when the narrower condition contains the broader one (`smoker x and heavy x`). From `every x. heavy x => smoker x` Canon does not see it, and reports the two rates as contradicting each other.

*Default:* narrower means the premises prove that every member of one group is in the other.

### 8. Repairs for numeric claims

`--fix` finds missing premises for claims about properties but often reports "Nothing found" for numbers and chances, where the missing premise is usually one bound.

*Default:* propose the weakest single bound that makes the claim follow.

### 9. Machine-readable output

There is no `--json`. Editors, and programs that write `.cn` files and act on the result, have to read English.

*Default:* one object per goal with the verdict, premises used and counterexample; marked unstable while Canon is in early development.

### 10. `from` and readings on rules

A weighed goal takes no `from`, and a rule cannot belong to a reading. Both work for premises, and arguments that need them for rules are common in law.

*Default:* `from` limits everything the goal weighs, attackers included; a rule in a reading is visible only under that reading, as premises are.

### 11. Unstated premises **(key)**

Arguments leave premises out. `--fix` proposes some, but nothing in the file can say "the author does not state this, I supply it". A marker (`prem Bridge [assumed]: ...`, or a keyword of its own) would let `read` list supplied premises apart from the source's, and let each goal say which of its supports the author never stated.

*Default:* reporting only; verdicts do not change.

### 12. Lemmas: use a proved claim as a premise **(key)**

Real arguments go in steps. Canon proves each goal from the premises alone, and `from` accepts only premises:

```
clm L: tall ann or tall bo
clm M from L: tall bo or tall ann     -- error: no premise `L` before this line
```

A step form (`step L from A, B: ...`) would let the file show the argument's structure, let Canon say *which step* fails, and make long arguments faster to prove. A step that is not proved must not silently support later ones: its failure should carry over to their verdicts. The kernel already composes such proofs (`disch`, then modus ponens).

*Default:* a step is checked like `clm`. If it is not proved, goals that use it say so and are not reported as proved. Deduced steps only at first, not weighed ones.

### 13. Shared vocabularies

No file can use another's words. A `use words.cn` line would let several arguments about one text, or several versions of one argument, share meanings.

*Default:* words and definitions only, not premises; a name declared twice is an error.

### 14. Comparing two versions

When an argument is revised, the question is what changed: which verdicts moved, and because of which line. `canon diff old.cn new.cn` could answer it from what `check` already computes.

*Default:* match lines by label, and report the rest as added or removed.

### 15. Meanings that Canon cannot inflect

- Plurals: "The famine deaths does not cost ...". Canon cannot tell that a name is plural; a mark on the word would do.
- Past and compound verbs: only the first verb of a meaning is negated on the verb, and only in the present tense and with common auxiliaries. Everything else is "It is not the case that ...". An optional second form (`voter: votes | does not vote`) would settle every case.
- Tense, mood and stress of the source are lost; `read` cannot warn about it.

*Default:* an optional plural mark and an optional negated form on the word; without them, today's behaviour.

### 16. Subtraction

The error now shows how to rewrite `a - b = c`, but `a - b` itself is not accepted.

*Default:* allowed only where the premises give `b <= a`; an error otherwise, so numbers stay whole and nothing is silently cut off at 0.

### 17. Things without names

A rule nothing contradicts supports claims about things the file does not name. Once one named bird does not fly, "birds normally fly" is weighed for the named things only, and "some bird flies" loses its support. An unnamed thing a premise speaks of (`some x. bird x`) could be given a name for the purpose.

*Default:* one name for each `some` premise, shown as "something that is a bird".

### 18. Argument schemes

Expert opinion, analogy, precedent and cause from correlation come with well-known critical questions. A library of schemes that expands to a `rule` and its `unl` lines would save the user from remembering them.

*Default:* templates that expand to a `rule` and its `unl` lines, with a few standard ones built in and the same form open to users.

### 19. An ordered type of times

"Before", "after", "until" and "since" have to be spelled out with a type of times and an order relation. A built-in type with its laws would help causal and historical arguments.

*Default:* times in a line (of any two different times, one is earlier), with nothing assumed about a first, a last or gaps.

### 20. Speed of weighed goals

A weighed goal calls the prover many times. With duties and numbers in one file, one goal can take several seconds. Trying cheap checks first (do the premises even mention the words of the claim?) and keeping proofs between goals would help most.

*Default:* same verdicts, fewer prover calls.

### 21. Larger and endless situations

The model search stops at three things of each type. Two common needs go past it: arguments that count to four, and premises true only in an endless situation ("everyone has a parent, no one is their own ancestor"), where Canon can only say `unknown`. For the first, a larger bound when there are few words. For the second, a check for the usual patterns (an order without an end) with a kernel proof over the numbers.

*Default:* keep today's time budget; search further only when there are few words.

### 22. Quantifying over numbers

Quantifying over numbers is an error ("not supported yet"), so "every price above 10" cannot be stated.

*Default:* the ordinary meaning over whole numbers; `unknown` where the prover cannot settle it.

### 23. Whole-number reasoning

Whole-number reasoning is partial: from `2 * x = y`, Canon does not see that `y = 5` is impossible. Parity and divisibility need a real integer procedure (Omega or cutting planes) with kernel-checked steps.

*Default:* same verdicts, fewer `unknown`.

### 24. Chances with unstated values

A product or ratio of chances needs all but one of its values stated, so Simpson's paradox cannot be posed in general form.

*Default:* the ordinary meaning. This needs reasoning beyond linear arithmetic, so expect some `unknown`.

## Hold off

### 25. Who says what **(key)**

Debates, court opinions and papers with replies have speakers. `obj` marks an objection, not whose it is. With a speaker on a line (`prem [Smith] Rule: ...`), Canon could check each side for consistency, find the premises both sides accept, and name the exact statement they disagree about.

*Open:* are speakers a kind of reading, separate argument files compared with each other, or attitudes ("Smith holds that")? Each gives different answers to what a speaker is committed to.

### 26. Belief, knowledge and other attitudes **(key)**

Canon cannot tell believing one truth from believing another, and arguments about knowledge, intention, testimony and trust need that. Canon already treats duties with situations (`ought_at`); a relation per person over the same situations would give `knows ann (...)` and `believes ann (...)` with the same machinery.

*Open:* which laws hold (is what is known true? does knowing imply knowing that one knows?), and do people believe everything that follows from their beliefs? Situations say yes to the last, which is wrong for real people.

### 27. Conditional and personal duties

- `ought (A given B)` is rejected: `given` goes only inside a chance. Writing `B => ought A` or `ought (B => A)` runs into the known puzzles (Chisholm's; `lint` detects the conflict but the language has no form that avoids it). A two-place duty would.
- A duty has no bearer: "Ann ought to see to it that Bo is paid" and "Bo ought to be paid" are the same formula.
- All duties are absolute. Weighing one against another needs `rule` and `pref`.

*Open:* the accounts of conditional duty disagree on the standard puzzles, and a duty's bearer can be a label or a claim about who brings something about.

### 28. Confidence in weighed goals

Confidences of premises are ignored once a goal weighs rules, and a rule cannot have one (`rule R (80%)` is an error). "Usually" in a source therefore gives either a strength with no exceptions or exceptions with no strength.

*Open:* strengths can multiply, take the weakest link, or act only as preferences, and each interacts differently with defeat.

### 29. Preferences with reasons

`pref A over B` is bare. Real arguments argue about priority ("the later law wins"). Preferences that can be concluded from rules, and defeated, would cover this.

*Open:* does a defeated preference drop out before arguments are compared, or is everything weighed together? The published systems differ.

### 30. Chances under quantifiers

No chances inside `every` or `some`, so "each patient has a 5% risk" must be stated per patient or for the group.

*Open:* a chance about each thing and a chance about a random one are different notions. Mixing them needs a choice of how the two relate.

### 31. Division, decimals and units

Numbers are whole, so "half the voters" or "2.5 metres" has to be rescaled by hand.

*Open:* replace whole numbers with fractions, or keep both kinds side by side? The first loses `x < y` meaning `x + 1 <= y`; the second needs rules for mixing.

### 32. Tense operators

"Was", "will" and "always has been" as operators, like `ought`, rather than an explicit type of times.

*Open:* whether the future is a single line or branches, and how tense combines with duties.

### 33. Say why, not only from what

`Follows from A and B` names the premises but not the steps. The proof is there; a short chain in English ("Ann is a citizen, so Ann votes") would show readers where they disagree.

*Open:* a proof can be told as a chain of steps, a tree, or only its key step, and a proof the machine finds is rarely the one a person would give.

### 34. "Because"

Canon checks that B follows from A, not that A explains B, and the language has no way to mark the difference.

*Open:* causes, grounds and reasons are three different relations, and each has rival accounts.
