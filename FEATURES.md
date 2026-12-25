# Features Canon could use

What stands between Canon and formalizing more real arguments, found by writing arguments from philosophy, law, science and everyday life as `.cn` files and noting where the language, the prover or the output got in the way. The behaviour described is what Canon does today. `canon docs limits` lists the limits from the user's side.

Two groups. **Ready to build** has features whose meaning is settled: what is left is syntax, a default or plain work, and each names the default to build unless someone objects. **Hold off** has features that could work in several quite different ways, where the choice changes what an argument means. Ready features run roughly from small to large; sizes are estimates. **(key)** marks the gaps that got in the way of real arguments most.

## Ready to build

### 1. Speed of weighed goals

A weighed goal calls the prover many times. Answers and number facts are remembered, but a file with three things, four rules, duties and ages still takes about ten seconds. Working out first which rules can matter for a claim at all would help most.

*Default:* same verdicts, fewer prover calls.

### 2. Endless situations

Some premises are true only in an endless situation ("everyone has a parent, no one is their own ancestor"), and there Canon can only say `unknown`: the model search looks at a few things. A check for the usual patterns (an order without an end) with a kernel proof over the numbers would settle most of them.

*Default:* only where the ordinary search finds nothing.

### 3. Counting up from 0

Statements about every number are proved from the numbers the argument speaks of. What needs a proof step by step from 0 ("every number is even or odd") stays `unknown`.

*Default:* try induction on a claim's outermost `every n : num.` when nothing else settles it.

### 4. Chances with unstated values

A product or ratio of chances needs all but one of its values stated, so Simpson's paradox cannot be posed in general form.

*Default:* the ordinary meaning. This needs reasoning beyond linear arithmetic, so expect some `unknown`.

## Hold off

### 5. Who says what **(key)**

Debates, court opinions and papers with replies have speakers. `obj` marks an objection, not whose it is. With a speaker on a line (`prem [Smith] Rule: ...`), Canon could check each side for consistency, find the premises both sides accept, and name the exact statement they disagree about.

*Open:* are speakers a kind of reading, separate argument files compared with each other, or attitudes ("Smith holds that")? Each gives different answers to what a speaker is committed to.

### 6. Belief, knowledge and other attitudes **(key)**

Canon cannot tell believing one truth from believing another, and arguments about knowledge, intention, testimony and trust need that. Canon already treats duties with situations (`ought_at`); a relation per person over the same situations would give `knows ann (...)` and `believes ann (...)` with the same machinery.

*Open:* which laws hold (is what is known true? does knowing imply knowing that one knows?), and do people believe everything that follows from their beliefs? Situations say yes to the last, which is wrong for real people.

### 7. Conditional and personal duties

- `ought (A given B)` is rejected: `given` goes only inside a chance. Writing `B => ought A` or `ought (B => A)` runs into the known puzzles (Chisholm's; `lint` detects the conflict but the language has no form that avoids it). A two-place duty would.
- A duty has no bearer: "Ann ought to see to it that Bo is paid" and "Bo ought to be paid" are the same formula.
- All duties are absolute. Weighing one against another needs `rule` and `pref`.

*Open:* the accounts of conditional duty disagree on the standard puzzles, and a duty's bearer can be a label or a claim about who brings something about.

### 8. Confidence in weighed goals

Confidences of premises are ignored once a goal weighs rules, and a rule cannot have one (`rule R (80%)` is an error). "Usually" in a source therefore gives either a strength with no exceptions or exceptions with no strength.

*Open:* strengths can multiply, take the weakest link, or act only as preferences, and each interacts differently with defeat.

### 9. Preferences with reasons

`pref A over B` is bare. Real arguments argue about priority ("the later law wins"). Preferences that can be concluded from rules, and defeated, would cover this.

*Open:* does a defeated preference drop out before arguments are compared, or is everything weighed together? The published systems differ.

### 10. Chances under quantifiers

No chances inside `every` or `some`, so "each patient has a 5% risk" must be stated per patient or for the group.

*Open:* a chance about each thing and a chance about a random one are different notions. Mixing them needs a choice of how the two relate.

### 11. Division, decimals and units

Numbers are whole, so "half the voters" or "2.5 metres" has to be rescaled by hand.

*Open:* replace whole numbers with fractions, or keep both kinds side by side? The first loses `x < y` meaning `x + 1 <= y`; the second needs rules for mixing.

### 12. Tense operators

"Was", "will" and "always has been" as operators, like `ought`, rather than an explicit type of times.

*Open:* whether the future is a single line or branches, and how tense combines with duties.

### 13. Say why, not only from what

`Follows from A and B` names the premises but not the steps. The proof is there; a short chain in English ("Ann is a citizen, so Ann votes") would show readers where they disagree.

*Open:* a proof can be told as a chain of steps, a tree, or only its key step, and a proof the machine finds is rarely the one a person would give.

### 14. "Because"

Canon checks that B follows from A, not that A explains B, and the language has no way to mark the difference.

*Open:* causes, grounds and reasons are three different relations, and each has rival accounts.
