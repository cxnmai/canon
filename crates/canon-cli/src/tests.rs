use crate::check::{Flags, check};
use crate::load::load;
use crate::syntax::{Stmt, statements};
use crate::{lint, read};

/// `canon check` with `flags`: (every expectation held, output).
fn run(src: &str, flags: Flags) -> (bool, String) {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  let ok = check(&mut f, flags, &mut out).unwrap();
  (ok, out)
}

fn plain(src: &str) -> (bool, String) {
  run(src, Flags::default())
}

fn why() -> Flags {
  Flags {
    why: true,
    ..Flags::default()
  }
}

fn fix() -> Flags {
  Flags {
    fix: true,
    ..Flags::default()
  }
}

fn questions() -> Flags {
  Flags {
    questions: true,
    ..Flags::default()
  }
}

fn lint_of(src: &str) -> Vec<String> {
  lint::lint(&mut load(src).unwrap()).unwrap()
}

fn read_of(src: &str) -> String {
  let mut out = String::new();
  read::read(&load(src).unwrap(), crate::style::Style::PLAIN, &mut out);
  out
}

#[test]
fn statements_join_continuations_and_drop_comments() {
  let s = statements("-- c\n'p a\n'p b\nprem P: f a\n => g b -- tail\nclm C: g b\n").unwrap();
  assert_eq!(s.len(), 4);
  assert!(matches!(&s[2].1, Stmt::Premise { label, reading: None, confidence: None, body } if label == "P" && body == "f a => g b"));
  let r = statements("prem L [A]: x\nclm C [B] from L: y\n").unwrap();
  assert!(matches!(&r[0].1, Stmt::Premise { reading: Some(a), .. } if a == "A"));
  assert!(matches!(&r[1].1, Stmt::Goal { readings: b, from: Some(f), .. } if b == &["B"] && f == &["L"]));
  assert!(statements("prem L [two words]: x").is_err());
  let s = statements("clm C from A, B: x\nrfte D: y\ndef d := \\x : bool. x\n").unwrap();
  assert!(matches!(&s[0].1, Stmt::Goal { refute: false, label, from: Some(f), .. } if label == "C" && f == &["A", "B"]));
  assert!(matches!(
    &s[1].1,
    Stmt::Goal {
      refute: true,
      from: None,
      ..
    }
  ));
  assert!(matches!(&s[2].1, Stmt::Def(name, _) if name == "d"));
}

/// A word is `<type> name[: meaning]`; the meaning may contain colons.
#[test]
fn word_declarations() {
  let s = statements("'p -> bool citizen: is a citizen\n'p dana: Dana\n('p -> bool) -> bool q\nbool note: note: true\n").unwrap();
  assert!(matches!(&s[0].1, Stmt::Word { name, ty, gloss: Some(g) } if name == "citizen" && ty == "'p -> bool" && g == "is a citizen"));
  assert!(matches!(&s[1].1, Stmt::Word { name, ty, .. } if name == "dana" && ty == "'p"));
  assert!(matches!(&s[2].1, Stmt::Word { name, ty, gloss: None } if name == "q" && ty == "('p -> bool) -> bool"));
  assert!(matches!(&s[3].1, Stmt::Word { gloss: Some(g), .. } if g == "note: true"));
  for bad in ["'p -> bool: no name\n", "'p dana:\n", "bool two words: x\n"] {
    assert!(load(bad).is_err(), "{bad}");
  }
  // No type means a statement (`bool`); a word's name is lowercase.
  let s = statements("cold: it is cold today\nwet\n").unwrap();
  assert!(matches!(&s[0].1, Stmt::Word { name, ty, gloss: Some(g) }
        if name == "cold" && ty == "bool" && g == "it is cold today"));
  assert!(matches!(&s[1].1, Stmt::Word { name, ty, gloss: None } if name == "wet" && ty == "bool"));
  let (ok, out) = plain("cold: it is cold today\nprem C: cold\nclm Q: cold\n");
  assert!(ok, "{out}");
  // A forgotten keyword is an error, not a word: labels are capitalized.
  let err = statements("Rule: cold\n").unwrap_err();
  assert!(err.contains("unknown statement"), "{err}");
  let err = statements("prem rule: cold\n").unwrap_err();
  assert!(err.contains("starts with a capital letter"), "{err}");
  let err = load("'p a\n'p a\n").err().unwrap();
  assert!(err.contains("`a` is already declared"), "{err}");
  for op in ["and", "or", "not", "every", "some"] {
    let err = load(&format!("'p -> bool {op}: x\n")).err().unwrap();
    assert!(err.contains("is an operator word"), "{op}: {err}");
  }
  let err = load("'p -> boo a\n").err().unwrap();
  assert!(err.contains("line 1"), "{err}");
}

#[test]
fn bad_statements_are_errors_with_line_numbers() {
  assert!(statements("prem: x").unwrap_err().contains("line 1"));
  assert!(
    statements("frobnicate X: y")
      .unwrap_err()
      .contains("unknown statement")
  );
  assert!(
    statements("  dangling")
      .unwrap_err()
      .contains("continuation")
  );
}

const POW: &str = "'p -> bool detainee: is a detainee\n\
    'p -> bool lawful: is a lawful combatant\n'p -> bool pow: deserves POW status\n\
    'p dana: Dana\n";

/// `canon read` says every statement in English beside the source's own
/// words; a `--` inside quoted text is not a comment.
#[test]
fn read_shows_english_beside_the_source() {
  let src = format!(
    "{POW}prem NotLawful: every x : 'p. detainee x => not lawful x\n  \
           \"No detainee -- whatever the charge -- is a lawful combatant.\"\n\
         prem Dana: detainee dana\n\
         rfte NoPOW: not pow dana \"Dana is not owed POW status.\"\n"
  );
  let out = read_of(&src);
  assert!(
    out.contains(
      "line 5  prem NotLawful  No detainee is a lawful combatant.\n                        \
             source: \"No detainee -- whatever the charge -- is a lawful combatant.\"\n"
    ),
    "{out}"
  );
  assert!(out.contains("rfte NoPOW      Dana does not deserve POW status.\n"), "{out}");
  assert!(out.contains("source: \"Dana is not owed POW status.\""), "{out}");
  // The check reads its claim back in English too, and suggests in English.
  let (ok, out) = run(&src, fix());
  assert!(ok, "{out}");
  assert!(out.contains("NoPOW  does not follow  Dana does not deserve POW status."), "{out}");
  assert!(out.contains("Everything that deserves POW status is a lawful combatant."), "{out}");
}

const CITIZEN: &str = "'person dana: Dana\n\
    'person -> bool abode: has the right of abode\n\
    'person -> bool excluded: is excluded\n\
    'person -> bool record: has a serious criminal record\n\
    'person -> bool citizen: becomes a citizen\n\
    prem Rule: every p : 'person. abode p and not excluded p => citizen p\n\
    prem Exclusion: every p : 'person. record p => excluded p\n\
    prem Abode: abode dana\n\
    prem Clean: not record dana\n\
    qstn Citizen: citizen dana\n";

/// The plain check is one line; `--why` says the counterexample in English;
/// `--fix` names a reading beside the premise it amounts to, not twice.
#[test]
fn a_claim_that_does_not_follow() {
  let (_, out) = plain(CITIZEN);
  assert_eq!(out, "Citizen  does not follow  Dana becomes a citizen.\n");
  let (_, out) = run(CITIZEN, why());
  assert!(
    out.contains("Dana has the right of abode, is excluded, does not have a serious criminal record, and does not become a citizen."),
    "{out}"
  );
  let (_, out) = run(CITIZEN, fix());
  assert!(
    out.contains(
      "  + Every person that is excluded has a serious criminal record.   (the same as Exclusion read both ways (\"if and only if\"))"
    ),
    "{out}"
  );
  assert!(!out.contains("other way round"), "{out}");
  assert!(!out.contains("  ~ "), "{out}");
}

/// Without meanings, facts and suggestions are formulas.
#[test]
fn a_claim_that_does_not_follow_without_meanings() {
  let src = "bool a\nbool b\nbool c\nprem A: a\nprem B: b\nrfte C: c\n";
  let (ok, out) = run(src, Flags::all());
  assert!(ok, "{out}");
  assert!(out.contains("      not c\n"), "{out}");
  assert!(out.contains("It would follow with one more premise"), "{out}");
  assert!(out.contains("Kernel-certified countermodel"), "{out}");
}

/// A proof: what it rests on, what it does not use, and the audit behind it.
#[test]
fn a_claim_that_is_proved() {
  let src = "'p dana: Dana\n'p -> bool citizen: is a citizen\n'p -> bool voter: votes\n\
               cold: it is cold today\nprem Rule: every x : 'p. citizen x => voter x\n\
               prem Dana: citizen dana\nprem Weather: cold\nclm Votes: voter dana\n";
  let (ok, out) = run(src, why());
  assert!(ok, "{out}");
  assert!(out.contains("Follows from Rule and Dana.\n  Not used: Weather.\n"), "{out}");
  let (_, out) = run(
    src,
    Flags {
      proof: true,
      ..Flags::default()
    },
  );
  assert!(out.contains("Rests on: Rule, Dana."), "{out}");
  assert!(out.contains("Minimal: yes"), "{out}");
}

/// Contradictory premises void any verdict, so the check always says so;
/// lint reports them too.
#[test]
fn contradictory_premises_are_always_reported() {
  let src = "bool a\nbool b\nprem A: a\nprem NotA: not a\nclm B: b\n";
  let (ok, out) = plain(src);
  assert!(!ok, "{out}");
  assert!(out.contains("WARNING: premises A and NotA contradict each other"), "{out}");
  let found = lint_of(src);
  assert!(
    found
      .iter()
      .any(|w| w.contains("premises A and NotA contradict each other")),
    "{found:?}"
  );
}

/// An untagged goal is checked under every reading, one row each.
#[test]
fn verdicts_per_reading() {
  let src = "'person dana: Dana\n'person -> bool abode: has the right of abode\n\
               'person -> bool citizen: becomes a citizen\n\
               prem Rule [Strict]: every x : 'person. abode x => citizen x\n\
               prem Rule [Loose]: some x : 'person. abode x and citizen x\n\
               prem Abode: abode dana\nqstn Citizen: citizen dana\n";
  let (_, out) = plain(src);
  assert!(out.contains("Citizen [Strict]  proved"), "{out}");
  assert!(out.contains("Citizen [Loose]   does not follow"), "{out}");
  assert!(out.contains("Citizen: the verdict depends on how Rule is read."), "{out}");
}

const WORDS: &str = "'p -> bool bird\n'p -> bool flies\n'p -> bool penguin\n'p tweety\n\
    prem Bird: bird tweety\n";
const TWEETY: &str = "'p -> bool bird\n'p -> bool flies\n'p -> bool penguin\n'p tweety\n\
    prem Bird: bird tweety\nrule Birds: every x : 'p. bird x => flies x\n\
    unl Birds: penguin tweety\n";

/// A goal before any rule is deductive; after a rule it weighs rules and
/// exceptions: `clm` expects accepted, `rfte` rejected.
#[test]
fn goals_weigh_rules_declared_before_them() {
  let src = format!(
    "{WORDS}rfte Strictly: flies tweety\nrule Birds: every x : 'p. bird x => flies x\n\
         unl Birds: penguin tweety\nclm Flies: flies tweety\n"
  );
  let (ok, out) = plain(&src);
  assert!(ok, "{out}");
  assert!(out.contains("Strictly  does not follow"), "{out}");
  assert!(out.contains("Flies     accepted"), "{out}");
  let (ok, out) = plain(&format!("{TWEETY}prem Penguin: penguin tweety\nrfte Flies: flies tweety\n"));
  assert!(ok, "{out}");
  assert!(out.contains("Flies  unsupported"), "{out}");
  let (ok, out) = plain(&format!("{TWEETY}prem Penguin: penguin tweety\nclm Flies: flies tweety\n"));
  assert!(!ok, "{out}");
  assert!(out.contains("✗ expected accepted (clm)"), "{out}");
  let err = load(&format!("{TWEETY}clm F [A]: flies tweety\n"))
    .err()
    .unwrap();
  assert!(err.contains("no premise belongs to reading `A`"), "{err}");
}

/// An objection stating an exception defeats its rule; a premise
/// denying the objection, preferred over it, reinstates the rule.
#[test]
fn objections_raise_exceptions_and_replies_answer_them() {
  let base = "bool tested\nbool works\nbool approved\nprem Tested: tested\n\
        rule Approve: tested => approved\nunl Approve: not works\nobj Fake: not works\n";
  let (ok, out) = plain(&format!("{base}rfte A: approved\n"));
  assert!(ok, "{out}");
  let (ok, out) = plain(&format!("{base}prem Works: works\npref Works over Fake\nclm A: approved\n"));
  assert!(ok, "{out}");
  assert!(out.contains("accepted"), "{out}");
  let err = load("bool a\nobj O against R: a\n").err().unwrap();
  assert!(err.contains("a label is one word"), "{err}");
}

/// A premise outranks an objection denying it unless a preference says
/// otherwise; `--fix` finds the preference that turns the objection round.
#[test]
fn preferences_resolve_premise_objections() {
  let base = "bool p\nbool q\nprem P: p\nrule R: p => q\nobj O: not p\n";
  for (pref, status) in [("", "accepted"), ("pref P over O\n", "accepted"), ("pref O over P\n", "unsupported")] {
    let (ok, out) = plain(&format!("{base}{pref}qstn Q: q\n"));
    assert!(ok, "{out}");
    assert!(out.contains(&format!("Q  {status}  q")), "{pref:?}: {out}");
  }
  let (_, out) = run(&format!("{base}qstn Q: q\n"), fix());
  assert!(!out.contains("pref P over O"), "{out}");
  assert!(out.contains("pref O over P  -> unsupported"), "{out}");
  let err = load(&format!("{base}pref P over Nope\n")).err().unwrap();
  assert!(err.contains("`Nope`"), "{err}");
}

/// Each line of support is reported with what took it out, and each
/// objection with whether it alone decides the outcome (X17).
#[test]
fn lines_of_support_and_decisive_objections() {
  let base = "bool a\nbool b\nbool c\nbool x\nbool y\nprem A: a\nprem B: b\n\
        rule R1: a => c\nunl R1: x\nrule R2: b => c\nunl R2: y\n";
  let (ok, out) = run(&format!("{base}obj O1: x\nqstn C: c\n"), why());
  assert!(ok, "{out}");
  assert!(out.contains("C  accepted"), "{out}");
  assert!(out.contains("via R1: taken out by O1"), "{out}");
  assert!(out.contains("via R2: stands"), "{out}");
  assert!(out.contains("O1: not decisive (without it, still accepted)"), "{out}");
  let (ok, out) = run(&format!("{base}obj O1: x\nobj O2: y\nqstn C: c\n"), why());
  assert!(ok, "{out}");
  assert!(out.contains("C  unsupported"), "{out}");
  assert!(out.contains("O1: decisive (without it, accepted)"), "{out}");
}

const TUTOR: &str = "'school ours: our school\n\
    'school -> bool tutored: runs the tutoring programme\n\
    'school -> bool works: benefits from tutoring\n\
    bool small: the trial was too small to support the conclusion\n\
    prem T: tutored ours\n\
    rule Works: every s : 'school. tutored s => works s\n\
    unl Works: small\n";

/// The checklist of open questions, and pasting one of its answers: the
/// full loop a person goes through.
#[test]
fn questions_and_answers() {
  let goal = "qstn C: works ours\n";
  let (ok, out) = run(&format!("{TUTOR}{goal}"), questions());
  assert!(ok, "{out}");
  assert!(out.contains("The verdict (accepted) holds only while this question stays open"), "{out}");
  assert!(
    out.contains("[ ] Q1 (rule Works): The trial was too small to support the conclusion."),
    "{out}"
  );
  assert!(out.contains("obj Q1: small"), "{out}");
  assert!(out.contains("prem A1: not small"), "{out}");
  let (_, out) = run(&format!("{TUTOR}{goal}"), fix());
  assert!(
    out.contains("  The trial was too small to support the conclusion. -> unsupported"),
    "{out}"
  );
  let (ok, out) = run(&format!("{TUTOR}obj Q1: small\n{goal}"), why());
  assert!(ok, "{out}");
  assert!(out.contains("Unsupported: Q1 takes out every line of support"), "{out}");
  let (ok, out) = run(&format!("{TUTOR}prem A1: not small\n{goal}"), why());
  assert!(ok, "{out}");
  assert!(out.contains("Accepted: 1 line of support stands."), "{out}");
}

/// Open questions are listed for undecided arguments too, not only for
/// accepted ones; a contested question is not open.
#[test]
fn open_questions_of_undecided_arguments() {
  let src = format!(
    "{TUTOR}bool other: something else explains the result\nunl Works: other\n\
         obj O: small\nobj R: not small\nqstn C: works ours\n"
  );
  let (ok, out) = run(&src, questions());
  assert!(ok, "{out}");
  assert!(out.contains("The verdict (undecided) holds only while this question stays open"), "{out}");
  assert!(out.contains("Q1 (rule Works): Something else explains the result."), "{out}");
  assert!(!out.contains("too small"), "the contested question is not open: {out}");
}

/// X18 R20: a rule whose condition nothing states, claim words no premise
/// mentions, statements after the last goal, unused words: lint. Idle
/// premises: `--why`.
#[test]
fn translation_checks() {
  let src = "bool risk: smokers produce hormone X nine times as often\n\
               bool noncausal: smoke is not a cause of lung cancer\n\
               bool ratio: the ratio is at least nine\n\
               bool other: the moon is round\n\
               prem Risk: risk\n\
               prem Moon: other\n\
               rule Bound: risk and noncausal => ratio\n\
               qstn C: ratio\n";
  let found = lint_of(src).join("\n");
  assert!(found.contains("line 7: rule Bound can never apply"), "{found}");
  assert!(found.contains("  - Smoke is not a cause of lung cancer."), "{found}");
  assert!(!found.contains("Smokers produce"), "stated parts are not missing: {found}");
  let fixed = src.replace("prem Moon: other", "prem Moon: other\nprem N: noncausal");
  assert!(!lint_of(&fixed).join("\n").contains("can never apply"));
  let (_, out) = run(&fixed, why());
  assert!(out.contains("Not used: Moon."), "{out}");
  let src = "bool a: it rains\nbool b: the match is cancelled\nbool c\nprem A: a\nqstn Q: b\nprem Late: a\n";
  let found = lint_of(src).join("\n");
  assert!(
    found.contains("line 5: qstn Q mentions `b` (the match is cancelled), which nothing stated before it mentions"),
    "{found}"
  );
  assert!(found.contains("line 6: prem Late comes after every goal"), "{found}");
  assert!(found.contains("line 3: the word `c` is never used."), "{found}");
}

/// Walton 2000, p. 264: "Every good law should be obeyed; the law of
/// gravitation is a good law." The proof needs `law` to mean the same in
/// both premises; a word used in one statement only is not a pivot.
#[test]
fn same_meaning_pivots() {
  let src = "'a gravity\n'a -> bool law: is a law\n'a -> bool good\n\
               'a -> bool obeyed\n'a -> bool heavy\n\
               prem Every: every x : 'a. good x and law x => obeyed x\n\
               prem GoodLaw: good gravity and law gravity and heavy gravity\n\
               clm Obey: obeyed gravity\n";
  let (ok, out) = run(src, questions());
  assert!(ok, "{out}");
  assert!(
    out.contains("is there one sense of \"is a law\" (`law`) in which Every and GoodLaw are both true?"),
    "{out}"
  );
  assert!(out.contains("one sense of `obeyed` in which Every and the claim are both true?"), "{out}");
  assert!(!out.contains("`heavy`"), "{out}");
  let (_, out) = run(&src.replace("prem Every", "rule Every"), questions());
  assert!(
    out.contains("is there one sense of \"is a law\" (`law`) in which Every and GoodLaw are both true?"),
    "{out}"
  );
}

/// The Nixon diamond: two rules clash over stated facts. Premises outrank
/// rules by default, so a preference between the rules settles it; without
/// one, the report names what each side rests on and `--fix` finds both
/// settling preferences.
#[test]
fn rules_clashing_over_premises() {
  let src = "'p nixon\n'p -> bool quaker\n'p -> bool republican\n'p -> bool pacifist\n\
             prem Q: quaker nixon\nprem Rep: republican nixon\n\
             rule R1: every x. quaker x => pacifist x\n\
             rule R2: every x. republican x => not pacifist x\n\
             qstn NotPac: not pacifist nixon\n";
  let (_, out) = run(
    src,
    Flags {
      why: true,
      fix: true,
      ..Flags::default()
    },
  );
  assert!(out.contains("NotPac  undecided"), "{out}");
  assert!(!out.contains("contested by ."), "{out}");
  let suggested: Vec<&str> = out
    .lines()
    .filter(|l| l.trim_start().starts_with("pref "))
    .map(str::trim)
    .collect();
  assert!(
    suggested[0].starts_with("pref R2 over R1") && suggested[0].ends_with("-> accepted"),
    "{out}"
  );
  assert!(
    suggested[1].starts_with("pref R1 over R2") && suggested[1].ends_with("-> rejected"),
    "{out}"
  );
  let (_, out) = plain(&src.replace("qstn", "pref R2 over R1\nqstn"));
  assert!(out.contains("NotPac  accepted"), "{out}");
}

/// A bound variable's type may be left out when the formula fixes it; when
/// it does not, Canon asks for it instead of guessing. Errors read plainly.
#[test]
fn binder_types_are_inferred() {
  let words = "'person dana: Dana\n'person -> bool citizen: is a citizen\n'person -> bool voter: votes\n\
               'w -> bool now: is now\n'person -> 'w -> bool at: is at\n";
  let (ok, out) = plain(&format!(
    "{words}prem Rule: every p. citizen p => voter p\nprem Dana: citizen dana\nclm V: voter dana\n"
  ));
  assert!(ok, "{out}");
  // Two sorts in one formula, and the explicit form still works.
  let (ok, out) = plain(&format!(
    "{words}prem Two: every p. some w. at p w and now w\nprem Typed: every p : 'person. citizen p\nclm C: citizen dana\n"
  ));
  assert!(ok, "{out}");
  let err = load(&format!("{words}prem Same: every x. x = x\n"))
    .err()
    .unwrap();
  assert!(
    err.contains("line 6: the formula does not fix the type of `x`; write it: `x : ty.`"),
    "{err}"
  );
  let err = load(&format!("{words}prem Typo: every p. citizen p and citizn p\n"))
    .err()
    .unwrap();
  assert!(err.contains("line 6: unknown name citizn"), "{err}");
  assert!(!err.contains("ParseError"), "{err}");
}

/// A source quote the formula visibly does not match is a lint finding;
/// faithful translations, including ones that say the same thing with other
/// operators or through a definition, are not.
#[test]
fn quotes_that_the_formula_does_not_match() {
  let words = "'p dana: Dana\n'p -> bool citizen: is a citizen\n'p -> bool voter: votes\n\
               'p -> bool excluded: is excluded\nrain: it rains\nwet: the street is wet\n\
               def neither := \\a : bool. \\b : bool. not a and not b\n";
  let found = |body: &str| lint_of(&format!("{words}{body}")).join("\n");
  // Dropped negation, generality, condition; a hedge stated as a premise.
  let f = found("prem A: voter dana \"Dana does not vote.\"\n");
  assert!(f.contains("prem A: the source says \"not\", but the formula has no `not`"), "{f}");
  let f = found("prem B: citizen dana => voter dana \"Every citizen votes.\"\n");
  assert!(f.contains("the source says \"every\", but the formula has no `every`"), "{f}");
  let f = found("prem C: rain and wet \"If it rains, the street is wet.\"\n");
  assert!(f.contains("the source says \"if\", but the formula has no `=>`"), "{f}");
  let f = found("prem D: wet \"The street is probably wet.\"\n");
  assert!(
    f.contains("prem D: the source hedges (\"probably\"), but it is stated as a plain premise"),
    "{f}"
  );
  assert!(!found("rule D: rain => wet \"If it rains, the street is probably wet.\"\n").contains("hedges"));
  // Faithful: "no" as every … not, "unless" as or, "doesn't", a definition.
  for ok in [
    "prem E: every x. citizen x => not excluded x \"No citizen is excluded.\"\n",
    "prem F: rain or wet \"The street is wet unless it rains.\"\n",
    "prem G: not voter dana \"Dana doesn't vote.\"\n",
    "prem H: neither rain wet \"It neither rains nor is the street wet.\"\n",
    "prem I: not (some x. excluded x) \"Nobody is excluded, all are let in.\"\n",
  ] {
    let f = found(ok);
    assert!(!f.contains("the source"), "{ok}: {f}");
  }
}

#[test]
fn defeasible_statement_errors() {
  let err = load("bool a\nunl Missing: a\n").err().unwrap();
  assert!(err.contains("no rule `Missing`"), "{err}");
  for gone in ["background B: a\n", "assess A: a\n", "defend D: a\n", "var a : bool\n"] {
    let err = statements(gone).unwrap_err();
    assert!(err.contains("unknown statement"), "{gone}: {err}");
  }
}

/// Quoted text is the source's words after a formula, never a statement
/// by itself and never in the middle of one.
#[test]
fn quoted_text_is_only_a_trailing_source() {
  let err = load(&format!("{POW}prem P: \"No detainee is a lawful combatant.\"\n"))
    .err()
    .unwrap();
  assert!(err.contains("line 5: a statement is a formula"), "{err}");
  for bad in [
    "prem P: detainee \"a\" dana\n",
    "prem P: detainee dana \"a\" \"b\"\n",
    "prem P: detainee dana \"unclosed\n",
  ] {
    let err = load(&format!("{POW}{bad}")).err().unwrap();
    assert!(err.contains("goes once, at the end"), "{bad}: {err}");
  }
}

const PAYMENT: &str = "'thing p: the payment\n'thing -> bool credited: is credited\n'thing -> bool refunded: is refunded\n";

#[test]
fn duties_are_proved_and_broken_duties_are_not_contradictions() {
  let src = format!("{PAYMENT}prem Credit: ought credited p\nprem Broken: not credited p\nclm Duty: ought credited p\nrfte Done: credited p\n");
  assert!(!lint_of(&src).iter().any(|w| w.contains("conflict")), "{:?}", lint_of(&src));
  let (ok, out) = run(&src, why());
  assert!(ok, "{out}");
  assert!(out.contains("The payment ought to be credited."), "{out}");
  assert!(!out.contains("Not used: D"), "{out}");
}

#[test]
fn duties_that_cannot_all_be_met_conflict() {
  let src = format!(
    "{PAYMENT}prem Credit: ought credited p\nprem Refund: ought refunded p\nprem Excl: always (every x. refunded x => not credited x)\n"
  );
  let w = lint_of(&src);
  assert!(
    w.iter()
      .any(|w| w.starts_with("premises Credit, Refund and Excl conflict: no situation meets every duty")),
    "{w:?}"
  );
  // Without the statement that they exclude each other, they do not conflict.
  let src = format!("{PAYMENT}prem Credit: ought credited p\nprem Refund: ought refunded p\n");
  assert!(lint_of(&src).is_empty());
}

#[test]
fn a_permission_against_a_prohibition_conflicts() {
  let src = format!("{PAYMENT}prem Allow: may refunded p\nprem Ban: ought not refunded p\n");
  let w = lint_of(&src);
  assert!(
    w.iter()
      .any(|w| w.starts_with("premises Allow and Ban conflict")),
    "{w:?}"
  );
}

#[test]
fn a_conflict_that_depends_on_where_ought_applies() {
  let src = "'person j: Jones\n'person -> bool help: helps\n'person -> bool tell: tells them\nprem Help: ought help j\nprem IfHelp: ought (help j => tell j)\nprem IfNot: not help j => ought not tell j\nprem Stays: not help j\n";
  let w = lint_of(src);
  assert_eq!(w.len(), 1, "{w:?}");
  assert!(w[0].contains("conflict"), "{w:?}");
  assert!(w[0].contains("The conflict depends on how IfHelp is read"), "{w:?}");
}

#[test]
fn countermodels_show_the_situations_where_duties_are_met() {
  let src =
    format!("{PAYMENT}prem Credit: ought credited p\nprem Broken: not credited p\nrfte Done: credited p\nrfte Refund: ought refunded p\n");
  let (ok, out) = run(&src, why());
  assert!(ok, "{out}");
  assert!(out.contains("The payment is not credited"), "{out}");
  assert!(out.contains("where every duty is met:"), "{out}");
}

#[test]
fn deontic_words_are_reserved() {
  assert!(load("'thing ideal\nprem P: ought ideal = ideal\n").is_err());
  assert!(load("x: x\nprem Duties: ought x\n").is_err());
  assert!(load("def d := \\x : bool. ought x\n").is_err());
}

#[test]
fn quotes_that_state_duties() {
  let src =
    format!("{PAYMENT}prem A: credited p\n  \"The payment shall be credited.\"\nprem B: may refunded p\n  \"The payment may be refunded.\"\n");
  let w = lint_of(&src);
  assert!(
    w.iter()
      .any(|w| w.contains("prem A: the source says \"shall\"")),
    "{w:?}"
  );
  assert!(!w.iter().any(|w| w.contains("prem B")), "{w:?}");
}

#[test]
fn a_permission_under_a_condition_conflicts() {
  let src = "'trip t1\n'trip -> bool bird\n'trip -> bool access\n'trip -> bool boat\n'trip -> bool craft\nprem Vii: every t. bird t => may (access t and boat t)\nprem Forbid: ought not (access t1 and craft t1)\nprem BC: always (every t. boat t => craft t)\n  \"A boat is a watercraft.\"\nprem B: bird t1\n";
  let w = lint_of(src);
  assert!(
    w.iter()
      .any(|w| w.starts_with("premises Vii, Forbid, BC and B conflict")),
    "{w:?}"
  );
  assert!(
    w.iter()
      .any(|w| w.contains("Check BC: it says something holds in every situation (`always`), and the conflict rests on it.")),
    "{w:?}"
  );
}

#[test]
fn number_values_hold_in_every_situation_unless_a_duty_is_about_them() {
  let src = "num a\nnum w\nprem W: w = 5\nprem P: ought (a <= 2)\nprem Q: always (a = w)\n";
  let w = lint_of(src);
  assert!(
    w.iter()
      .any(|w| w.starts_with("premises W, P and Q conflict")),
    "{w:?}"
  );
  assert!(
    w.iter()
      .any(|w| w.contains("Check Q:") && w.contains("no source quote backs it")),
    "{w:?}"
  );
}

#[test]
fn a_permission_and_a_duty_under_one_condition() {
  let src = "'trip t1\n'trip -> bool bird\n'trip -> bool access\n'trip -> bool boat\n'trip -> bool craft\nprem Vii: every t. bird t => may (access t and boat t) and ought not (access t and not boat t)\nprem Forbid: every t. ought not (access t and craft t)\nprem BC: always (every t. boat t => craft t)\nprem B: bird t1\n";
  let w = lint_of(src);
  assert!(
    w.iter()
      .any(|w| w.starts_with("premises Vii, Forbid, BC and B conflict")),
    "{w:?}"
  );
}

#[test]
fn three_comparisons_under_a_duty_conflict() {
  let src = |bound: u32| {
    format!(
      "num w\nnum th\nnum a\nnum b\n'plate p\n'plate -> bool cut\nprem W: w = th\nprem Th: th = 5\nprem Cut: ought (cut p and a <= {bound} and b <= 2)\nprem Parts: always (cut p => a + b = w)\n"
    )
  };
  let w = lint_of(&src(2));
  assert!(
    w.iter()
      .any(|w| w.starts_with("premises W, Th, Cut and Parts conflict")),
    "{w:?}"
  );
  let w = lint_of(&src(3));
  assert!(!w.iter().any(|w| w.contains("conflict")), "{w:?}");
}

const SURE: &str =
  "rain: rain\nwet: wet\nlate: late\nsun: sun\nprem Rain (90%): rain\nprem Roads (90%): rain => wet\nprem Traffic: wet => late\n";

#[test]
fn a_proved_row_says_the_least_it_is_sure_of() {
  let (ok, out) = plain(&format!("{SURE}clm Late: late\n"));
  assert!(ok);
  assert!(out.starts_with("Late  proved, at least 80% sure  "), "{out}");
  let (_, out) = run(&format!("{SURE}clm Late: late\n"), why());
  assert!(
    out.contains("How sure: at least 80%; each premise's doubt counts against it: Rain 10%, Roads 10%."),
    "{out}"
  );
}

#[test]
fn a_premise_the_proof_does_not_need_does_not_lower_the_bound() {
  // Either route proves `wet`; the 50% premise is dropped, the 90% one kept.
  let src = "rain: rain\nwet: wet\nsun: sun\nprem Rain (90%): rain\nprem Sun (50%): sun\nprem A: rain => wet\nprem B: sun => wet\nclm Wet from Rain, Sun, A, B: wet\n";
  let (_, out) = plain(src);
  assert!(out.contains("proved, at least 90% sure"), "{out}");
  let (_, out) = run(src, why());
  assert!(out.contains("Rain 10%.") && !out.contains("Sun 50%"), "{out}");
  // An unused uncertain premise is not counted either.
  let (_, out) = plain(&format!("{SURE}prem Sun (10%): sun\nclm Late: late\n"));
  assert!(out.contains("at least 80% sure"), "{out}");
}

#[test]
fn doubts_of_a_hundred_percent_or_more_give_no_bound() {
  let src = "rain: rain\nwet: wet\nprem Rain (60%): rain\nprem Roads (40%): rain => wet\nclm Wet: wet\n";
  let (ok, out) = plain(src);
  assert!(ok);
  assert!(out.contains("proved, but the confidences give no lower bound"), "{out}");
  let (_, out) = run(src, why());
  assert!(
    out.contains("How sure: no lower bound; the doubts of the premises it needs add to 100%"),
    "{out}"
  );
}

#[test]
fn certain_premises_leave_rows_unchanged() {
  let (_, out) = plain("rain: rain\nprem Rain (100%): rain\nclm R: rain\n");
  assert!(out.starts_with("R  proved  "), "{out}");
}

#[test]
fn only_premises_take_a_confidence() {
  for line in [
    "clm A (90%): rain",
    "rfte A (90%): rain",
    "qstn A (90%): rain",
    "rule A (90%): rain",
    "obj A (90%): rain",
    "unl A (90%): rain",
  ] {
    let err = load(&format!("rain: rain\n{line}\n")).err().unwrap();
    assert!(err.contains("line 2") && err.contains("only premises take a confidence"), "{line}: {err}");
  }
}

#[test]
fn confidences_are_percentages() {
  let (_, out) = plain("rain: rain\nprem Rain (99.5%): rain\nclm R: rain\n");
  assert!(out.contains("at least 99.5% sure"), "{out}");
  let (_, out) = plain("rain: rain\nprem Rain (99.9%): rain\nclm R: rain\n");
  assert!(out.contains("at least 99.9% sure"), "{out}");
  let r = read_of("rain: rain\nprem Rain (0.1%): rain\n");
  assert!(r.contains("prem Rain (0.1% sure)"), "{r}");
  for bad in ["0%", "100.1%", "90", "9.%", ".5%", "0.0%", "100.000001%", "x%", "-5%", ""] {
    let err = load(&format!("rain: rain\nprem Rain ({bad}): rain\n"))
      .err()
      .unwrap();
    assert!(err.contains("line 2") && err.contains("a confidence is a percentage"), "{bad}: {err}");
  }
  assert!(load("rain: rain\nprem Rain (100%): rain\n").is_ok());
}

#[test]
fn confidences_work_per_reading() {
  let src =
    "rain: rain\nwet: wet\nprem Rain (90%): rain\nprem Rule [Strict] (95%): rain => wet\nprem Rule [Loose] (70%): rain => wet\nclm Wet: wet\n";
  let (ok, out) = plain(src);
  assert!(ok);
  assert!(out.contains("Wet [Strict]  proved, at least 85% sure"), "{out}");
  assert!(out.contains("Wet [Loose]   proved, at least 60% sure"), "{out}");
  let r = read_of(src);
  assert!(r.contains("prem Rule [Loose] (70% sure)"), "{r}");
}

#[test]
fn lint_says_whether_the_confidences_can_all_hold() {
  let w = lint_of("rain: rain\nprem A (90%): rain\nprem B (90%): not rain\n");
  assert!(
    w.iter().any(|w| w.contains(
      "  The confidences can't all hold: premises that conflict need doubts adding to at least 100%, and these add to 20% (A 10%, B 10%)."
    )),
    "{w:?}"
  );
  let w = lint_of("rain: rain\nprem A (50%): rain\nprem B (40%): not rain\n");
  assert!(
    w.iter()
      .any(|w| w.contains("  The confidences allow this: their doubts add to 110%, so at least one of these premises is false.")),
    "{w:?}"
  );
  let w = lint_of("rain: rain\nprem A: rain\nprem B: not rain\n");
  assert!(!w.iter().any(|w| w.contains("confidences")), "{w:?}");
}

const TEST: &str = "sick: the patient is sick\npos: the test is positive\nprem Base: chance (sick) = 1%\nprem Hit: chance (pos given sick) = 99%\nprem False: chance (pos given not sick) = 5%\n";

#[test]
fn chances_are_proved_and_refuted_with_the_true_value() {
  let src = format!(
    "{TEST}clm Low: chance (sick given pos) < 20%\nrfte Doom: 50% < chance (sick given pos)\nclm Sum: chance (sick) + chance (not sick) = 100%\nclm Part: chance (sick and pos) <= chance (sick)\n"
  );
  let (ok, out) = run(&src, why());
  assert!(ok, "{out}");
  assert!(out.contains("Low   proved"), "{out}");
  assert!(out.contains("Follows from Base and False."), "{out}");
  assert!(
    out.contains("In 0.99% of cases, both the patient is sick and the test is positive."),
    "{out}"
  );
  assert!(
    out.contains("Here the chance that the patient is sick given that the test is positive is about 16.7%."),
    "{out}"
  );
  assert!(out.contains("This looks like base-rate neglect"), "{out}");
  assert!(lint_of(&src).is_empty(), "{:?}", lint_of(&src));
}

#[test]
fn a_counterexample_needs_a_strictly_positive_case() {
  // Without the base rate the claim fails; the solver must not return all zeros.
  let src = "sick: the patient is sick\npos: the test is positive\nprem Hit: chance (pos given sick) = 99%\nprem False: chance (pos given not sick) = 5%\nrfte Low: chance (sick given pos) < 20%\n";
  let (ok, out) = run(src, why());
  assert!(ok, "{out}");
  assert!(
    out.contains("Here the chance that the patient is sick given that the test is positive is"),
    "{out}"
  );
}

#[test]
fn swapped_conditionals_and_conjunctions_are_named() {
  let src = "wet: the street is wet\nrain: it rained\nprem Rule: chance (wet given rain) = 95%\nqstn Back: 90% < chance (rain given wet)\nqstn Both: chance (rain) < chance (rain and wet)\n";
  let (_, out) = run(src, Flags::default());
  assert!(out.contains("This looks like swapping a conditional"), "{out}");
  assert!(out.contains("This looks like the conjunction fallacy"), "{out}");
  let lint = lint_of("t: Linda is a teller\nf: Linda is a feminist\nprem T: chance (t) = 5%\nprem TF: chance (t and f) = 10%\n");
  assert!(
    lint
      .iter()
      .any(|w| w.starts_with("premises T and TF contradict each other") && w.contains("conjunction fallacy")),
    "{lint:?}"
  );
}

#[test]
fn chance_syntax_errors() {
  let bad = |body: &str| {
    load(&format!("a: a\nb: b\n{body}\n"))
      .err()
      .unwrap_or_default()
  };
  assert!(bad("prem P: chance a = 5%").contains("write chance with parentheses"));
  assert!(bad("prem P: a given b").contains("`given` only goes inside a chance"));
  assert!(bad("prem P: chance (a) = 5").contains("write 50% for a percentage"));
  assert!(bad("prem Chances: chance (a) = 5%").contains("built-in premise"));
  assert!(bad("prem P: chance (ought a) = 5%").contains("puts ought, may or always inside a chance"));
  let many: Vec<String> = (0..13).map(|i| format!("e{i}")).collect();
  let thirteen: String = many
    .iter()
    .map(|n| format!("{n}: {n}\n"))
    .collect::<String>()
    + &format!("prem P: chance ({}) = 1%\n", many.join(" and "));
  assert!(
    load(&thirteen)
      .err()
      .unwrap_or_default()
      .contains("at most 12")
  );
  assert!(load("a: a\nprem P: chance (a) = 0.1%\n").is_ok());
}

const GROUP: &str = "'person ann: Ann\n'person bo: Bo\n'person -> bool teacher: is a teacher\n'person -> bool old: is old\n'person -> bool young: is young\n'person -> bool votes: votes\n";

#[test]
fn group_rates_apply_to_members() {
  let src = format!(
    "{GROUP}prem Most (90%): chance x. (votes x given teacher x) = 80%\nprem Rare: chance x. (votes x given young x) < 20%\nprem Ann: teacher ann\nprem Bo: young bo\nclm A: votes ann\nclm B: not votes bo\n"
  );
  let (ok, out) = run(&src, why());
  assert!(ok, "{out}");
  assert!(out.contains("proved, at least 70% sure  Ann votes."), "{out}");
  assert!(out.contains("Follows from Most:ann and Ann."), "{out}");
  assert!(out.contains("proved, at least 80% sure  Bo does not vote."), "{out}");
  let mut r = String::new();
  read::read(&load(&src).unwrap(), crate::style::Style::PLAIN, &mut r);
  assert!(r.contains("prem Most:ann (70% sure)  If Ann is a teacher, then Ann votes."), "{r}");
  let w = lint_of(&src);
  assert!(!w.iter().any(|w| w.contains("can never apply")), "{w:?}");
}

#[test]
fn the_narrower_group_decides_and_unrelated_groups_clash() {
  let narrower = format!(
    "{GROUP}prem Most: chance x. (votes x given teacher x) = 80%\nprem Few: chance x. (votes x given teacher x and old x) = 30%\nprem Ann: teacher ann and old ann\nclm No: not votes ann\nrfte Yes: votes ann\n"
  );
  let (ok, out) = run(&narrower, why());
  assert!(ok, "{out}");
  assert!(out.contains("proved, at least 70% sure"), "{out}");
  assert!(lint_of(&narrower).iter().all(|w| !w.contains("contradict")), "{:?}", lint_of(&narrower));
  let clash = format!(
    "{GROUP}prem Most: chance x. (votes x given teacher x) = 80%\nprem Kids: chance x. (votes x given young x) = 30%\nprem Ann: teacher ann and young ann\n"
  );
  let w = lint_of(&clash);
  assert!(
    w.iter()
      .any(|w| w.contains("Ann is in groups whose rates point different ways (Most and Kids)")),
    "{w:?}"
  );
}

#[test]
fn swapping_a_group_conditional_is_named() {
  let src = format!("{GROUP}prem Most: chance x. (votes x given teacher x) = 80%\nrfte Back: 50% < chance x. (teacher x given votes x)\n");
  let (ok, out) = run(&src, why());
  assert!(ok, "{out}");
  assert!(out.contains("This looks like swapping a conditional"), "{out}");
  assert!(out.contains("the chance that a person who votes is a teacher"), "{out}");
  assert!(
    load(&format!("{GROUP}prem P: chance x. votes x = 5%\n"))
      .err()
      .unwrap_or_default()
      .contains("parentheses")
  );
}
