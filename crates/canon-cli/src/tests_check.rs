//! `canon check` wording and suggestions: what each verdict says, what `--fix`
//! and `--questions` may suggest, and how counterexamples read.

use crate::check::{Flags, check};
use crate::lint;
use crate::load::load;

fn run(src: &str, flags: Flags) -> (bool, String) {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  let ok = check(&mut f, flags, &mut out).unwrap();
  (ok, out)
}

fn flags(why: bool, fix: bool, questions: bool) -> Flags {
  Flags {
    why,
    fix,
    questions,
    ..Flags::default()
  }
}

const CAMERAS: &str = "cameras: cameras were installed\nfell: crashes fell\ncut: the cameras cut crashes\n\
  regress: the fall is regression to the mean\nprem Cam: cameras\nprem Fell: fell\nprem Reg: regress\n\
  rule Works: cameras and fell => cut\nunl Works: regress\n";

#[test]
fn a_claim_nothing_supports_is_unsupported_not_rejected() {
  let (ok, out) = run(&format!("{CAMERAS}rfte Cut: cut\n"), flags(true, false, false));
  assert!(ok, "{out}");
  assert!(out.contains("Cut  unsupported"), "{out}");
  assert!(out.contains("its opposite is not accepted either"), "{out}");
}

#[test]
fn the_exception_is_named_in_words_not_by_its_internal_label() {
  let (_, out) = run(&format!("{CAMERAS}qstn Cut: cut\n"), flags(true, false, false));
  assert!(!out.contains("Works#1"), "{out}");
  assert!(out.contains("the exception to Works (The fall is regression to the mean)"), "{out}");
}

#[test]
fn plain_arithmetic_facts_decide_a_goal_in_a_file_with_rules() {
  let src = "p: p\nq: q\nnum x: x\nnum y: y\nprem Eq: x = y + 1\nrule R: p => q\nclm Diff: y < x\nrfte Same: x = y\nrfte Other: x = 7\n";
  let (ok, out) = run(src, flags(true, false, false));
  assert!(ok, "{out}");
  assert!(out.contains("Same   rejected"), "{out}");
  assert!(out.contains("its opposite is accepted, resting on Eq"), "{out}");
  assert!(out.contains("Other  unsupported"), "{out}");
  assert!(!out.contains("Not used: Eq"), "{out}");
}

#[test]
fn a_premise_outranks_an_objection_to_it() {
  let src = "a: a holds\nb: b holds\nprem A: a\nrule R: a => b\nobj O: not a\nclm B: b\nclm A2: a\n";
  let (ok, out) = run(src, Flags::default());
  assert!(ok, "{out}");
  assert!(out.contains("B   accepted") && out.contains("A2  accepted"), "{out}");
}

#[test]
fn an_objection_that_attacks_nothing_is_flagged() {
  let (_, out) = run("a: a holds\nobj O: a\nclm A: a\n", Flags::default());
  assert!(out.contains("A  accepted"), "{out}");
  assert!(out.contains("no premise or rule supports this"), "{out}");
}

#[test]
fn refuted_and_merely_not_following_read_differently() {
  let (ok, out) = run("a: a\nb: b\nprem P: a\nrfte Neg: not a\nrfte Other: b\n", Flags::default());
  assert!(ok, "{out}");
  assert!(out.contains("Neg    refuted"), "{out}");
  assert!(out.contains("Other  does not follow"), "{out}");
}

#[test]
fn contradictory_premises_do_not_make_a_verdict_read_as_an_endorsement() {
  let (_, out) = run("a: a\nprem P: a\nprem Q: not a\nclm A: a\n", Flags::default());
  assert!(out.contains("A  proved, but the premises contradict each other"), "{out}");
  assert!(!out.contains("sure"), "{out}");
}

const CHANCES: &str = "sick: the patient is sick\npos: the test is positive\nprem Base: chance (sick) = 1%\n\
  prem Hit: chance (pos given sick) = 99%\nprem False: chance (pos given not sick) = 5%\n";

#[test]
fn questions_never_name_words_canon_added_itself() {
  let (_, out) = run(&format!("{CHANCES}clm Low: chance (sick given pos) < 20%\n"), flags(false, false, true));
  assert!(!out.contains("cell·"), "{out}");
  let duty =
    "'p ann: Ann\n'p -> bool kind: is kind\nprem Rule: every x. kind x => ought kind x\nprem Fact: always (kind ann)\nclm C: ought (kind ann)\n";
  let (_, out) = run(duty, flags(false, false, true));
  assert!(!out.contains("`actual`") && !out.contains("`ideal`"), "{out}");
}

#[test]
fn the_built_in_premise_is_not_reported_as_unused() {
  let src = "a: a\nb: b\nprem P: a\nprem Q: ought a\nrule R: a => b\nclm B: b\n";
  let (_, out) = run(src, flags(true, false, false));
  assert!(!out.contains("Not used: D"), "{out}");
}

#[test]
fn suggested_preferences_can_be_pasted_back() {
  let src = "a: a\nb: b\nc: c\nprem P: a\nrule R1: a => b\nrule R2: a => not b\nqstn B: b\n";
  let (_, out) = run(src, flags(false, true, false));
  assert!(out.contains("pref R1 over R2"), "{out}");
  for line in out.lines().filter(|l| l.trim_start().starts_with("pref ")) {
    let pref = line.split("  ->").next().unwrap().trim();
    load(&format!("{src}{pref}\nqstn B2: b\n")).unwrap_or_else(|e| panic!("`{pref}` is rejected: {e}"));
  }
}

#[test]
fn no_preference_is_suggested_over_a_premise_or_an_applied_rate() {
  let (_, out) = run(&format!("{CAMERAS}qstn Cut: cut\n"), flags(false, true, false));
  assert!(!out.contains("pref Works over Reg"), "{out}");
  let rates = "'p bo: Bo\n'p -> bool votes: votes\n'p -> bool teacher: is a teacher\n'p -> bool lazy: is lazy\n\
    prem Most: chance x. (votes x given teacher x) = 80%\nprem Bo: teacher bo\nprem Lazy: lazy bo\nrule Idle: lazy bo => not votes bo\n\
    qstn V: votes bo\n";
  let (_, out) = run(rates, flags(false, true, false));
  assert!(!out.contains("Most:bo"), "{out}");
}

#[test]
fn suggested_labels_for_open_questions_do_not_clash_with_existing_ones() {
  let src = "'s ours: our school\n's -> bool tutored: runs the programme\n's -> bool works: benefits\nbool small: the trial was small\n\
    bool other: another cause\nprem T: tutored ours\nrule Works: every s : 's. tutored s => works s\nunl Works: small\nunl Works: other\n\
    prem A1: not other\nqstn C: works ours\n";
  let (_, out) = run(src, flags(false, false, true));
  assert!(out.contains("prem A2: not small"), "{out}");
  assert!(!out.contains("prem A1: not small"), "{out}");
}

#[test]
fn failed_duty_claims_get_missing_premises_like_plain_claims() {
  let src = "'event famine: the famine deaths\n'event -> bool bad: is bad\n'event -> bool costly: costs something comparable\n\
    'event -> bool prevented: is prevented\nprem A: bad famine\nprem P: every e. bad e and not costly e => ought prevented e\n\
    clm G: ought prevented famine\n";
  let (_, out) = run(src, flags(false, true, false));
  assert!(out.contains("It would follow with one more premise"), "{out}");
  assert!(out.contains("does not cost anything comparable"), "{out}");
}

#[test]
fn a_countermodel_says_when_two_names_are_the_same_thing() {
  let words = "'p you: you\n'p vio: the violinist\n'p -> bool dep: depends on the other\nprem A: dep you\n";
  // Shown only when no counterexample keeps the names apart.
  let (_, out) = run(&format!("{words}clm C: not dep vio\n"), flags(true, false, false));
  assert!(!out.contains("are the same"), "{out}");
  let (_, out) = run(&format!("{words}clm C: not (you = vio)\n"), flags(true, false, false));
  assert!(out.contains("are the same"), "{out}");
  assert!(
    out.contains("No counterexample was found in which different names are different things"),
    "{out}"
  );
}

#[test]
fn a_countermodel_gives_number_valued_functions_in_english() {
  let src = "'p ann: Ann\n'p cy: Cy\n'p -> num age: the age of the person\nprem A: age cy <= 20\nclm C: age cy = 18\n";
  let (_, out) = run(src, flags(true, false, false));
  assert!(!out.contains("--proof"), "{out}");
  assert!(out.contains("is 20") || out.contains("is 19") || out.contains("is 0"), "{out}");
}

#[test]
fn a_duty_countermodel_warns_that_duty_situations_may_differ_from_the_facts() {
  let src = "'p ann: Ann\n'p -> bool harms: is harmed\nprem Fact: not harms ann\nclm C: ought (not harms ann)\n";
  let (_, out) = run(src, flags(true, false, false));
  assert!(out.contains("write `always (...)`"), "{out}");
}

#[test]
fn lint_accepts_a_rule_used_backwards() {
  let used = "able: God is able to prevent evil\nevil: there is evil\nprem Evil: evil\nrule Both: able => not evil\nclm NotAble: not able\n";
  let (ok, out) = run(used, Flags::default());
  assert!(ok, "{out}");
  let found = lint::lint(&mut load(used).unwrap()).unwrap();
  assert!(!found.iter().any(|w| w.contains("can never apply")), "{found:?}");
  let dead = "able: a\nevil: b\nrule Both: able => evil\nqstn Q: evil\n";
  let found = lint::lint(&mut load(dead).unwrap()).unwrap();
  assert!(found.iter().any(|w| w.contains("can never apply")), "{found:?}");
}

fn json_check(src: &str, expected: u8) -> String {
  use crate::{Command, style::Style};
  let mut output = String::new();
  for flags in [Flags::default(), Flags::all()] {
    let plain = crate::run(Command::Check(flags), "case.cn", src, Style::PLAIN);
    assert_eq!(plain.code, expected, "{}", plain.stdout);
    let result = crate::run(Command::Check(Flags { json: true, ..flags }), "case.cn", src, Style::PLAIN);
    assert_eq!(result.code, expected, "{}", result.stdout);
    assert!(
      result
        .stdout
        .contains(&format!("\"ok\": {}", expected == 0))
    );
    if flags.proof {
      assert!(result.stdout.contains("\"report\":"));
    } else {
      output = result.stdout;
    }
  }
  output
}

#[test]
fn contradiction_fails_expectations_but_questions_remain_informational() {
  let premises = "p: rain\nprem Yes: p\nprem No: not p\n";
  for keyword in ["clm", "rfte", "qstn"] {
    let question = keyword == "qstn";
    let out = json_check(&format!("{premises}{keyword} C: p\n"), u8::from(!question));
    assert!(out.contains("\"verdict\": \"proved\""));
    assert!(out.contains("\"consistency\": \"inconsistent\""));
    assert!(out.contains(&format!("\"met\": {question}")));
  }
  let out = json_check(&format!("{premises}clm C from Yes: p\n"), 0);
  assert!(out.contains("\"consistency\": \"consistent\""));
}

#[test]
fn no_goals_checks_each_reading_without_inventing_a_claim() {
  let src = "p: rain\nprem A [Wet]: p\nprem A [Dry]: not p\nprem B: p\n";
  let out = json_check(src, 1);
  assert!(out.contains("\"goals\": []"));
  assert!(out.contains("\"premise_checks\": ["));
  assert!(out.contains("\"A[Wet]\", \"B\"], \"consistency\": \"consistent\""));
  assert!(out.contains("\"A[Dry]\", \"B\"], \"consistency\": \"inconsistent\""));
  let out = json_check("p: rain\nprem A: p\n", 0);
  assert!(out.contains("\"assignment\": [\"p := T\"]"));
}

#[test]
fn premise_checks_name_only_the_premises_the_file_states() {
  let duty = "'person dana: Dana\n'person -> bool pays: pays\nprem Go: ought pays dana\n";
  let chance = "p: rain\nprem Go: chance (p) = 60%\n";
  for src in [duty, chance] {
    let out = json_check(src, 0);
    assert!(out.contains("{\"premises\": [\"Go\"], \"consistency\": \"consistent\""), "{out}");
  }
}

#[test]
fn failing_to_find_a_model_does_not_disprove_a_deduction() {
  let src = "'person a: A\n'person b: B\n'person c: C\n'person d: D\nprem Apart: distinct a b c d\n";
  let only = json_check(src, 1);
  let goal = json_check(&format!("{src}clm Different: not (a = b)\n"), 0);
  for out in [only, goal] {
    assert!(out.contains("\"consistency\": \"unknown\""), "{out}");
    assert!(!out.contains("inconsistent"), "{out}");
  }
}

#[test]
fn fixed_equations_precede_sampling_in_any_order() {
  for total in [10, 100, (1u128 << 110) + 19] {
    let words = "num x: total\nnum y: loss\nnum z: rest\nnum w: original\n";
    let fixed = format!("prem Size: w = {total} and x = w\nprem Loss: y = 2\n");
    let sum = "prem Sum: z + y = x\n";
    for src in [format!("{words}{fixed}{sum}"), format!("{words}{sum}{fixed}")] {
      let out = json_check(&src, 0);
      assert!(out.contains("\"consistency\": \"consistent\""), "{out}");
      assert!(out.contains(&format!("z := {}", total - 2)), "{out}");
    }
  }
}
