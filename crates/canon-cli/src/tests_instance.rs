//! An exception that names a rule's variables (`unl Design: alive x`) defeats
//! only the instances it holds for.

use crate::check::{Flags, check};
use crate::lint;
use crate::load::load;
use crate::read;

fn run(src: &str, flags: Flags) -> String {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  check(&mut f, flags, &mut out).unwrap();
  out
}

fn verdict(out: &str, label: &str) -> String {
  out
    .lines()
    .find(|l| l.starts_with(&format!("{label} ")))
    .unwrap_or_else(|| panic!("no verdict for {label}: {out}"))
    .to_string()
}

const WORDS: &str = "'thing watch: Paley's watch\n'thing eye: the eye\n'thing -> bool made: has a maker\n\
  'thing -> bool designed: was designed\n'thing -> bool alive: grew by itself\nbool storm: there was a storm\n\
  prem Watch: made watch\nprem Eye: made eye\nrule Design: every x. made x => designed x\n";

#[test]
fn an_exception_with_the_rules_variable_defeats_only_its_own_instance() {
  let (watch, eye) = ("clm W: designed watch\n", "clm E: designed eye\n");
  let src = format!("{WORDS}unl Design: alive x\nprem Grew: alive eye\n{watch}{eye}");
  let out = run(&src, Flags::default());
  assert!(verdict(&out, "W").contains("accepted"), "{out}");
  assert!(verdict(&out, "E").contains("unsupported"), "{out}");
}

#[test]
fn an_exception_without_the_variable_still_defeats_every_instance() {
  let src = format!("{WORDS}unl Design: storm\nprem Storm: storm\nclm W: designed watch\nclm E: designed eye\n");
  let out = run(&src, Flags::default());
  assert!(verdict(&out, "W").contains("unsupported"), "{out}");
  assert!(verdict(&out, "E").contains("unsupported"), "{out}");
}

#[test]
fn an_instance_exception_nothing_settles_is_an_open_question_per_instance() {
  let src = format!("{WORDS}unl Design: alive x\nprem Grew: not alive watch\nclm W: designed watch\nclm E: designed eye\n");
  let out = run(&src, Flags::all());
  assert!(verdict(&out, "W").contains("accepted"), "{out}");
  assert!(verdict(&out, "E").contains("accepted"), "{out}");
  assert!(out.contains("Q1 (rule Design, for the eye): The eye grew by itself."), "{out}");
  assert!(out.contains("yes, it holds  ->  obj Q1: alive eye"), "{out}");
  assert!(
    !out.contains("(rule Design, for Paley's watch)"),
    "the watch's question is answered: {out}"
  );
  // Answering it as the suggestion says is accepted back by the checker.
  assert!(out.contains("The eye grew by itself. -> unsupported"), "{out}");
  let answered = format!("{WORDS}unl Design: alive x\nprem Grew: alive eye\nclm E: designed eye\n");
  assert!(verdict(&run(&answered, Flags::default()), "E").contains("unsupported"));
}

#[test]
fn the_reasons_name_the_instance_in_words() {
  let src = format!("{WORDS}unl Design: alive x\nprem Grew: alive eye\nqstn E: designed eye\n");
  let out = run(
    &src,
    Flags {
      proof: false,
      ..Flags::all()
    },
  );
  assert!(out.contains("the exception to Design, for the eye (The eye grew by itself)"), "{out}");
  assert!(!out.contains("Design#") && !out.contains("Design·"), "{out}");
}

#[test]
fn a_preference_over_a_rule_holds_for_each_of_its_instances() {
  let src = format!("{WORDS}obj Critic: not designed eye\npref Design over Critic\nunl Design: alive x\nclm E: designed eye\n");
  assert!(verdict(&run(&src, Flags::default()), "E").contains("accepted"));
  let without = format!("{WORDS}obj Critic: not designed eye\nunl Design: alive x\nclm E: designed eye\n");
  assert!(verdict(&run(&without, Flags::default()), "E").contains("undecided"));
}

#[test]
fn an_exception_may_name_several_variables_and_a_word_wins_over_a_variable() {
  let src = "'p ann: Ann\n'p bo: Bo\n'p -> 'p -> bool owes: owes money to\n'p -> 'p -> bool pays: pays back\n'p -> 'p -> bool forgave: forgave\n\
    prem A: owes ann bo\nprem B: owes bo ann\nrule Pay: every a. every b. owes a b => pays a b\nunl Pay: forgave b a\nprem F: forgave bo ann\n\
    clm AB: pays ann bo\nclm BA: pays bo ann\n";
  let out = run(src, Flags::default());
  assert!(verdict(&out, "AB").contains("unsupported"), "{out}");
  assert!(verdict(&out, "BA").contains("accepted"), "{out}");
}

#[test]
fn an_exception_may_name_only_some_of_the_variables() {
  let src = "'p ann: Ann\n'p bo: Bo\n'p -> 'p -> bool owes: owes money to\n'p -> 'p -> bool pays: pays back\n'p -> bool broke: is broke\n\
    prem A: owes ann bo\nprem B: owes bo ann\nrule Pay: every a. every b. owes a b => pays a b\nunl Pay: broke a\nprem F: broke ann\n\
    clm AB: pays ann bo\nclm BA: pays bo ann\n";
  let out = run(src, Flags::default());
  assert!(verdict(&out, "AB").contains("unsupported"), "{out}");
  assert!(verdict(&out, "BA").contains("accepted"), "{out}");
}

#[test]
fn a_name_the_rule_does_not_bind_is_an_error() {
  let err = load(&format!("{WORDS}unl Design: alive z\n"))
    .err()
    .expect("rejected");
  assert!(err.contains("`z`") && err.contains("`x`") && err.contains("Design"), "{err}");
  assert!(!err.contains("unknown name"), "{err}");
  let err = load("bool p: p\nbool q: q\nbool alive: alive\nrule R: p => q\nunl R: alive and x\n")
    .err()
    .expect("rejected");
  assert!(err.contains("`x`") && err.contains("binds no variables"), "{err}");
}

#[test]
fn the_exception_reads_back_and_lint_finds_one_that_cannot_apply() {
  let src = format!("{WORDS}unl Design: alive x\nclm W: designed watch\n");
  let mut out = String::new();
  read::read(&load(&src).unwrap(), crate::style::Style::PLAIN, &mut out);
  assert!(out.contains("unl Design") && out.contains("x grew by itself."), "{out}");
  let found = lint::lint(&mut load(&src).unwrap()).unwrap();
  assert!(!found.iter().any(|w| w.contains("unl")), "{found:?}");
  let silly = format!("{WORDS}unl Design: alive x and not alive x\nclm W: designed watch\n");
  let found = lint::lint(&mut load(&silly).unwrap()).unwrap();
  assert!(
    found
      .iter()
      .any(|w| w.contains("unl Design can never apply")),
    "{found:?}"
  );
  let nothing = "'thing -> bool made: has a maker\n'thing -> bool designed: was designed\n'thing -> bool alive: grew by itself\n\
    rule Design: every x. made x => designed x\nunl Design: alive x\n";
  let found = lint::lint(&mut load(nothing).unwrap()).unwrap();
  assert!(
    found
      .iter()
      .any(|w| w.contains("no word names a thing that `x` could stand for")),
    "{found:?}"
  );
}

#[test]
fn instances_work_in_a_file_with_duties() {
  let src = "'p ann: Ann\n'p bo: Bo\n'p -> bool promised: promised\n'p -> bool kept: keeps it\n'p -> bool ill: is ill\n\
    prem A: promised ann\nprem B: promised bo\nrule Keep: every x. promised x => ought kept x\nunl Keep: ill x\nprem I: ill ann\n\
    clm AnnDuty: ought kept ann\nclm BoDuty: ought kept bo\n";
  let out = run(src, Flags::default());
  assert!(verdict(&out, "AnnDuty").contains("unsupported"), "{out}");
  assert!(verdict(&out, "BoDuty").contains("accepted"), "{out}");
}

#[test]
fn instances_are_split_under_each_reading() {
  let src = format!(
    "{WORDS}unl Design: alive x\nprem Grew [Odd]: alive eye\nprem Grew [Plain]: not alive eye\nclm W: designed watch\nclm E: designed eye\n"
  );
  let out = run(&src, Flags::default());
  let rows: Vec<&str> = out
    .lines()
    .filter(|l| l.starts_with("E ") || l.starts_with("W "))
    .collect();
  assert!(
    rows
      .iter()
      .any(|l| l.starts_with("W ") && l.contains("accepted")),
    "{out}"
  );
  assert!(
    rows
      .iter()
      .any(|l| l.starts_with("E ") && l.contains("unsupported")),
    "{out}"
  );
  assert!(
    rows
      .iter()
      .any(|l| l.starts_with("E ") && l.contains("accepted")),
    "{out}"
  );
}

#[test]
fn an_inner_binder_is_independent_of_an_instance_with_the_same_name() {
  let src = "'person ann: Ann\n'person bo: Bo\n'person -> bool needy: needs help\n'person -> bool consent: consents\n\
    'person -> bool aid: receives aid\n'person -> bool exempt: is exempt\nprem A: needy ann and consent ann\nprem B: not consent bo\n\
    rule Help: every x. needy x and (every x. consent x) => aid x\nunl Help: exempt x\nqstn Aid: aid ann\n";
  let renamed = src.replace("every x. consent x", "every y. consent y");
  let out = run(src, Flags::default());
  assert!(verdict(&out, "Aid").contains("unsupported"), "{out}");
  assert_eq!(out, run(&renamed, Flags::default()));
}

fn check_error(src: &str) -> String {
  let mut f = load(src).unwrap();
  check(&mut f, Flags::default(), &mut String::new())
    .unwrap_err()
    .to_string()
}

#[test]
fn an_exception_needs_the_same_variable_type_under_each_reading() {
  let src = "'person ann: Ann\n'group -> bool society: is a society\n'person -> bool sick: is sick\nbenefit: assistance is possible\n\
    rule Grant [Direct]: every x. sick x => benefit\nrule Grant [Group]: every x. society x => benefit\nunl Grant: sick x\nqstn Can: benefit\n";
  for names in ["", "'group g: the club\n"] {
    let error = check_error(&format!("{names}{src}"));
    assert!(error.contains("same type in every reading"), "{error}");
  }
}

#[test]
fn explicit_exceptions_cannot_expand_without_bound() {
  let names: String = (0..11)
    .map(|i| format!("'thing t{i}: thing {i}\n"))
    .collect();
  let src = format!(
    "{names}'thing -> bool ready: is ready\nok: everything is fine\n\
    rule Team: every a. every b. every c. ready a and ready b and ready c => ok\n\
    unl Team: a = b or b = c\nqstn Test: ok\n"
  );
  let error = check_error(&src);
  assert!(error.contains("more than 1024 instances"), "{error}");
}

#[test]
fn an_experts_bias_only_defeats_the_reading_that_relies_on_that_expert() {
  let facts = "'person ann: Ann\n'person ben: Ben\n'person -> bool expert: is an expert\n'person -> bool biased: is biased\n\
    guilty: the defendant is guilty\ndef testimony := \\w : 'person. expert w => guilty\n\
    prem Qualified: expert ann and expert ben\nprem Stake: biased ann and not biased ben\n";
  let rules = "rule Witness [Ann]: testimony ann\nrule Witness [Ben]: testimony ben\n";
  let exception = "unl testimony: biased w\n";
  for body in [format!("{exception}{rules}"), format!("{rules}{exception}")] {
    let src = format!("{facts}{body}qstn Verdict: guilty\n");
    let out = run(&src, Flags::default());
    assert!(verdict(&out, "Verdict [Ann]").contains("unsupported"), "{out}");
    assert!(verdict(&out, "Verdict [Ben]").contains("accepted"), "{out}");
  }
}
