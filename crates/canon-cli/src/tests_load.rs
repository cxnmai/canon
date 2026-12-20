//! Loading: group rates narrowed per goal, confidence, definitions, lint
//! findings about words and chances, byte order marks.

use crate::check::{Flags, check};
use crate::lint;
use crate::load::load;

fn run(src: &str) -> (bool, String) {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  let ok = check(&mut f, Flags::default(), &mut out).unwrap();
  (ok, out)
}

fn lint_of(src: &str) -> Vec<String> {
  lint::lint(&mut load(src).unwrap()).unwrap()
}

fn load_error(src: &str) -> String {
  load(src).err().expect("the file is rejected")
}

const GROUP: &str = "'person bo: Bo\n'person -> bool teacher: is a teacher\n'person -> bool retired: is retired\n'person -> bool votes: votes\n\
  prem Most: chance x. (votes x given teacher x) = 80%\n";

#[test]
fn a_narrower_rate_that_is_not_decisive_still_replaces_the_broader_one() {
  for narrow in ["= 50%", "<= 60%"] {
    let src = format!(
      "{GROUP}prem Half: chance x. (votes x given teacher x and retired x) {narrow}\nprem Bo: teacher bo and retired bo\nqstn V: votes bo\n"
    );
    let (_, out) = run(&src);
    assert!(out.contains("does not follow"), "{narrow}: {out}");
  }
}

#[test]
fn the_narrower_group_is_judged_from_lines_above_the_goal_only() {
  let src = format!(
    "{GROUP}prem Few: chance x. (votes x given teacher x and retired x) = 30%\nprem Bo: teacher bo\nclm V: votes bo\nprem Later: retired bo\n"
  );
  let (ok, out) = run(&src);
  assert!(ok, "{out}");
  assert!(out.contains("proved, at least 80% sure"), "{out}");
}

#[test]
fn the_narrower_group_is_judged_within_the_goals_reading() {
  let src = format!(
    "{GROUP}prem Few: chance x. (votes x given teacher x and retired x) = 30%\nprem Bo: teacher bo\n\
     prem Ret [Retired]: retired bo\nprem Ret [Active]: not retired bo\nqstn V: votes bo\n"
  );
  let (_, out) = run(&src);
  assert!(
    out
      .lines()
      .any(|l| l.contains("[Active]") && l.contains("proved, at least 80% sure")),
    "{out}"
  );
  assert!(
    out
      .lines()
      .any(|l| l.contains("[Retired]") && l.contains("refuted")),
    "{out}"
  );
}

#[test]
fn an_uncertain_membership_premise_still_sets_the_broader_rate_aside_and_lint_says_so() {
  let src = format!(
    "{GROUP}prem Few: chance x. (votes x given teacher x and retired x) = 30%\nprem Bo: teacher bo\nprem Ret (5%): retired bo\nqstn V: votes bo\n"
  );
  let (_, out) = run(&src);
  assert!(out.contains("refuted"), "{out}");
  let findings = lint_of(&src);
  assert!(
    findings
      .iter()
      .any(|w| w.contains("may be in the group of rate Few")),
    "{findings:?}"
  );
  assert!(!findings.iter().any(|w| w.contains("contradict")), "{findings:?}");
}

#[test]
fn rates_above_one_hundred_percent_are_a_load_error() {
  let e = load_error(
    "'person bo: Bo\n'person -> bool teacher: is a teacher\n'person -> bool votes: votes\nprem Most: chance x. (votes x given teacher x) = 150%\n",
  );
  assert!(e.contains("line 4") && e.contains("0% to 100%"), "{e}");
}

#[test]
fn a_dropped_premise_does_not_count_when_another_states_the_same() {
  let (ok, out) = run("rain: it rains\nwet: roads are wet\nprem Sure: rain\nprem Hunch (60%): rain\nprem Roads: rain => wet\nclm Wet: wet\n");
  assert!(ok, "{out}");
  assert!(!out.contains("sure"), "{out}");
}

#[test]
fn a_definition_may_mention_declared_words() {
  let src = "'thing a: a\n'thing -> bool real: is real\n'thing -> bool good: is good\n\
    def unreal := \\x : 'thing. not real x\ndef bad := \\x : 'thing. unreal x and not good x\n\
    prem Q: bad a\nclm C: not real a\nclm D: not good a\nrfte E: real a\n";
  let (ok, out) = run(src);
  assert!(ok, "{out}");
}

#[test]
fn a_definition_cannot_reuse_a_word_and_a_word_cannot_reuse_a_definition() {
  let e = load_error("cold: it is cold\ndef cold := T\n");
  assert!(e.contains("line 2") && e.contains("`cold` is already declared"), "{e}");
  let e = load_error("rain: rain\ndef wet := rain\nwet: wet\n");
  assert!(e.contains("line 3") && e.contains("`wet` is already declared"), "{e}");
}

#[test]
fn a_byte_order_mark_and_crlf_lines_load() {
  let (ok, out) = run("\u{feff}cold: it is cold\r\nprem P: cold\r\nclm C: cold\r\n");
  assert!(ok, "{out}");
}

#[test]
fn a_negated_chance_does_not_look_like_a_missing_not() {
  let findings = lint_of("sick: ill\nprem Healthy: chance (not sick) = 99%\n  \"Almost nobody is sick.\"\n");
  assert!(findings.iter().all(|w| !w.contains("`not`")), "{findings:?}");
}

#[test]
fn a_claim_about_a_named_thing_follows_a_rule_over_its_type() {
  let findings = lint_of("'person ann: Ann\n'person -> bool mortal: is mortal\nprem All: every x. mortal x\nclm M: mortal ann\n");
  assert!(findings.is_empty(), "{findings:?}");
}

#[test]
fn words_inside_chances_count_as_mentioned() {
  let findings = lint_of("sick: ill\nprem Rare: chance (sick) = 1%\nclm Healthy: not sick\n");
  assert!(
    findings
      .iter()
      .all(|w| !w.contains("nothing stated before it mentions")),
    "{findings:?}"
  );
}

#[test]
fn applied_rates_are_not_blamed_on_the_confidences() {
  let findings = lint_of(&format!(
    "{GROUP}'person -> bool young: is young\nprem Few: chance x. (votes x given young x) = 20%\nprem Bo: teacher bo and young bo\n"
  ));
  assert!(findings.iter().any(|w| w.contains("contradict")), "{findings:?}");
  assert!(
    findings
      .iter()
      .all(|w| !w.contains("confidences can't all hold")),
    "{findings:?}"
  );
}

#[test]
fn a_plain_premise_between_chance_words_is_about_the_case_only() {
  let findings = lint_of("ga: a\ngb: b\nprem Excl: not (ga and gb)\nprem A: chance (ga) = 60%\nprem B: chance (gb) = 60%\n");
  assert!(
    findings
      .iter()
      .any(|w| w.contains("prem Excl is about the actual case only") && w.contains("= 0%")),
    "{findings:?}"
  );
}

#[test]
fn rule_variables_print_as_the_rule_wrote_them() {
  let findings = lint_of(
    "'thing -> bool living: lives\n'thing -> bool designed: designed\nselection: selection works\nrule R: every x. living x and selection => not designed x\n",
  );
  let text = findings.join("\n");
  assert!(text.contains("never apply") && !text.contains('·'), "{text}");
}

#[test]
fn a_goal_cannot_share_a_label_with_another_line() {
  assert!(load_error("a: a\nprem A: a\nclm A: a\n").contains("line 3: `A` is already declared"));
  assert!(load_error("a: a\nclm A: a\nprem A: a\n").contains("line 3: premise `A` is already declared"));
  assert!(load_error("a: a\nclm A: a\nrule A: a => a\n").contains("line 3: `A` is already declared"));
  assert!(load_error("a: a\nclm A: a\nqstn A: a\n").contains("line 3: `A` is already declared"));
}
