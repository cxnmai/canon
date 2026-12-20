//! Duties, permissions and `always`: how they are proved, weighed and read back.

use crate::check::{Flags, check};
use crate::load::load;
use crate::{lint, read};

fn run(src: &str) -> (bool, String) {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  let ok = check(&mut f, Flags::default(), &mut out).unwrap();
  (ok, out)
}

fn read_of(src: &str) -> String {
  let mut out = String::new();
  read::read(&load(src).unwrap(), crate::style::Style::PLAIN, &mut out);
  out
}

fn verdict(out: &str, label: &str) -> String {
  out
    .lines()
    .find(|l| l.starts_with(&format!("{label} ")))
    .unwrap_or_else(|| panic!("no verdict for {label}: {out}"))
    .to_string()
}

#[test]
fn a_bound_variable_is_not_taken_for_a_word_it_is_named_like() {
  let (_, out) = run("rain: it rains\ndry: it is dry\nprem R: rain\nprem Duty: ought dry\nclm C: every rain. rain\n");
  assert!(verdict(&out, "C").contains("does not follow"), "{out}");
}

#[test]
fn a_negated_permission_is_a_duty_and_the_other_way_round() {
  let (ok, out) = run(
    "'person p: Pat\n'person -> bool lie: lies\nprem A: ought not lie p\nclm B: not (may lie p)\nclm C: ought (not lie p)\nclm D: not (ought lie p)\n",
  );
  assert!(ok, "{out}");
  assert!(verdict(&out, "B").contains("proved"), "{out}");
  let (ok, out) = run("give: I give\nprem Du: ought give\nclm A: not (may not give)\nclm B: not (may (not give))\n");
  assert!(ok, "{out}");
  assert!(read_of("give: I give\nprem Du: ought give\nclm A: not (may not give)\n").contains("It is required that I give."));
}

#[test]
fn a_permission_for_everything_gives_one_thing_and_clashes_with_a_duty() {
  let (ok, out) = run("'territory kansas: Kansas\n'territory -> bool u: is left alone\nprem Pop: every t. may u t\nclm Free: may u kansas\n");
  assert!(ok, "{out}");
  assert!(verdict(&out, "Free").contains("proved"), "{out}");
  let mut f =
    load("'territory kansas: Kansas\n'territory -> bool u: is left alone\nprem Pop: every t. may u t\nprem Dred: ought not u kansas\n").unwrap();
  let w = lint::lint(&mut f).unwrap();
  assert!(w.iter().any(|w| w.contains("Pop and Dred conflict")), "{w:?}");
}

#[test]
fn it_could_have_been_so_follows_from_an_equivalence() {
  let (ok, out) = run("p: p holds\nq: q holds\nprem A: always (p = q)\nprem B: not always (not q)\nclm C: not always (not p)\n");
  assert!(ok, "{out}");
  assert!(verdict(&out, "C").contains("proved"), "{out}");
  assert!(read_of("p: p holds\nclm C: not always (not p)\n").contains("Not in every situation"));
}

const CLASH: &str = "dep: the fetus depends on the mother\nabort: the mother aborts\nprem Dep: dep\n";

#[test]
fn a_permission_and_a_duty_against_it_are_weighed() {
  let src = |rules: &str, pref: &str| format!("{CLASH}{rules}{pref}clm May: may abort\nclm Forbidden: ought not abort\n");
  let rules = "rule Life: dep => ought not abort\nrule Body: dep => may abort\n";
  let (_, out) = run(&src(rules, "pref Life over Body\n"));
  assert!(verdict(&out, "May").contains("rejected"), "{out}");
  assert!(verdict(&out, "Forbidden").contains("accepted"), "{out}");
  let (_, out) = run(&src(rules, "pref Body over Life\n"));
  assert!(verdict(&out, "May").contains("accepted"), "{out}");
  assert!(verdict(&out, "Forbidden").contains("rejected"), "{out}");
  let (_, out) = run(&src(rules, ""));
  assert!(verdict(&out, "May").contains("undecided"), "{out}");
  assert!(verdict(&out, "Forbidden").contains("undecided"), "{out}");
  let rules = "rule Life: dep => ought abort\nrule Body: dep => may not abort\n";
  let (_, out) = run(&src(rules, "pref Life over Body\n"));
  assert!(verdict(&out, "Forbidden").contains("rejected"), "{out}");
}

#[test]
fn negated_duties_read_back_with_their_own_meaning() {
  let out =
    read_of("a: I lie\nprem A: ought not a\nprem B: may not a\nprem C: not (ought not a)\nprem E: not (may a)\nprem F: not (may not a)\n");
  let said = |label: &str| {
    out
      .lines()
      .find(|l| l.contains(&format!("prem {label} ")))
      .unwrap()
      .to_string()
  };
  assert!(said("A").ends_with("It is required that it is not the case that I lie."), "{out}");
  assert!(said("B").ends_with("It is not required that I lie."), "{out}");
  assert!(said("C").ends_with("It is permitted that I lie."), "{out}");
  assert!(said("E").ends_with("It is required that it is not the case that I lie."), "{out}");
  assert!(said("F").ends_with("It is required that I lie."), "{out}");
}

#[test]
fn verbs_agree_and_a_glossed_negation_stays_in_its_clause() {
  let out = read_of(
    "'person me: I\n'person p: Pat\n'person -> bool prevents: prevents\n'person -> bool lost: lost the case\n'person -> bool lies: lies\n\
     ok: what is good is good because God commands it\nprem A: not prevents me\nprem B: not lost p\nprem C: not lies p\nprem D: not ok\n",
  );
  assert!(out.contains("I do not prevent."), "{out}");
  assert!(out.contains("It is not the case that Pat lost the case."), "{out}");
  assert!(out.contains("Pat does not lie."), "{out}");
  assert!(
    out.contains("It is not the case that what is good is good because God commands it."),
    "{out}"
  );
}

#[test]
fn perfect_tenses_are_negated_on_has() {
  let out =
    read_of("'person d: Dana\n'person -> bool cr: has been credited\npaid: the invoice has been paid\nprem A: not cr d\nprem B: not paid\n");
  assert!(out.contains("Dana has not been credited."), "{out}");
  assert!(out.contains("The invoice has not been paid."), "{out}");
}

#[test]
fn chances_are_grouped_and_say_who_only_of_people() {
  let out = read_of(
    "rain: it rains\nwet: the street is wet\nprem A: chance (rain => wet) <= 50%\n'site s1: Site 1\n'site -> bool worst: was picked\n\
     'site -> bool fell: had fewer crashes\nprem Ctl: chance x. (fell x given worst x) = 80%\n",
  );
  assert!(
    out.contains("The chance that (if it rains, then the street is wet) is at most 50%."),
    "{out}"
  );
  assert!(out.contains("a site that was picked had fewer crashes"), "{out}");
}

#[test]
fn a_gloss_with_several_words_is_spaced_from_its_argument() {
  let out = read_of("'dept d: Department A\n'dept -> num admitted: the department\nprem N: admitted d = 5\n");
  assert!(out.contains("The department (Department A)"), "{out}");
}
