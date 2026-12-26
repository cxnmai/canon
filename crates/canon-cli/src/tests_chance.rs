//! Chances as numbers: what a conditional chance presupposes, sums, products
//! and comparisons of chances, exact percentages, and how many statements
//! chances may link.

use crate::check::{Flags, check};
use crate::load::load;

fn run(src: &str) -> String {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  check(&mut f, Flags::default(), &mut out).unwrap();
  out
}

/// Whether the row for claim `label` has verdict `verdict`.
fn says(out: &str, label: &str, verdict: &str) -> bool {
  out
    .lines()
    .filter_map(|l| l.strip_prefix(label))
    .any(|rest| rest.starts_with(' ') && rest.trim_start().starts_with(verdict))
}

fn load_error(src: &str) -> String {
  load(src).err().expect("the file is rejected")
}

#[test]
fn a_chance_of_something_that_is_not_a_statement_does_not_panic() {
  let out = run("num age: Dana's age\nprem P: chance (age = 3) = 50%\nclm C: chance (age = 3) <= 60%\nclm D: chance (age = 3) < 40%\n");
  assert!(says(&out, "C", "proved"), "{out}");
  assert!(says(&out, "D", "refuted"), "{out}");
}

#[test]
fn a_conditional_chance_says_its_condition_can_happen() {
  let out = run("a: A\nb: B\nprem P: chance (a given b) = 70%\nclm Less: chance (a given b) < 100%\nclm Possible: chance (b) > 0%\n");
  assert!(says(&out, "Less", "proved"), "{out}");
  assert!(says(&out, "Possible", "proved"), "{out}");
  assert!(out.contains("The chance that B is more than 0%."), "{out}");
  // Whether the comparison is `=`, `<=` or `<`, a claim about a condition that
  // cannot happen does not follow.
  let out = run(
    "a: a\nb: b\nprem P: chance (a given b) = 1%\nclm Eq: chance (a given b and not b) = 50%\nclm Le: chance (a given b and not b) <= 50%\nclm Lt: chance (a given b and not b) < 10%\nclm Same: chance (a given b) <= 1%\n",
  );
  for label in ["Eq", "Le", "Lt"] {
    assert!(says(&out, label, "refuted"), "{out}");
  }
  assert!(says(&out, "Same", "proved"), "{out}");
}

#[test]
fn a_chance_given_a_condition_nothing_makes_possible_has_a_countermodel_without_cases() {
  let out = run("a: a\nb: b\nclm C: chance (a given b) <= 50%\n");
  assert!(says(&out, "C", "does not follow"), "{out}");
}

#[test]
fn or_between_chance_comparisons_is_proved() {
  let out = run("a: a\nb: b\nclm T: chance (a and b) < chance (a) or chance (a and b) = chance (a)\n");
  assert!(says(&out, "T", "proved"), "{out}");
}

#[test]
fn chances_scale_by_known_numbers_and_compare_with_plain_numbers() {
  let out = run(
    "x: the ticket wins\nprem P: chance (x) * 3 = 1\nclm Third: chance (x) < 34%\nclm Not: chance (x) < 33%\nclm Big: chance (x) * 100 > 33\n\
     clm Big2: 33 < chance (x) * 100\nclm Ge: chance (x) * 3 >= 1\n",
  );
  for label in ["Third", "Big", "Big2", "Ge"] {
    assert!(says(&out, label, "proved"), "{out}");
  }
  assert!(says(&out, "Not", "refuted") || says(&out, "Not", "does not follow"), "{out}");
}

#[test]
fn one_in_73_million_and_percentages_with_many_decimals_are_exact() {
  let out = run(
    "x: both children die\nprem P: chance (x) * 73000000 = 1\nclm Tiny: chance (x) < 0.0000014%\nclm Not: chance (x) < 0.0000013%\n\
     clm Pct: chance (x) = 0.0000013698630136986301369863%\n",
  );
  assert!(says(&out, "Tiny", "proved"), "{out}");
  assert!(!says(&out, "Not", "proved"), "{out}");
  assert!(!says(&out, "Pct", "proved"), "{out}");
  let out = run("x: x\nprem P: chance (x) = 0.00001%\nclm C: chance (x) * 10000000 = 1\n");
  assert!(says(&out, "C", "proved"), "{out}");
}

#[test]
fn a_chance_times_a_payoff_uses_the_payoff_value() {
  let out = run(
    "num reward: the reward if God exists\nnum cost: the cost of believing\ngod: God exists\nprem Rew: reward = 1000000\nprem Cost: cost = 10\n\
     prem Ch: chance (god) = 1%\nclm Worth: cost < chance (god) * reward\nclm Not: chance (god) * reward < cost\n",
  );
  assert!(says(&out, "Worth", "proved"), "{out}");
  assert!(!says(&out, "Not", "proved"), "{out}");
}

#[test]
fn a_plain_number_that_cannot_be_a_chance_is_explained() {
  let e = load_error("a: a\nprem P: chance (a) < 50\n");
  assert!(e.contains("write 50% for a percentage"), "{e}");
}

#[test]
fn conditional_chances_compare_when_premises_fix_their_values() {
  let out = run(
    "man: the applicant is a man\nadm: the applicant is admitted\neasy: the applicant applied to the easy department\n\
     prem MenEasy: chance (adm given man and easy) = 62%\nprem MenHard: chance (adm given man and not easy) = 6%\n\
     prem WomenEasy: chance (adm given not man and easy) = 82%\nprem WomenHard: chance (adm given not man and not easy) = 7%\n\
     prem MenApply: chance (easy given man) = 90%\nprem WomenApply: chance (easy given not man) = 10%\n\
     clm Easy: chance (adm given man and easy) < chance (adm given not man and easy)\n\
     clm Hard: chance (adm given man and not easy) < chance (adm given not man and not easy)\n\
     clm Overall: chance (adm given not man) < chance (adm given man)\nclm Opposite: chance (adm given man) < chance (adm given not man)\n\
     clm Pooled: chance (adm given man) = 56.4%\n",
  );
  for label in ["Easy", "Hard", "Pooled"] {
    assert!(says(&out, label, "proved"), "{out}");
  }
  assert!(!says(&out, "Opposite", "proved"), "{out}");
}

#[test]
fn independence_is_exact_when_one_factor_is_fixed() {
  let out = run(
    "a: the first child dies\nb: the second child dies\nprem One: chance (a) * 8543 = 1\nprem Same: chance (b) = chance (a)\n\
     prem Indep: chance (a and b) = chance (a) * chance (b)\nclm Both: chance (a and b) * 72982849 = 1\nclm Low: chance (a and b) < 0.00002%\n\
     clm High: chance (a and b) > 0.00002%\n",
  );
  assert!(says(&out, "Both", "proved"), "{out}");
  assert!(says(&out, "Low", "proved"), "{out}");
  assert!(!says(&out, "High", "proved"), "{out}");
}

#[test]
fn a_product_of_chances_without_values_says_which_ones_it_needs() {
  let e = load_error("a: a\nb: b\nprem P: chance (a and b) = chance (a) * chance (b)\n");
  assert!(e.contains("premise states the value of all but one"), "{e}");
  assert!(e.contains("chance (a and b) or chance (a) or chance (b)"), "{e}");
  // One factor given: its value is used.
  let out = run(
    "a: a\nb: b\nprem V: chance (a) = 50%\nprem P: chance (a and b) = chance (a) * chance (b)\nclm C: chance (a and b) = chance (b) * 50%\n",
  );
  assert!(says(&out, "C", "proved"), "{out}");
}

#[test]
fn a_value_a_premise_does_not_give_is_not_assumed() {
  // `Pin` is a premise, but the claim holds only with it: dropping it must not prove the claim.
  let out = run(
    "a: a\nb: b\nprem Pin: chance (a) = 50%\nprem Prod: chance (a and b) = chance (a) * chance (b)\nclm C: chance (a and b) <= 50%\n\
     clm D: chance (a and b) < chance (b)\n",
  );
  assert!(says(&out, "C", "proved"), "{out}");
  assert!(!says(&out, "D", "proved"), "{out}");
}

#[test]
fn unrelated_statements_do_not_count_against_the_limit() {
  let mut src = String::new();
  for i in 0..14 {
    src += &format!("e{i}: event {i}\nprem P{i}: chance (e{i}) = 10%\n");
  }
  src += "clm C: chance (e0) < 20%\nclm D: chance (e13) > 5%\n";
  let out = run(&src);
  assert!(says(&out, "C", "proved") && says(&out, "D", "proved"), "{out}");
}

#[test]
fn too_many_linked_statements_are_refused_clearly() {
  let names: Vec<String> = (0..13).map(|i| format!("e{i}")).collect();
  let mut src: String = names.iter().map(|n| format!("{n}: {n}\n")).collect();
  src += &format!("prem P: chance ({}) = 1%\n", names.join(" and "));
  let e = load_error(&src);
  assert!(e.contains("link 13 different statements") && e.contains("at most 12"), "{e}");
  // Statements nothing tells apart count as one kind of case.
  let few: String = names[..12]
    .iter()
    .map(|n| format!("{n}: {n}\n"))
    .collect::<String>()
    + &format!("prem P: chance ({}) = 1%\nclm C: chance (e0 and e1) < 2%\n", names[..12].join(" and "));
  assert!(load(&few).is_ok());
  // But six statements each told apart from the others make 64 kinds.
  let six: Vec<String> = (0..6).map(|i| format!("chance (e{i})")).collect();
  let src: String = names[..6]
    .iter()
    .map(|n| format!("{n}: {n}\n"))
    .collect::<String>()
    + &format!("prem P: {} = 100%\n", six.join(" + "));
  let e = load_error(&src);
  assert!(e.contains("64 different kinds of case") && e.contains("at most 32"), "{e}");
}

#[test]
fn defined_words_are_unfolded_inside_chances() {
  let out = run(
    "a: a\nb: b\ndef c := a and b\nprem P: chance (c) = 20%\nprem Q: chance (a) = 30%\nclm T: chance (a and b) = 20%\nclm U: chance (c) <= chance (a)\n",
  );
  assert!(says(&out, "T", "proved") && says(&out, "U", "proved"), "{out}");
}

#[test]
fn an_unrelated_chance_premise_does_not_lose_a_proof() {
  let base = "s: s\nm: m\nf: f\nprem X: chance (s and m) = 0%\nprem Nat: chance (s) = 1%\nprem Mur: chance (m) = 0.5%\n";
  let claim = "clm Odds: chance (s given s or m) < 67%\n";
  for extra in ["", "prem Irrelevant: chance (f) = 50%\n"] {
    let out = run(&format!("{base}{extra}{claim}"));
    assert!(says(&out, "Odds", "proved"), "{out}");
  }
  let out = run(
    "a: a\nb: b\no: o\nprem Eq: chance (a) = chance (b)\nprem Ba: chance (o and a) = chance (not o and a)\nprem Bb: chance (o and b) = chance (not o and b)\n\
     prem Excl: chance (a and b) = 0%\nprem Extra: chance (a) = chance (not a and not b)\n\
     prem Blind: chance (o and not a and not b) = chance (not o and not a and not b)\nclm Join: chance (o and a) = chance (o and b)\n",
  );
  assert!(says(&out, "Join", "proved"), "{out}");
}

#[test]
fn exclusive_chances_add_up() {
  let out = run(
    "ga: God A exists\ngb: God B exists\ngc: God C exists\nprem A: chance (ga) = 20%\nprem B: chance (gb) = 20%\nprem Cc: chance (gc) = 20%\n\
     prem Excl: chance (ga and gb) = 0% and chance (ga and gc) = 0% and chance (gb and gc) = 0%\nclm Over: chance (ga or gb or gc) = 60%\n",
  );
  assert!(says(&out, "Over", "proved"), "{out}");
}

#[test]
fn many_departments_are_decided_quickly() {
  let out = run(
    "man: the applicant is a man\nadm: the applicant is admitted\nda: applied to department A\ndb: applied to department B\ndc: applied to department C\n\
     dd: applied to department D\nde: applied to department E\ndf: applied to department F\nprem P: chance (adm given man) = 44.5%\n\
     prem Q: chance (adm given man and da) = 62%\nprem R: chance (adm given man and db) = 63%\nprem S: chance (da or db or dc or dd or de or df) = 100%\n\
     clm X: chance (adm given man and dc) < 100%\n",
  );
  assert!(says(&out, "X", "does not follow"), "{out}");
}

#[test]
fn a_bound_attained_by_an_eight_cell_distribution() {
  // At least 25% fog without rain, but equality is possible.
  let out = run(
    "rain: rain\nsnow: snow\nfog: fog\nprem R: chance (rain) = 60%\nprem S: chance (snow) = 85%\nprem F: chance (fog) >= chance (snow)\nrfte Excess: chance (fog and not rain) > 25%\n",
  );
  assert!(says(&out, "Excess", "does not follow"), "{out}");
}
