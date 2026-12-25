//! The model search: sorts are sized independently, numbers are tried where
//! the premises' equations put them, and what cannot be searched says so.

use canon_audit::{Necessity, Outcome, Premise, Role, Searched, countermodel, necessity, report};
use canon_logic::Logic;

fn numbers() -> Logic {
  let mut l = Logic::new_classical().unwrap();
  l.add_numbers().unwrap();
  l
}

fn parse(l: &Logic, s: &str) -> canon_kernel::Term {
  l.parse(s).unwrap()
}

#[test]
fn each_sort_gets_its_own_size() {
  let mut l = Logic::new_classical().unwrap();
  // Exactly one person but three different cities: no single size fits both.
  let p = [
    parse(&l, "every x : 'person. every y : 'person. x = y"),
    parse(
      &l,
      "not ((c1 : 'city) = (c2 : 'city)) and not ((c1 : 'city) = (c3 : 'city)) and not ((c2 : 'city) = (c3 : 'city))",
    ),
  ];
  let claim = parse(&l, "(happy : 'person -> bool) (ann : 'person)");
  let Outcome::Model(c) = countermodel(&mut l, &p, &claim, 3).unwrap() else {
    panic!("one person, three cities, nobody happy")
  };
  assert_eq!(c.sorts, [("city".to_string(), 3), ("person".to_string(), 1)]);
  assert!(c.premises.iter().all(|t| t.hyps().is_empty()));
}

#[test]
fn user_names_cannot_clash_with_the_model_domain() {
  let mut l = Logic::new_classical().unwrap();
  let t = parse(&l, "T");
  l.define("dom2_1", &t).unwrap();
  l.define("dom2", &t).unwrap();
  let claim = parse(&l, "every x : 'a. (p : 'a -> bool) x");
  assert!(matches!(countermodel(&mut l, &[], &claim, 2).unwrap(), Outcome::Model(_)));
}

#[test]
fn many_free_words_still_get_tried() {
  let mut l = numbers();
  let p: Vec<_> = [
    "10 <= (a : num)",
    "20 <= (b : num)",
    "30 <= (c : num)",
    "40 <= (a : num) + (b : num)",
    "50 <= (b : num) + (c : num)",
  ]
  .iter()
  .map(|s| parse(&l, s))
  .collect();
  let claim = parse(&l, "60 <= (a : num) + (c : num)");
  let Outcome::Model(c) = countermodel(&mut l, &p, &claim, 1).unwrap() else {
    panic!("a = 10, b = 30, c = 30 is a countermodel")
  };
  assert!(c.negated_conclusion.is_some());
}

#[test]
fn a_word_fixed_by_a_linear_equation_gets_its_value() {
  let mut l = numbers();
  let p = [parse(&l, "(n : num) + 60 = 1700"), parse(&l, "(b : bool) => (n : num) = 0")];
  let claim = parse(&l, "(b : bool)");
  let Outcome::Model(c) = countermodel(&mut l, &p, &claim, 1).unwrap() else {
    panic!("b is false and n = 1640")
  };
  assert!(
    c.assignment
      .contains(&("n".to_string(), "1640".to_string())),
    "{:?}",
    c.assignment
  );
}

#[test]
fn a_square_root_is_found() {
  let mut l = numbers();
  let p = [parse(&l, "(a : num) * (a : num) = 1369")];
  let claim = parse(&l, "(c : bool)");
  let Outcome::Model(c) = countermodel(&mut l, &p, &claim, 1).unwrap() else {
    panic!("a = 37, c false")
  };
  assert!(c.assignment.contains(&("a".to_string(), "37".to_string())));
}

#[test]
fn values_come_from_conjunctions_of_premises() {
  let mut l = numbers();
  let p = [parse(&l, "(a : num) = 825 and (b : num) = 560")];
  let small = parse(&l, "(a : num) * (b : num) < 100");
  let Outcome::Model(c) = countermodel(&mut l, &p, &small, 1).unwrap() else {
    panic!("825 * 560 is not below 100")
  };
  assert!(c.assignment.contains(&("a".to_string(), "825".to_string())));
  // Every word is fixed, so the absence of a countermodel is exhaustive.
  let big = parse(&l, "(a : num) * (b : num) < 1000000");
  assert!(matches!(
    countermodel(&mut l, &p, &big, 1).unwrap(),
    Outcome::NoModel(Searched { numbers_sampled: false, .. })
  ));
}

#[test]
fn necessity_says_when_numbers_were_only_sampled() {
  let mut l = numbers();
  let p = [parse(&l, "(x : num) + (y : num) = (y : num) + (x : num)")];
  let claim = parse(&l, "(x : num) + 0 = (x : num)");
  let v = necessity(&mut l, &p, &claim, 1).unwrap();
  assert!(matches!(&v[0], Necessity::NotShownNecessary(s) if s.numbers_sampled));
}

#[test]
fn functions_into_a_sort_have_certified_models() {
  let mut l = Logic::new_classical().unwrap();
  let prem = parse(&l, "every x : 'person. (kind : 'person -> bool) ((mother : 'person -> 'person) x)");
  let claim = parse(&l, "(kind : 'person -> bool) (ann : 'person)");
  let c = countermodel(&mut l, std::slice::from_ref(&prem), &claim, 2)
    .unwrap()
    .model()
    .expect("ann need not be kind");
  assert_eq!(c.domain_size(), 2);
  assert!(c.premises[0].hyps().is_empty() && c.premises[0].postulates().is_empty());
  assert!(c.negated_conclusion.is_some());
  assert!(
    c.assignment
      .iter()
      .any(|(p, v)| p == "mother" && v.contains('↦')),
    "{:?}",
    c.assignment
  );
  // Two arguments, one of them a statement; three things need two bits each.
  let pick = "(pick : 'person -> bool -> 'person)";
  let prems = [
    parse(&l, &format!("every x : 'person. not ({pick} x T = {pick} x F)")),
    parse(&l, &format!("every x : 'person. every p : bool. not ({pick} x p = x)")),
  ];
  let claim = parse(&l, &format!("{pick} (ann : 'person) T = (ann : 'person)"));
  let c = countermodel(&mut l, &prems, &claim, 3)
    .unwrap()
    .model()
    .expect("three things do");
  assert_eq!(c.domain_size(), 3);
}

#[test]
fn functions_of_functions_are_reported_not_aborted() {
  let mut l = Logic::new_classical().unwrap();
  let all = "(all : ('person -> bool) -> bool)";
  let kind = "(kind : 'person -> bool)";
  let prem = parse(&l, &format!("{all} {kind}"));
  let claim = parse(&l, &format!("{all} (tall : 'person -> bool)"));
  let out = countermodel(&mut l, std::slice::from_ref(&prem), &claim, 2).unwrap();
  let Outcome::NoModel(s) = out else { panic!("{out:?}") };
  assert!(s.cannot_search.is_some());
  assert_eq!(s.up_to, 0);
  assert!(s.describe("counterexample").contains("search was possible"));
  let claim = parse(&l, &format!("{all} {kind} or {all} (tall : 'person -> bool)"));
  // A proved claim still gets its premise report.
  let th = l
    .prove(std::slice::from_ref(&prem), &claim)
    .unwrap()
    .expect("provable");
  let premises = [Premise {
    label: "K".into(),
    statement: prem,
  }];
  let r = report(&mut l, &th, &premises, 2).unwrap();
  assert!(matches!(&r.roles[0].1, Role::Undecided(s) if s.cannot_search.is_some()));
}
