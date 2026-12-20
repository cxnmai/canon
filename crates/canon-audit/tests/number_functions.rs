//! Number words that depend on a situation or a thing (`notice : 's -> num`,
//! `age : 'p -> num`): countermodels give them a table of values, certified
//! by the kernel.

use canon_audit::{Outcome, consistency, countermodel};
use canon_logic::Logic;

fn logic() -> Logic {
  let mut l = Logic::new_classical().unwrap();
  l.add_numbers().unwrap();
  l
}

fn parse(l: &Logic, s: &str) -> canon_kernel::Term {
  l.parse(s).unwrap()
}

#[test]
fn notice_of_the_actual_situation() {
  let mut l = logic();
  let premises = vec![
    parse(&l, "30 <= (notice : 's -> num) (actual : 's)"),
    parse(
      &l,
      "every v : 's. (ideal : 's -> 's -> bool) (actual : 's) v => 40 <= (notice : 's -> num) v",
    ),
  ];
  let claim = parse(&l, "(notice : 's -> num) (actual : 's) = 40");
  let Outcome::Model(c) = countermodel(&mut l, &premises, &claim, 3).unwrap() else {
    panic!("notice actual = 30 is a countermodel")
  };
  assert_eq!(c.premises.len(), 2);
  assert!(c.premises.iter().all(|th| th.hyps().is_empty()));
  assert!(c.negated_conclusion.is_some());
  let notice = c.assignment.iter().find(|(p, _)| p == "notice").unwrap();
  assert!(notice.1.starts_with('{') && notice.1.contains('↦'), "{}", notice.1);
}

#[test]
fn age_of_another_person() {
  let mut l = logic();
  let premises = vec![parse(&l, "18 <= (age : 'p -> num) (ann : 'p)")];
  let claim = parse(&l, "(age : 'p -> num) (bob : 'p) < 18");
  let Outcome::Model(c) = countermodel(&mut l, &premises, &claim, 2).unwrap() else {
    panic!("bob may be an adult")
  };
  assert!(c.negated_conclusion.is_some());
}

#[test]
fn a_fixed_age_does_not_fix_another() {
  let mut l = logic();
  let premises = vec![parse(&l, "(age : 'p -> num) (ann : 'p) = 20")];
  let claim = parse(&l, "(age : 'p -> num) (ann : 'p) = 21");
  let Outcome::Model(c) = countermodel(&mut l, &premises, &claim, 2).unwrap() else {
    panic!("age ann = 20 and not 21")
  };
  assert!(c.negated_conclusion.is_some());
  let age = c.assignment.iter().find(|(p, _)| p == "age").unwrap();
  assert!(age.1.contains("↦ 20"), "{}", age.1);
}

#[test]
fn contradictory_ages_have_no_model() {
  let mut l = logic();
  let premises = vec![parse(&l, "(age : 'p -> num) (ann : 'p) = 20 and not ((age : 'p -> num) (ann : 'p) = 20)")];
  match consistency(&mut l, &premises, 3).unwrap() {
    Outcome::NoModel(s) => assert!(s.numbers_sampled),
    Outcome::Model(_) => panic!("inconsistent"),
  }
}

#[test]
fn sums_over_cases_and_two_arguments() {
  let mut l = logic();
  // Two people: whoever is `p` has age + 1 > 30, and `p` differs from `ann`.
  let premises = vec![
    parse(&l, "(age : 'p -> num) (p : 'p) + 1 < 32"),
    parse(&l, "not ((p : 'p) = (ann : 'p))"),
    parse(&l, "(age : 'p -> num) (ann : 'p) = 30"),
  ];
  let claim = parse(&l, "(age : 'p -> num) (p : 'p) + (age : 'p -> num) (ann : 'p) < 61");
  match countermodel(&mut l, &premises, &claim, 2).unwrap() {
    Outcome::NoModel(_) => {},
    Outcome::Model(_) => panic!("age p <= 30, so the sum is at most 60"),
  }
  let claim = parse(&l, "(age : 'p -> num) (p : 'p) + (age : 'p -> num) (ann : 'p) < 60");
  assert!(matches!(countermodel(&mut l, &premises, &claim, 2).unwrap(), Outcome::Model(_)));
  let pair = parse(&l, "(score : 'p -> 'p -> num) (p : 'p) (ann : 'p) = 7 and not ((p : 'p) = (ann : 'p))");
  let Outcome::Model(c) = consistency(&mut l, &[pair], 2).unwrap() else {
    panic!("a two-argument table")
  };
  let score = &c.assignment.iter().find(|(p, _)| p == "score").unwrap().1;
  assert!(score.contains("(p·2·0, p·2·1) ↦ 7") || score.contains("(p·2·1, p·2·0) ↦ 7"), "{score}");
  // Reading a number function by choice rests on SELECT, and the certificate says so.
  assert!(c.premises[0].postulates().iter().any(|p| &**p == "SELECT"));
}
