//! Alternative readings of premises (X10).

use canon_audit::readings::variants;
use canon_logic::Logic;

fn modal() -> Logic {
  let mut l = Logic::new_classical().unwrap();
  let must = l
    .parse("\\r : 'w -> 'w -> bool. \\p : 'w -> bool. \\w : 'w. every v : 'w. r w v => p v")
    .unwrap();
  l.define("must", &must).unwrap();
  l
}

fn check(l: &Logic, premise: &str, expected: &[(&str, &str)]) {
  let vs = variants(l, &l.parse(premise).unwrap()).unwrap();
  let got: Vec<_> = vs.iter().map(|v| (v.kind, v.term.clone())).collect();
  let want: Vec<_> = expected
    .iter()
    .map(|(k, s)| (*k, l.parse(s).unwrap()))
    .collect();
  assert_eq!(got, want, "{:?}", vs.iter().map(|v| l.print(&v.term)).collect::<Vec<_>>());
}

#[test]
fn universal_conditional() {
  let l = Logic::new_classical().unwrap();
  check(
    &l,
    "every x : 'a. (p : 'a -> bool) x => (q : 'a -> bool) x",
    &[
      ("two-way", "every x : 'a. (p : 'a -> bool) x = (q : 'a -> bool) x"),
      ("converse", "every x : 'a. (q : 'a -> bool) x => (p : 'a -> bool) x"),
    ],
  );
}

#[test]
fn narrow_scope_premise_gets_wide_variant() {
  let l = modal();
  check(
    &l,
    "(know : 'w -> bool) (w0 : 'w) => must (r : 'w -> 'w -> bool) (sin : 'w -> bool) (w0 : 'w)",
    &[
      (
        "two-way",
        "(know : 'w -> bool) (w0 : 'w) = must (r : 'w -> 'w -> bool) (sin : 'w -> bool) (w0 : 'w)",
      ),
      (
        "converse",
        "must (r : 'w -> 'w -> bool) (sin : 'w -> bool) (w0 : 'w) => (know : 'w -> bool) (w0 : 'w)",
      ),
      (
        "wide-scope",
        "must (r : 'w -> 'w -> bool) (\\v : 'w. (know : 'w -> bool) v => (sin : 'w -> bool) v) (w0 : 'w)",
      ),
    ],
  );
}

#[test]
fn wide_scope_premise_gets_narrow_variant() {
  let l = modal();
  check(
    &l,
    "must (r : 'w -> 'w -> bool) (\\v : 'w. (know : 'w -> bool) v => (sin : 'w -> bool) v) (w0 : 'w)",
    &[(
      "narrow-scope",
      "(know : 'w -> bool) (w0 : 'w) => must (r : 'w -> 'w -> bool) (sin : 'w -> bool) (w0 : 'w)",
    )],
  );
}

#[test]
fn quantifier_order_swaps_both_ways() {
  let l = Logic::new_classical().unwrap();
  check(
    &l,
    "every x : 'a. some y : 'a. (l : 'a -> 'a -> bool) x y",
    &[("quantifier-order", "some y : 'a. every x : 'a. (l : 'a -> 'a -> bool) x y")],
  );
  check(
    &l,
    "some y : 'a. every x : 'a. (l : 'a -> 'a -> bool) x y",
    &[("quantifier-order", "every x : 'a. some y : 'a. (l : 'a -> 'a -> bool) x y")],
  );
}

#[test]
fn conjunction_recurses_into_universal_conditional() {
  let l = Logic::new_classical().unwrap();
  check(
    &l,
    "(a : bool) and (every x : 'a. (q : 'a -> bool) x => (r : 'a -> bool) x)",
    &[
      ("two-way", "(a : bool) and (every x : 'a. (q : 'a -> bool) x = (r : 'a -> bool) x)"),
      ("converse", "(a : bool) and (every x : 'a. (r : 'a -> bool) x => (q : 'a -> bool) x)"),
    ],
  );
}

#[test]
fn plain_atom_has_no_variants() {
  let l = Logic::new_classical().unwrap();
  check(&l, "(p : 'a -> bool) (c : 'a)", &[]);
}

#[test]
fn two_way_exclusion_changes_the_verdict() {
  let l = Logic::new_classical().unwrap();
  let rule = l
    .parse("every x : 'a. (citizen : 'a -> bool) x and not (excluded : 'a -> bool) x => (brit : 'a -> bool) x")
    .unwrap();
  let exclusion = l
    .parse("every x : 'a. (p : 'a -> bool) x => (excluded : 'a -> bool) x")
    .unwrap();
  let facts = [
    l.parse("(citizen : 'a -> bool) (dana : 'a)").unwrap(),
    l.parse("not (p : 'a -> bool) (dana : 'a)").unwrap(),
  ];
  let claim = l.parse("(brit : 'a -> bool) (dana : 'a)").unwrap();
  let mut original = vec![rule.clone(), exclusion.clone()];
  original.extend(facts.iter().cloned());
  assert!(l.prove(&original, &claim).unwrap().is_none());

  let vs = variants(&l, &exclusion).unwrap();
  let two_way = vs.iter().find(|v| v.kind == "two-way").expect("two-way");
  let mut shifted = vec![rule, two_way.term.clone()];
  shifted.extend(facts);
  assert!(l.prove(&shifted, &claim).unwrap().is_some());
}
