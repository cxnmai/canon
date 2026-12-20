//! The bool theory and its derived rules, checked through the kernel.

use canon_kernel::Thm;
use canon_kernel::{KernelError, Type};
use canon_logic::{Logic, LogicError};

fn logic() -> Logic {
  Logic::new().expect("bool theory builds")
}

fn concl(l: &Logic, th: &Thm) -> String {
  l.print(th.concl())
}

fn hyps(l: &Logic, th: &Thm) -> Vec<String> {
  th.hyps().iter().map(|h| l.print(h)).collect()
}

#[test]
fn definitions_are_conservative() {
  let l = logic();
  for name in ["T", "and", "imp", "forall", "exists", "or", "F", "not"] {
    let def = l.definition(name).unwrap();
    assert!(def.hyps().is_empty() && def.postulates().is_empty(), "{name}");
  }
  assert_eq!(concl(&l, l.truth()), "T");
  assert!(l.truth().hyps().is_empty() && l.truth().postulates().is_empty());
}

#[test]
fn conjunction_introduction_and_elimination() {
  let l = logic();
  let (p, q) = (l.parse("(p : bool)").unwrap(), l.parse("(q : bool)").unwrap());
  let pq = l
    .conj(&l.thy.assume(&p).unwrap(), &l.thy.assume(&q).unwrap())
    .unwrap();
  assert_eq!(concl(&l, &pq), "(p : bool) and (q : bool)");
  assert_eq!(hyps(&l, &pq), ["(p : bool)", "(q : bool)"]);
  assert_eq!(concl(&l, &l.conjunct1(&pq).unwrap()), "(p : bool)");
  assert_eq!(concl(&l, &l.conjunct2(&pq).unwrap()), "(q : bool)");
}

#[test]
fn implication_rules() {
  let l = logic();
  let p = l.parse("(p : bool)").unwrap();
  let q = l.parse("(q : bool)").unwrap();
  let imp = l.parse("(p : bool) => (q : bool)").unwrap();
  let got = l
    .mp(&l.thy.assume(&imp).unwrap(), &l.thy.assume(&p).unwrap())
    .unwrap();
  assert_eq!(concl(&l, &got), "(q : bool)");
  assert_eq!(got.hyps().len(), 2);
  // Discharging gives a theorem with no hypotheses.
  let taut = l.disch(&p, &l.thy.assume(&p).unwrap()).unwrap();
  assert_eq!(concl(&l, &taut), "(p : bool) => (p : bool)");
  assert!(taut.hyps().is_empty());
  // ...and discharging only removes that assumption.
  let partial = l.disch(&q, &got).unwrap();
  assert_eq!(concl(&l, &partial), "(q : bool) => (q : bool)");
  assert_eq!(partial.hyps().len(), 2);
}

#[test]
fn quantifier_rules() {
  let l = logic();
  let x = l.parse("(x : bool)").unwrap();
  let all = l.generalize(&x, &l.thy.refl(&x).unwrap()).unwrap();
  assert_eq!(concl(&l, &all), "every x : bool. x = x");
  let inst = l.spec(&l.parse("T").unwrap(), &all).unwrap();
  assert_eq!(concl(&l, &inst), "T = T");
  // Generalizing a variable that is free in a hypothesis is refused by the kernel.
  let h = l.thy.assume(&x).unwrap();
  assert_eq!(l.generalize(&x, &h).unwrap_err(), LogicError::Kernel(KernelError::FreeInHypotheses));
}

/// The project's core capability, end to end through the kernel: a Kant-shaped
/// inference whose theorem reports exactly the premises it used.
#[test]
fn premises_are_reported_exactly() {
  let mut l = logic();
  l.thy.new_type("maxim", 0).unwrap();
  let maxim = Type::app("maxim", vec![]).unwrap();
  for c in ["passes_practical", "forbidden_adopt"] {
    l.thy
      .new_constant(c, &Type::fun(maxim.clone(), Type::bool()).unwrap())
      .unwrap();
  }
  // The core-notation line from examples/showcase.cn parses as written.
  let hi = l
    .parse("every m : maxim. not passes_practical m => forbidden_adopt m")
    .unwrap();
  let trust = l.parse("not passes_practical (fp : maxim)").unwrap();
  let unused = l.parse("(someone_exists : bool)").unwrap();
  let fp = l.parse("(fp : maxim)").unwrap();
  // From the premises {Hi, Trust}: forbidden_adopt fp.
  let step = l.spec(&fp, &l.thy.assume(&hi).unwrap()).unwrap();
  let t1 = l.mp(&step, &l.thy.assume(&trust).unwrap()).unwrap();
  assert_eq!(concl(&l, &t1), "forbidden_adopt (fp : maxim)");
  let mut used = hyps(&l, &t1);
  used.sort();
  let mut expected = vec![l.print(&hi), l.print(&trust)];
  expected.sort();
  assert_eq!(used, expected, "exactly the premises used");
  assert!(!hyps(&l, &t1).contains(&l.print(&unused)));
  assert!(t1.postulates().is_empty(), "no postulates were used");
  // The showcase line itself.
  let raw = l
    .parse("every m : maxim. passes_practical m => not forbidden_adopt m")
    .unwrap();
  assert_eq!(l.print(&raw), "every m : maxim. passes_practical m => not forbidden_adopt m");
}
