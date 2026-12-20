//! Rules for ?, or , not and F. Each test checks the exact conclusion and the
//! exact hypothesis set, since premise tracking is the point of the system.

use canon_kernel::Thm;
use canon_logic::Logic;

fn logic() -> Logic {
  Logic::new().expect("bool theory builds")
}

fn show(l: &Logic, th: &Thm) -> (String, Vec<String>) {
  let mut hyps: Vec<String> = th.hyps().iter().map(|h| l.print(h)).collect();
  hyps.sort();
  (l.print(th.concl()), hyps)
}

#[test]
fn exists_introduction_and_choose() {
  let l = logic();
  let ex = l.parse("some x : bool. x").unwrap();
  let th = l.exists(&ex, &l.parse("T").unwrap(), l.truth()).unwrap();
  assert_eq!(show(&l, &th), ("some x : bool. x".into(), vec![]));
  // From {some x. x} and {v} ⊢ T, conclude {some x. x} ⊢ T: v is discharged.
  let v = l.parse("(v : bool)").unwrap();
  let v_t = l
    .conjunct2(&l.conj(&l.thy.assume(&v).unwrap(), l.truth()).unwrap())
    .unwrap();
  let got = l.choose(&v, &l.thy.assume(&ex).unwrap(), &v_t).unwrap();
  assert_eq!(show(&l, &got), ("T".into(), vec!["some x : bool. x".into()]));
}

#[test]
fn disjunction_is_commutative() {
  let l = logic();
  let (p, q) = (l.parse("(p : bool)").unwrap(), l.parse("(q : bool)").unwrap());
  let or = l.parse("(p : bool) or (q : bool)").unwrap();
  let left = l.disj2(&q, &l.thy.assume(&p).unwrap()).unwrap(); // {p} ⊢ q or p
  let right = l.disj1(&l.thy.assume(&q).unwrap(), &p).unwrap(); // {q} ⊢ q or p
  assert_eq!(show(&l, &left).0, "(q : bool) or (p : bool)");
  let got = l
    .disj_cases(&l.thy.assume(&or).unwrap(), &left, &right)
    .unwrap();
  assert_eq!(
    show(&l, &got),
    ("(q : bool) or (p : bool)".into(), vec!["(p : bool) or (q : bool)".into()])
  );
}

#[test]
fn negation_and_ex_falso() {
  let l = logic();
  let p = l.parse("(p : bool)").unwrap();
  let not_p = l.parse("not (p : bool)").unwrap();
  // {~p, p} ⊢ F
  let f = l
    .mp(&l.not_elim(&l.thy.assume(&not_p).unwrap()).unwrap(), &l.thy.assume(&p).unwrap())
    .unwrap();
  assert_eq!(show(&l, &f), ("F".into(), vec!["(p : bool)".into(), "not (p : bool)".into()]));
  // ...hence anything, with the same premises.
  let q = l.contr(&l.parse("(q : bool)").unwrap(), &f).unwrap();
  assert_eq!(show(&l, &q).0, "(q : bool)");
  assert_eq!(q.hyps().len(), 2);
  // not_intro and not_elim are inverse.
  let imp = l.parse("(p : bool) => F").unwrap();
  let np = l.not_intro(&l.thy.assume(&imp).unwrap()).unwrap();
  assert_eq!(show(&l, &np).0, "not (p : bool)");
  assert_eq!(show(&l, &l.not_elim(&np).unwrap()).0, "(p : bool) => F");
}

/// Rules must return exactly the promised instance when a component is itself a
/// beta-redex; reducing it further would break `disch`, `conjunct1` and `spec`.
#[test]
fn redex_components_are_not_reduced() {
  let l = logic();
  let r = "(\\x : bool. x) (p : bool)";
  let rt = l.parse(r).unwrap();
  let conj = l.parse(&format!("({r}) and (q : bool)")).unwrap();
  let c1 = l.conjunct1(&l.thy.assume(&conj).unwrap()).unwrap();
  assert_eq!(c1.concl(), &rt);
  let d = l.disch(&rt, &l.thy.assume(&rt).unwrap()).unwrap();
  assert_eq!(d.concl(), &l.parse(&format!("({r}) => ({r})")).unwrap());
  let all = l.parse("every y : bool. (\\x : bool. x) y").unwrap();
  let s = l
    .spec(&l.parse("(p : bool)").unwrap(), &l.thy.assume(&all).unwrap())
    .unwrap();
  assert_eq!(s.concl(), &rt);
}
