//! Kernel robustness: deep and shared terms stay within bounds, and every
//! rule's side conditions fail when they should.

use canon_kernel::{KernelError as E, MAX_DEPTH, Term, Theory, Type};
use std::time::{Duration, Instant};

fn b() -> Type {
  Type::bool()
}
fn fun(a: Type, b: Type) -> Type {
  Type::fun(a, b).unwrap()
}
fn var(n: &str, ty: Type) -> Term {
  Term::free(n, ty).unwrap()
}

/// Run `f` on a thread with the default 2 MiB stack (debug builds included).
fn on_small_stack(f: impl FnOnce() + Send + 'static) {
  std::thread::Builder::new()
    .stack_size(2 * 1024 * 1024)
    .spawn(f)
    .unwrap()
    .join()
    .expect("thread must not overflow its stack");
}

/// A right-nested function type of the given depth.
fn deep_type(depth: u32) -> Result<Type, E> {
  let mut t = b();
  for _ in 1..depth {
    t = Type::fun(b(), t)?;
  }
  Ok(t)
}

#[test]
fn term_depth_counts_type_depth_and_comparison_fits_a_small_stack() {
  // A term of depth ≈ 2000 over types of depth ≈ 2000 is refused at
  // construction instead of aborting the process in TRANS.
  let ty = deep_type(MAX_DEPTH - 3).unwrap();
  let f = var("f", fun(ty.clone(), ty.clone()));
  let mut x = var("x", ty);
  let mut refused = None;
  for _ in 0..MAX_DEPTH {
    match Term::comb(&f, &x) {
      Ok(n) => x = n,
      Err(e) => {
        refused = Some(e);
        break;
      },
    }
  }
  assert_eq!(refused, Some(E::TooDeep));
  // The largest admissible terms still compare on a 2 MiB stack.
  on_small_stack(|| {
    let thy = Theory::new();
    // The deepest term that still leaves room for `x = x` (two more levels).
    let build = || {
      let ty = deep_type(MAX_DEPTH / 2).unwrap();
      let f = var("f", fun(ty.clone(), ty.clone()));
      let mut chain = vec![var("x", ty)];
      while let Ok(n) = Term::comb(&f, chain.last().unwrap()) {
        chain.push(n);
      }
      chain[chain.len() - 3].clone()
    };
    let (x1, x2) = (build(), build()); // equal, pointer-distinct
    let (r1, r2) = (thy.refl(&x1).unwrap(), thy.refl(&x2).unwrap());
    assert!(thy.trans(&r1, &r2).is_ok());
  });
}

#[test]
fn types_are_bounded_at_construction() {
  assert!(deep_type(MAX_DEPTH).is_ok());
  assert_eq!(deep_type(MAX_DEPTH + 1).unwrap_err(), E::TooDeep);
  on_small_stack(|| {
    let t = deep_type(MAX_DEPTH).unwrap();
    let u = deep_type(MAX_DEPTH).unwrap();
    assert_eq!(t, u);
    drop((t, u));
  });
}

#[test]
fn shared_subterms_cost_graph_size_not_tree_size() {
  let thy = Theory::new();
  let start = Instant::now();
  // As trees these have 2^40 nodes; as graphs, about 80.
  let shared = |leaf: &str| {
    let g = var("g", fun(b(), fun(b(), b())));
    let mut t = var(leaf, b());
    for _ in 0..40 {
      t = Term::comb(&Term::comb(&g, &t).unwrap(), &t).unwrap();
    }
    t
  };
  let (t1, t2) = (shared("x"), shared("x"));
  let (r1, r2) = (thy.refl(&t1).unwrap(), thy.refl(&t2).unwrap());
  assert!(thy.trans(&r1, &r2).is_ok());
  let inst = thy.inst(&[(var("x", b()), var("y", b()))], &r1).unwrap();
  assert_eq!(inst.concl().dest_eq().unwrap().0, &shared("y"));
  let h = thy.assume(&Term::mk_eq(&t1, &t2).unwrap()).unwrap();
  assert_eq!(thy.abs(&var("x", b()), &h).unwrap_err(), E::FreeInHypotheses);
  // Shared types too.
  let (mut ta, mut tb) = (Type::var("a"), Type::var("a"));
  for _ in 0..40 {
    ta = fun(ta.clone(), ta);
    tb = fun(tb.clone(), tb);
  }
  assert_eq!(ta, tb);
  let z = var("z", ta);
  let th = thy.refl(&z).unwrap();
  assert!(thy.inst_type(&[("a", b())], &th).is_ok());
  assert!(start.elapsed() < Duration::from_secs(5), "took {:?}", start.elapsed());
}

#[test]
fn remaining_side_conditions_must_fail() {
  let mut thy = Theory::new();
  let undeclared = Term::constant("c", b()).unwrap();
  let x = var("x", b());
  let redex = Term::comb(&Term::abs(&x, &undeclared).unwrap(), &x).unwrap();
  let c = || E::UnknownConstant("c".into());
  assert_eq!(thy.beta(&redex).unwrap_err(), c());
  assert_eq!(thy.assume(&undeclared).unwrap_err(), c());
  assert_eq!(thy.new_postulate("P", &undeclared).unwrap_err(), c());
  assert_eq!(thy.new_basic_definition("D", &undeclared).unwrap_err(), c());
  assert_eq!(thy.new_type("bool", 0).unwrap_err(), E::NameInUse("bool".into()));
  assert_eq!(thy.new_constant("=", &b()).unwrap_err(), E::NameInUse("=".into()));
  let num = Type::app("num", vec![]).unwrap();
  assert_eq!(thy.new_constant("k", &num).unwrap_err(), E::UnknownType("num".into()));
  // A hypothesis-free theorem with an atomic conclusion (via a postulate) is
  // not a predicate application.
  let p = var("p", b());
  let atomic = thy.new_postulate("ATOM", &p).unwrap();
  assert_eq!(
    thy
      .new_basic_type_definition("t", "abs", "rep", &atomic)
      .unwrap_err(),
    E::NotAPredicateApplication
  );
  // abs/rep must not collide with existing constants.
  let w = {
    let bb = var("bb", b());
    let pred = Term::abs(&bb, &Term::mk_eq(&bb, &bb).unwrap()).unwrap();
    thy
      .new_postulate("W", &Term::comb(&pred, &x).unwrap())
      .unwrap()
  };
  assert_eq!(
    thy
      .new_basic_type_definition("t", "=", "rep", &w)
      .unwrap_err(),
    E::NameInUse("=".into())
  );
  assert_eq!(
    thy
      .new_basic_type_definition("t", "abs", "=", &w)
      .unwrap_err(),
    E::NameInUse("=".into())
  );
}

#[test]
fn every_rule_rejects_foreign_theorems() {
  let (mut mine, other) = (Theory::new(), Theory::new());
  let x = var("x", b());
  let th = other.refl(&x).unwrap();
  let local = mine.refl(&x).unwrap();
  let foreign = Err(E::ForeignTheorem);
  assert_eq!(mine.trans(&th, &local).map(drop), foreign);
  assert_eq!(mine.trans(&local, &th).map(drop), foreign);
  assert_eq!(mine.mk_comb(&th, &local).map(drop), foreign);
  assert_eq!(mine.abs(&var("z", b()), &th).map(drop), foreign);
  assert_eq!(mine.eq_mp(&th, &local).map(drop), foreign);
  assert_eq!(mine.deduct_antisym(&local, &th).map(drop), foreign);
  assert_eq!(mine.inst(&[], &th).map(drop), foreign);
  assert_eq!(mine.inst_type(&[], &th).map(drop), foreign);
  assert_eq!(
    mine
      .new_basic_type_definition("t", "abs", "rep", &th)
      .map(drop),
    foreign
  );
}

#[test]
fn deeper_stack_keeps_the_guard_and_checks_types_and_transitivity() {
  let limit = MAX_DEPTH * 2;
  canon_kernel::on_deep_stack(limit, || {
    assert_eq!(canon_kernel::max_depth(), limit);
    assert_eq!(deep_type(limit + 1).unwrap_err(), E::TooDeep);
    assert_eq!(Term::free("x", deep_type(limit).unwrap()).unwrap_err(), E::TooDeep);
    let thy = Theory::new();
    let f = var("f", fun(b(), b()));
    let chain = |name: &str| {
      let mut x = var(name, b());
      for _ in 0..limit - 6 {
        x = Term::comb(&f, &x).unwrap();
      }
      x
    };
    let left = thy.refl(&chain("x")).unwrap();
    let right = thy.refl(&chain("x")).unwrap();
    assert!(thy.trans(&left, &right).is_ok());
    let different = thy.refl(&chain("y")).unwrap();
    assert_eq!(thy.trans(&left, &different).unwrap_err(), E::Mismatch);
    on_small_stack(|| assert_eq!(deep_type(MAX_DEPTH + 1).unwrap_err(), E::TooDeep));
  })
  .unwrap();
  assert_eq!(canon_kernel::max_depth(), MAX_DEPTH);
  assert!(canon_kernel::on_deep_stack(u32::MAX, || panic!("must reject before spawn")).is_err());
  assert!(canon_kernel::on_deep_stack(0, || panic!("must reject before spawn")).is_err());
}
