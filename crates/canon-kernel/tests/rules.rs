//! Adversarial tests for the kernel. Each must-fail
//! test asserts the specific side condition that refused, not just "an error".

use canon_kernel::{KernelError as E, MAX_DEPTH, Term, Theory, Thm, Type};

fn b() -> Type {
  Type::bool()
}
fn a() -> Type {
  Type::var("a")
}
fn var(n: &str, ty: Type) -> Term {
  Term::free(n, ty).unwrap()
}
fn eq(l: &Term, r: &Term) -> Term {
  Term::mk_eq(l, r).unwrap()
}
fn lam(v: &Term, body: &Term) -> Term {
  Term::abs(v, body).unwrap()
}
fn app(f: &Term, x: &Term) -> Term {
  Term::comb(f, x).unwrap()
}
/// `λx:bool. x`, with a chosen binder name.
fn id(binder: &str) -> Term {
  let x = var(binder, b());
  lam(&x, &x)
}
/// Derived symmetry: from `⊢ l = r` get `⊢ r = l` (MK_COMB, REFL, EQ_MP).
fn sym(thy: &Theory, th: &Thm) -> Thm {
  let (l, _) = th.concl().dest_eq().unwrap();
  let eqc = Term::constant("=", fun(l.ty().clone(), fun(l.ty().clone(), b()))).unwrap();
  let step = thy.mk_comb(&thy.refl(&eqc).unwrap(), th).unwrap(); // (= l) = (= r)
  let step = thy.mk_comb(&step, &thy.refl(l).unwrap()).unwrap(); // (l = l) = (r = l)
  thy.eq_mp(&step, &thy.refl(l).unwrap()).unwrap()
}

#[test]
fn refl_and_undeclared_constant() {
  let thy = Theory::new();
  let x = var("x", b());
  assert_eq!(thy.refl(&x).unwrap().concl(), &eq(&x, &x));
  let c = Term::constant("c", b()).unwrap();
  assert_eq!(thy.refl(&c).unwrap_err(), E::UnknownConstant("c".into()));
}

#[test]
fn trans_requires_matching_middle_and_equations() {
  let thy = Theory::new();
  let (x, y) = (var("x", b()), var("y", b()));
  let rx = thy.refl(&x).unwrap();
  let ry = thy.refl(&y).unwrap();
  assert!(thy.trans(&rx, &rx).is_ok());
  assert_eq!(thy.trans(&rx, &ry).unwrap_err(), E::Mismatch);
  let p = thy.assume(&x).unwrap();
  assert_eq!(thy.trans(&p, &rx).unwrap_err(), E::NotAnEquation);
}

#[test]
fn alpha_equivalence_is_equality() {
  let thy = Theory::new();
  assert_eq!(id("x"), id("y"));
  let th = thy.trans(&thy.refl(&id("x")).unwrap(), &thy.refl(&id("y")).unwrap());
  assert!(th.is_ok());
  // Hypotheses are deduplicated modulo α.
  let h1 = thy.assume(&eq(&id("x"), &id("x"))).unwrap();
  let h2 = thy.assume(&eq(&id("y"), &id("y"))).unwrap();
  assert_eq!(thy.trans(&h1, &h2).unwrap().hyps().len(), 1);
}

#[test]
fn mk_comb_rejects_ill_typed_application() {
  let thy = Theory::new();
  let f = var("f", fun(b(), b()));
  let (x, z) = (var("x", b()), var("z", a()));
  let rf = thy.refl(&f).unwrap();
  assert!(thy.mk_comb(&rf, &thy.refl(&x).unwrap()).is_ok());
  assert_eq!(thy.mk_comb(&rf, &thy.refl(&z).unwrap()).unwrap_err(), E::TypeMismatch);
  assert_eq!(Term::comb(&x, &x).unwrap_err(), E::NotAFunction);
}

#[test]
fn abs_rejects_variable_free_in_hypotheses_and_non_variables() {
  let thy = Theory::new();
  let (x, y, z) = (var("x", b()), var("y", b()), var("z", b()));
  let th = thy.assume(&eq(&x, &y)).unwrap(); // {x = y} ⊢ x = y
  assert_eq!(thy.abs(&x, &th).unwrap_err(), E::FreeInHypotheses);
  let ok = thy.abs(&z, &th).unwrap();
  assert_eq!(ok.concl(), &eq(&lam(&z, &x), &lam(&z, &y)));
  // Same name, different type: not the hypothesis variable, so allowed.
  assert!(thy.abs(&var("x", a()), &th).is_ok());
  let c = Term::constant("=", fun(b(), fun(b(), b()))).unwrap();
  assert_eq!(thy.abs(&c, &th).unwrap_err(), E::NotAVariable);
}

#[test]
fn beta_reduces_redexes_only() {
  let thy = Theory::new();
  let y = var("y", b());
  let redex = app(&id("x"), &y);
  assert_eq!(thy.beta(&redex).unwrap().concl(), &eq(&redex, &y));
  assert_eq!(thy.beta(&y).unwrap_err(), E::NotARedex);
}

#[test]
fn assume_requires_boolean() {
  let thy = Theory::new();
  assert_eq!(thy.assume(&var("z", a())).unwrap_err(), E::NotBoolean);
}

#[test]
fn eq_mp_requires_matching_antecedent() {
  let thy = Theory::new();
  let (p, q) = (var("p", b()), var("q", b()));
  let ap = thy.assume(&p).unwrap();
  let th = thy.eq_mp(&thy.refl(&p).unwrap(), &ap).unwrap();
  assert_eq!(th.hyps(), std::slice::from_ref(&p));
  assert_eq!(thy.eq_mp(&thy.refl(&q).unwrap(), &ap).unwrap_err(), E::Mismatch);
}

#[test]
fn deduct_antisym_discharges_crosswise() {
  let thy = Theory::new();
  let (p, q) = (var("p", b()), var("q", b()));
  let (ap, aq) = (thy.assume(&p).unwrap(), thy.assume(&q).unwrap());
  let th = thy.deduct_antisym(&ap, &aq).unwrap();
  assert_eq!(th.hyps().len(), 2);
  assert_eq!(th.concl(), &eq(&p, &q));
  let th = thy.deduct_antisym(&ap, &ap).unwrap();
  assert!(th.hyps().is_empty());
}

#[test]
fn inst_checks_types_variables_and_duplicates() {
  let thy = Theory::new();
  let (x, y, z) = (var("x", b()), var("y", b()), var("z", a()));
  let th = thy.refl(&x).unwrap();
  assert_eq!(thy.inst(&[(x.clone(), y.clone())], &th).unwrap().concl(), &eq(&y, &y));
  assert_eq!(thy.inst(&[(x.clone(), z.clone())], &th).unwrap_err(), E::TypeMismatch);
  assert_eq!(thy.inst(&[(id("x"), id("x"))], &th).unwrap_err(), E::NotAVariable);
  assert_eq!(
    thy
      .inst(&[(x.clone(), y.clone()), (x.clone(), x.clone())], &th)
      .unwrap_err(),
    E::DuplicateInstantiation
  );
  let c = Term::constant("c", b()).unwrap();
  assert_eq!(thy.inst(&[(x, c)], &th).unwrap_err(), E::UnknownConstant("c".into()));
}

#[test]
fn inst_never_captures() {
  let thy = Theory::new();
  let (x, y, w) = (var("x", b()), var("y", b()), var("w", b()));
  let t = lam(&y, &eq(&x, &y)); // λy. x = y
  let th = thy.refl(&t).unwrap();
  let inst = thy.inst(&[(x, y.clone())], &th).unwrap();
  let (lhs, _) = inst.concl().dest_eq().unwrap();
  assert_eq!(lhs, &lam(&w, &eq(&y, &w))); // λw. y = w
  assert_ne!(lhs, &lam(&y, &eq(&y, &y))); // not the captured λy. y = y
}

#[test]
fn inst_type_checks_declared_types_and_arity() {
  let thy = Theory::new();
  let z = var("z", a());
  let th = thy.refl(&z).unwrap();
  let ok = thy.inst_type(&[("a", b())], &th).unwrap();
  assert_eq!(ok.concl(), &eq(&var("z", b()), &var("z", b())));
  assert_eq!(
    thy
      .inst_type(&[("a", tapp("num", vec![]))], &th)
      .unwrap_err(),
    E::UnknownType("num".into())
  );
  assert_eq!(
    thy
      .inst_type(&[("a", tapp("bool", vec![b()]))], &th)
      .unwrap_err(),
    E::WrongArity("bool".into())
  );
  assert_eq!(thy.inst_type(&[("a", b()), ("a", b())], &th).unwrap_err(), E::DuplicateInstantiation);
}

#[test]
fn constants_must_be_instances_of_their_generic_type() {
  let thy = Theory::new();
  let good = Term::constant("=", fun(b(), fun(b(), b()))).unwrap();
  assert!(thy.refl(&good).is_ok());
  for bad in [fun(b(), b()), fun(b(), fun(a(), b())), fun(b(), fun(b(), a()))] {
    let t = Term::constant("=", bad).unwrap();
    assert_eq!(thy.refl(&t).unwrap_err(), E::NotAnInstance("=".into()));
  }
}

#[test]
fn depth_bound_is_enforced() {
  let f = var("f", fun(b(), b()));
  let mut t = var("x", b());
  let mut result = Ok(());
  for _ in 0..MAX_DEPTH {
    match Term::comb(&f, &t) {
      Ok(next) => t = next,
      Err(e) => {
        result = Err(e);
        break;
      },
    }
  }
  assert_eq!(result, Err(E::TooDeep));
}

#[test]
fn theorems_cannot_cross_theories() {
  let (t1, t2) = (Theory::new(), Theory::new());
  let th = t1.refl(&var("x", b())).unwrap();
  assert_eq!(t2.trans(&th, &th).unwrap_err(), E::ForeignTheorem);
  assert_eq!(t2.inst(&[], &th).unwrap_err(), E::ForeignTheorem);
}

#[test]
fn definitions_side_conditions() {
  let mut thy = Theory::new();
  let truth = eq(&id("x"), &id("x"));
  let def = thy.new_basic_definition("T", &truth).unwrap();
  let t = Term::constant("T", b()).unwrap();
  assert_eq!(def.concl(), &eq(&t, &truth));
  assert!(def.hyps().is_empty() && def.postulates().is_empty());
  assert!(thy.refl(&t).is_ok());
  assert_eq!(thy.new_basic_definition("T", &truth).unwrap_err(), E::NameInUse("T".into()));
  let x = var("x", b());
  assert_eq!(thy.new_basic_definition("U", &x).unwrap_err(), E::NotClosed);
  let z = var("z", a());
  let poly = eq(&lam(&z, &z), &lam(&z, &z)); // : bool, mentions 'a
  assert_eq!(thy.new_basic_definition("V", &poly).unwrap_err(), E::TypeVarsEscape);
  assert!(thy.new_basic_definition("W", &lam(&z, &z)).is_ok()); // 'a in its type
}

/// `⊢ (λb. b = b) x`, a witness for a type definition over bool.
fn witness(thy: &Theory) -> Thm {
  let (bv, x) = (var("bb", b()), var("x", b()));
  let p = lam(&bv, &eq(&bv, &bv));
  let red = thy.beta(&app(&p, &x)).unwrap(); // ⊢ P x = (x = x)
  thy.eq_mp(&sym(thy, &red), &thy.refl(&x).unwrap()).unwrap()
}

#[test]
fn type_definition_produces_bijection_theorems() {
  let mut thy = Theory::new();
  let w = witness(&thy);
  let (th1, th2) = thy
    .new_basic_type_definition("one", "abs_one", "rep_one", &w)
    .unwrap();
  assert_eq!(thy.type_arity("one"), Some(0));
  let one = tapp("one", vec![]);
  let absc = Term::constant("abs_one", fun(b(), one.clone())).unwrap();
  let repc = Term::constant("rep_one", fun(one.clone(), b())).unwrap();
  let av = var("a", one);
  assert_eq!(th1.concl(), &eq(&app(&absc, &app(&repc, &av)), &av));
  let (lhs, _) = th2.concl().dest_eq().unwrap();
  let (pred, _) = lhs.dest_comb().unwrap();
  assert_eq!(pred, w.concl().dest_comb().unwrap().0);
}

#[test]
fn type_definition_side_conditions() {
  let mut thy = Theory::new();
  let w = witness(&thy);
  assert_eq!(
    thy
      .new_basic_type_definition("bool", "abs", "rep", &w)
      .unwrap_err(),
    E::NameInUse("bool".into())
  );
  assert_eq!(
    thy
      .new_basic_type_definition("t", "f", "f", &w)
      .unwrap_err(),
    E::NameInUse("f".into())
  );
  let p = var("p", b());
  let hyp = thy.assume(&p).unwrap();
  assert_eq!(
    thy
      .new_basic_type_definition("t", "abs", "rep", &hyp)
      .unwrap_err(),
    E::HasHypotheses
  );
  // ⊢ x = x is `(= x) x`: the predicate `(= x)` has a free variable.
  let open = thy.refl(&var("x", b())).unwrap();
  assert_eq!(
    thy
      .new_basic_type_definition("t", "abs", "rep", &open)
      .unwrap_err(),
    E::NotClosed
  );
  // A failed attempt leaves the theory unchanged.
  assert_eq!(thy.type_arity("t"), None);
  assert!(thy.const_type("abs").is_none());
}

#[test]
fn postulates_are_tracked_through_every_two_premise_rule() {
  let mut thy = Theory::new();
  let p = var("p", b());
  let ax = thy.new_postulate("AX", &eq(&p, &p)).unwrap();
  assert_eq!(ax.postulates(), &["AX".into()]);
  let r = thy.refl(&p).unwrap();
  let ap = thy.assume(&p).unwrap();
  for th in [
    thy.trans(&ax, &r).unwrap(),
    thy.mk_comb(&thy.refl(&id("x")).unwrap(), &ax).unwrap(),
    thy.eq_mp(&ax, &ap).unwrap(),
    thy.deduct_antisym(&ax, &ap).unwrap(),
    thy.inst(&[(p.clone(), var("q", b()))], &ax).unwrap(),
    thy.abs(&var("z", b()), &ax).unwrap(),
  ] {
    assert_eq!(th.postulates(), &["AX".into()]);
  }
  assert!(thy.trans(&r, &r).unwrap().postulates().is_empty());
  assert_eq!(thy.new_postulate("AX", &p).unwrap_err(), E::NameInUse("AX".into()));
  assert_eq!(thy.new_postulate("B", &id("x")).unwrap_err(), E::NotBoolean);
  // Type definitions inherit the witness's postulates.
  let pw = thy.new_postulate("W", &w_concl(&thy)).unwrap();
  let (th1, _) = thy
    .new_basic_type_definition("t", "abs", "rep", &pw)
    .unwrap();
  assert_eq!(th1.postulates(), &["W".into()]);
}

fn w_concl(thy: &Theory) -> Term {
  witness(thy).concl().clone()
}

fn fun(a: Type, b: Type) -> Type {
  Type::fun(a, b).unwrap()
}
fn tapp(op: &str, args: Vec<Type>) -> Type {
  Type::app(op, args).unwrap()
}

/// A term built in one theory and accepted there must be judged afresh in
/// another: what a node remembers names the theory that accepted it.
#[test]
fn a_term_accepted_in_one_theory_is_refused_in_another() {
  let (mut one, mut two) = (Theory::new(), Theory::new());
  one.new_type("t", 0).unwrap();
  one.new_constant("c", &tapp("t", vec![])).unwrap();
  let c = Term::constant("c", tapp("t", vec![])).unwrap();
  let whole = eq(&c, &c);
  let unknown_type = E::UnknownType("t".into());
  for _ in 0..2 {
    assert!(one.check_term(&whole).is_ok());
    assert_eq!(two.check_term(&whole).unwrap_err(), unknown_type);
    assert_eq!(two.check_type(c.ty()).unwrap_err(), unknown_type);
    assert_eq!(two.refl(&c).unwrap_err(), unknown_type);
  }
  // The type alone is not enough, and `c` at another type is another matter.
  two.new_type("t", 0).unwrap();
  assert_eq!(two.assume(&whole).unwrap_err(), E::UnknownConstant("c".into()));
  two.new_constant("c", &b()).unwrap();
  assert!(one.check_term(&whole).is_ok());
  assert!(two.check_term(&whole).is_err());
}

/// A refused term must stay refused until the theory declares what it lacks,
/// and the parts that were fine must not vouch for the whole.
#[test]
fn a_refused_term_is_not_remembered_as_accepted() {
  let mut thy = Theory::new();
  let (x, c) = (var("x", b()), Term::constant("c", b()).unwrap());
  let refused = || E::UnknownConstant("c".into());
  let terms = [eq(&x, &c), eq(&c, &x), lam(&x, &c), app(&lam(&x, &eq(&x, &c)), &x)];
  for t in &terms {
    for _ in 0..2 {
      assert_eq!(thy.check_term(t).unwrap_err(), refused());
    }
    assert!(thy.check_term(&x).is_ok());
    assert_eq!(thy.refl(t).unwrap_err(), refused());
  }
  // An undeclared type hidden in a binder, below an accepted body.
  let hidden = lam(&var("y", tapp("t", vec![])), &x);
  assert_eq!(thy.check_term(&hidden).unwrap_err(), E::UnknownType("t".into()));
  assert_eq!(thy.check_term(&hidden).unwrap_err(), E::UnknownType("t".into()));
  thy.new_constant("c", &b()).unwrap();
  for t in &terms {
    assert!(thy.check_term(t).is_ok());
  }
  assert!(thy.check_term(&hidden).is_err());
}
