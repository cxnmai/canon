//! Finite enumerated types (definitional packages), defined
//! conservatively through `new_basic_type_definition`, and the n-ary
//! conjunction/disjunction helpers that case analysis over them uses.
//!
//! Construction for `E = {c0, …, c(n-1)}`: take `k` bits with `2^k ≥ n`, and
//! represent `ci` by the predicate `ri = \x0 … x(k-1). ℓ0 and … and ℓ(k-1)` on
//! `bool^k` that holds exactly at the bit pattern of `i`. The subset predicate
//! is `\r. r = r0 or … or r = r(n-1)`. Distinctness comes from evaluating both
//! representatives at `i`'s bit pattern, and exhaustiveness from the subset
//! predicate. No postulate is used.

use crate::{Logic, LogicError, R, shape};
use canon_kernel::{Term, Thm, Type, View};

/// A finite enumerated type defined in the theory.
#[derive(Clone, Debug)]
pub struct EnumType {
  pub ty: Type,
  /// The constructors, in declaration order.
  pub ctors: Vec<Term>,
  /// `⊢ every x. x = c0 or (x = c1 or …)`, with no hypotheses and no postulates.
  pub cases: Thm,
  rep: Term,
  /// `⊢ ci = abs ri` (the constructor definitions).
  defs: Vec<Thm>,
  /// `⊢ rep (abs ri) = ri`.
  rep_abs: Vec<Thm>,
  /// The `T`/`F` arguments at which `ri` holds.
  bits: Vec<Vec<Term>>,
  /// `⊢ not (ci = cj)` at index `i * n + j`, for `i ≠ j`.
  neq: Vec<Option<Thm>>,
  /// `⊢ E_if = \b x y. abs (\x0 … . b and rep x x0 … or not b and rep y x0 …)`:
  /// `x` if `b` holds, else `y`.
  cond: Thm,
}

impl Logic {
  /// Define the enumerated type `name` with the given constructors (at least one).
  pub fn new_enum(&mut self, name: &str, ctors: &[&str]) -> R<Type> {
    self.forget();
    let n = ctors.len();
    if n == 0 {
      return shape("new_enum: an enumerated type needs at least one constructor");
    }
    // Check every name before touching the theory, so a failure leaves it unchanged.
    let (abs_name, rep_name, if_name) = (format!("{name}_abs"), format!("{name}_rep"), format!("{name}_if"));
    if self.thy.type_arity(name).is_some() {
      return Err(LogicError::Kernel(canon_kernel::KernelError::NameInUse(name.into())));
    }
    let mut consts: Vec<&str> = vec![&abs_name, &rep_name, &if_name];
    consts.extend(ctors);
    for (i, c) in consts.iter().enumerate() {
      if self.thy.const_type(c).is_some() || consts[..i].contains(c) {
        return Err(LogicError::Kernel(canon_kernel::KernelError::NameInUse((*c).into())));
      }
    }
    let mut k = 1;
    while (1usize << k) < n {
      k += 1;
    }
    let xs: Vec<Term> = (0..k)
      .map(|j| Term::free(&format!("b{j}"), Type::bool()))
      .collect::<Result<_, _>>()?;
    let not = self.konst("not")?;
    let (t, f) = (self.konst("T")?, self.konst("F")?);
    let mut reps = Vec::with_capacity(n);
    let mut bits = Vec::with_capacity(n);
    for i in 0..n {
      let pattern: Vec<bool> = (0..k).map(|j| (i >> j) & 1 == 1).collect();
      let mut body: Option<Term> = None;
      for (x, &on) in xs.iter().zip(&pattern) {
        let lit = if on { x.clone() } else { Term::comb(&not, x)? };
        body = Some(match body {
          None => lit,
          Some(b) => self.mk_binop("and", &b, &lit)?,
        });
      }
      let mut r = body.expect("k >= 1");
      for x in xs.iter().rev() {
        r = Term::abs(x, &r)?;
      }
      reps.push(r);
      bits.push(
        pattern
          .iter()
          .map(|&b| if b { t.clone() } else { f.clone() })
          .collect(),
      );
    }
    let rho = reps[0].ty().clone();
    let rv = Term::free("r", rho.clone())?;
    let items: Vec<Term> = reps
      .iter()
      .map(|r| Term::mk_eq(&rv, r))
      .collect::<Result<_, _>>()?;
    let phi = Term::abs(&rv, &self.disj_list(&items)?)?;
    let member = |l: &Logic, i: usize| -> R<Thm> {
      let at = Term::comb(&phi, &reps[i])?;
      let red = l.head_beta(&at)?; // ⊢ φ ri = (ri = r0 or …)
      let (_, ds) = red.concl().dest_eq().expect("equation");
      let ds = disjuncts(ds, n);
      let refl = l.thy.refl(&reps[i])?;
      Ok(l.thy.eq_mp(&l.sym(&red)?, &l.disj_in(&ds, i, &refl)?)?)
    };
    let witness = member(self, 0)?;
    let (th_a, th_p) = self
      .thy
      .new_basic_type_definition(name, &abs_name, &rep_name, &witness)?;
    let ty = Type::app(name, Vec::new())?;
    let absc = Term::constant(&abs_name, Type::fun(rho.clone(), ty.clone())?)?;
    let repc = Term::constant(&rep_name, Type::fun(ty.clone(), rho)?)?;
    let mut defs = Vec::with_capacity(n);
    let mut ctor_terms = Vec::with_capacity(n);
    let mut rep_abs = Vec::with_capacity(n);
    for (i, c) in ctors.iter().enumerate() {
      let def = self
        .thy
        .new_basic_definition(c, &Term::comb(&absc, &reps[i])?)?;
      ctor_terms.push(def.concl().dest_eq().expect("definition").0.clone());
      defs.push(def);
      let th = self.thy.inst(&[(rv.clone(), reps[i].clone())], &th_p)?;
      rep_abs.push(self.thy.eq_mp(&th, &member(self, i)?)?);
    }
    // Exhaustiveness: ⊢ every x. x = c0 or ….
    let thy = &self.thy;
    let x = Term::free("x", ty.clone())?;
    let ar = thy.inst(&[(Term::free("a", ty.clone())?, x.clone())], &th_a)?; // ⊢ abs (rep x) = x
    let rep_x = Term::comb(&repc, &x)?;
    let p_rep = thy.inst(&[(rv.clone(), rep_x.clone())], &th_p)?; // ⊢ φ (rep x) = (rep (abs (rep x)) = rep x)
    let in_phi = thy.eq_mp(&self.sym(&p_rep)?, &self.ap_term(&repc, &ar)?)?; // ⊢ φ (rep x)
    let unfolded = thy.eq_mp(&self.head_beta(in_phi.concl())?, &in_phi)?; // ⊢ rep x = r0 or …
    let rep_items = disjuncts(unfolded.concl(), n);
    let goal: Vec<Term> = ctor_terms
      .iter()
      .map(|c| Term::mk_eq(&x, c))
      .collect::<Result<_, _>>()?;
    let case_ths = (0..n)
      .map(|i| {
        let h = thy.assume(&rep_items[i])?; // {rep x = ri}
        let eq = thy.trans(&self.sym(&ar)?, &self.ap_term(&absc, &h)?)?; // x = abs ri
        let eq = thy.trans(&eq, &self.sym(&defs[i])?)?; // x = ci
        self.disj_in(&goal, i, &eq)
      })
      .collect::<R<Vec<_>>>()?;
    let cases = self.generalize(&x, &self.disj_elim(&unfolded, &rep_items, &case_ths)?)?;
    let cond = {
      let b = Term::free("b", Type::bool())?;
      let (x, y) = (Term::free("x", ty.clone())?, Term::free("y", ty.clone())?);
      let bits_of = |z: &Term| -> R<Term> {
        xs.iter()
          .try_fold(Term::comb(&repc, z)?, |t, v| Ok(Term::comb(&t, v)?))
      };
      let first = self.mk_binop("and", &b, &bits_of(&x)?)?;
      let second = self.mk_binop("and", &Term::comb(&not, &b)?, &bits_of(&y)?)?;
      let mut body = self.mk_binop("or", &first, &second)?;
      for v in xs.iter().rev() {
        body = Term::abs(v, &body)?;
      }
      let mut lam = Term::comb(&absc, &body)?;
      for v in [&y, &x, &b] {
        lam = Term::abs(v, &lam)?;
      }
      self.thy.new_basic_definition(&if_name, &lam)?
    };
    let e = EnumType {
      ty: ty.clone(),
      ctors: ctor_terms,
      cases,
      rep: repc,
      defs,
      rep_abs,
      bits,
      neq: Vec::new(),
      cond,
    };
    let neq = (0..n * n)
      .map(|ij| {
        let (i, j) = (ij / n, ij % n);
        (i != j).then(|| self.prove_distinct(&e, i, j)).transpose()
      })
      .collect::<R<Vec<_>>>()?;
    self.enums.insert(name.into(), EnumType { neq, ..e });
    self.forget();
    Ok(ty)
  }

  /// The enumerated type `ty`, if it is one.
  pub fn enum_type(&self, ty: &Type) -> Option<&EnumType> {
    match ty.kind() {
      canon_kernel::TypeKind::App(op, args) if args.is_empty() => self.enums.get(&**op),
      _ => None,
    }
  }

  /// The canonical values of a finite type: `[T, F]` for bool, the constructors for an enum.
  pub fn finite_values(&self, ty: &Type) -> Option<Vec<Term>> {
    if ty.is_bool() {
      return Some(vec![self.konst("T").ok()?, self.konst("F").ok()?]);
    }
    self.enum_type(ty).map(|e| e.ctors.clone())
  }

  /// `⊢ x = v0 or (x = v1 or …)` over [`Logic::finite_values`]. For bool this
  /// uses `EXCLUDED_MIDDLE`; for an enumerated type it uses no postulate.
  pub fn finite_cases(&self, x: &Term) -> R<Thm> {
    if x.ty().is_bool() {
      return self.bool_cases(x);
    }
    let e = self
      .enum_type(x.ty())
      .ok_or(LogicError::Shape("finite_cases: not a finite type"))?;
    self.spec(x, &e.cases)
  }

  /// `⊢ not (ci = cj)` for distinct constructors of one enumerated type
  /// (proved once, when the type is defined).
  pub fn distinct(&self, a: &Term, b: &Term) -> R<Thm> {
    let e = self
      .enum_type(a.ty())
      .ok_or(LogicError::Shape("distinct: not an enumerated type"))?;
    let (Some(i), Some(j)) = (e.ctors.iter().position(|c| c == a), e.ctors.iter().position(|c| c == b)) else {
      return shape("distinct: not constructors of one enumerated type");
    };
    e.neq[i * e.ctors.len() + j]
      .clone()
      .ok_or(LogicError::Shape("distinct: the constructors are equal"))
  }

  fn prove_distinct(&self, e: &EnumType, i: usize, j: usize) -> R<Thm> {
    let thy = &self.thy;
    let h = Term::mk_eq(&e.ctors[i], &e.ctors[j])?;
    let ab = thy.trans(&thy.trans(&self.sym(&e.defs[i])?, &thy.assume(&h)?)?, &e.defs[j])?; // abs ri = abs rj
    let rr = self.ap_term(&e.rep, &ab)?; // rep (abs ri) = rep (abs rj)
    let mut eq = thy.trans(&thy.trans(&self.sym(&e.rep_abs[i])?, &rr)?, &e.rep_abs[j])?; // ri = rj
    for bit in &e.bits[i] {
      eq = self.ap_thm(&eq, bit)?;
    }
    let (l, r) = eq.concl().dest_eq().expect("equation");
    let (el, er) = (self.eval(l)?, self.eval(r)?); // ri bits = T, rj bits = F
    let t_eq_f = thy.trans(&thy.trans(&self.sym(&el)?, &eq)?, &er)?;
    let fls = thy.eq_mp(&t_eq_f, self.truth())?;
    self.not_intro(&self.disch(&h, &fls)?)
  }

  /// `x` if `b` holds, else `y`, for `x` and `y` of one enumerated type.
  pub fn enum_if(&self, b: &Term, x: &Term, y: &Term) -> R<Term> {
    let e = self
      .enum_type(x.ty())
      .ok_or(LogicError::Shape("enum_if: not an enumerated type"))?;
    let c = e.cond.concl().dest_eq().expect("definition").0;
    Ok(Term::comb(&Term::comb(&Term::comb(c, b)?, x)?, y)?)
  }

  /// `⊢ (if b then ci else cj) = v` for closed `b`, with `v` the constructor
  /// it comes to; `None` if `t` is no such conditional.
  pub(crate) fn eval_enum_if(&self, t: &Term) -> R<Option<Thm>> {
    let thy = &self.thy;
    let Some(e) = self.enum_type(t.ty()) else { return Ok(None) };
    let (head, args) = crate::num::strip(t);
    if head != e.cond.concl().dest_eq().expect("definition").0 || args.len() != 3 {
      return Ok(None);
    }
    let rhs = crate::num::rhs;
    let evs = args.iter().map(|a| self.eval(a)).collect::<R<Vec<Thm>>>()?;
    let mut th = thy.refl(head)?;
    for ev in &evs {
      th = thy.mk_comb(&th, ev)?;
    }
    let (b, x, y) = (rhs(&evs[0]), rhs(&evs[1]), rhs(&evs[2]));
    let first = b == self.konst("T")?;
    let chosen = if first { &x } else { &y };
    let at = |c: &Term| {
      e.ctors
        .iter()
        .position(|k| k == c)
        .ok_or(LogicError::Shape("enum_if: not a constructor"))
    };
    // `⊢ rep c x0 … = ` the literals of c's bit pattern.
    let mut bits = Vec::new();
    for (j, _) in e.bits[0].iter().enumerate() {
      bits.push(Term::free(&format!("b{j}"), Type::bool())?);
    }
    let literals = |c: &Term| -> R<Thm> {
      let i = at(c)?;
      let mut eq = thy.trans(&self.ap_term(&e.rep, &e.defs[i])?, &e.rep_abs[i])?; // rep ci = ri
      for v in &bits {
        eq = self.ap_thm(&eq, v)?;
      }
      let red = self.head_beta(&rhs(&eq))?;
      Ok(thy.trans(&eq, &red)?)
    };
    let (lx, ly) = (literals(&x)?, literals(&y)?);
    let not_b = Term::comb(&self.konst("not")?, &b)?;
    let (and, or) = (self.konst("and")?, self.konst("or")?);
    let left = self.ap_term(&Term::comb(&and, &b)?, &lx)?;
    let right = self.ap_term(&Term::comb(&and, &not_b)?, &ly)?;
    let body = thy.mk_comb(&self.ap_term(&or, &left)?, &right)?;
    // (T and A or not T and B) = A, and with F, = B.
    let goal = Term::mk_eq(&rhs(&body), &rhs(if first { &lx } else { &ly }))?;
    let picked = self
      .prove_intuitionistic(&[], &goal)?
      .ok_or(LogicError::Shape("enum_if: the choice of cases failed"))?;
    let mut eq = thy.trans(&body, &picked)?;
    for v in bits.iter().rev() {
      eq = thy.abs(v, &eq)?;
    }
    let i = at(chosen)?;
    let (absc, _) = rhs(&e.defs[i])
      .dest_comb()
      .map(|(f, r)| (f.clone(), r.clone()))
      .expect("abs ri");
    let unfolded = self.unfold_def(&e.cond, head, &[b, x.clone(), y.clone()])?;
    let eq = thy.trans(&unfolded, &self.ap_term(&absc, &eq)?)?; // = abs ri
    Ok(Some(thy.trans(&thy.trans(&th, &eq)?, &self.sym(&e.defs[i])?)?))
  }

  // ---- n-ary connectives, right-nested ----

  pub(crate) fn disj_list(&self, ts: &[Term]) -> R<Term> {
    match ts {
      [] => shape("disj_list: empty"),
      [t] => Ok(t.clone()),
      [t, rest @ ..] => self.mk_binop("or", t, &self.disj_list(rest)?),
    }
  }

  pub(crate) fn conj_list(&self, ts: &[Term]) -> R<Term> {
    match ts {
      [] => shape("conj_list: empty"),
      [t] => Ok(t.clone()),
      [t, rest @ ..] => self.mk_binop("and", t, &self.conj_list(rest)?),
    }
  }

  /// From `Γ ⊢ ti`, prove `Γ ⊢ t0 or … or t(n-1)`.
  pub(crate) fn disj_in(&self, ts: &[Term], i: usize, th: &Thm) -> R<Thm> {
    match ts {
      [] => shape("disj_in: empty"),
      [_] => Ok(th.clone()),
      [_, rest @ ..] if i == 0 => self.disj1(th, &self.disj_list(rest)?),
      [t, rest @ ..] => self.disj2(t, &self.disj_in(rest, i - 1, th)?),
    }
  }

  /// From `Γ ⊢ t0 or … or t(n-1)` and `Δi ∪ {ti} ⊢ q` for each `i`, prove `Γ ∪ ⋃Δi ⊢ q`.
  pub(crate) fn disj_elim(&self, or_th: &Thm, ts: &[Term], cases: &[Thm]) -> R<Thm> {
    match (ts, cases) {
      ([_], [c]) => self.prove_hyp(or_th, c),
      ([_, rest @ ..], [c, more @ ..]) if rest.len() == more.len() => {
        let tail = self.disj_list(rest)?;
        let right = self.disj_elim(&self.thy.assume(&tail)?, rest, more)?;
        self.disj_cases(or_th, c, &right)
      },
      _ => shape("disj_elim: one case per disjunct"),
    }
  }

  /// From `Γi ⊢ ti`, prove `⋃Γi ⊢ t0 and … and t(n-1)`.
  pub(crate) fn conj_in(&self, ths: &[Thm]) -> R<Thm> {
    match ths {
      [] => shape("conj_in: empty"),
      [th] => Ok(th.clone()),
      [th, rest @ ..] => self.conj(th, &self.conj_in(rest)?),
    }
  }

  /// From `Γ ⊢ t0 and … and t(n-1)`, prove `Γ ⊢ ti`.
  pub(crate) fn conj_out(&self, th: &Thm, n: usize, i: usize) -> R<Thm> {
    match (n, i) {
      (1, 0) => Ok(th.clone()),
      (_, 0) => self.conjunct1(th),
      _ => self.conj_out(&self.conjunct2(th)?, n - 1, i - 1),
    }
  }
}

/// The `n` right-nested disjuncts of `t`.
fn disjuncts(t: &Term, n: usize) -> Vec<Term> {
  let mut out = Vec::with_capacity(n);
  let mut cur = t.clone();
  while out.len() + 1 < n {
    let (f, rest) = cur.dest_comb().expect("disjunction");
    let (_, first) = f.dest_comb().expect("disjunction");
    out.push(first.clone());
    cur = rest.clone();
  }
  out.push(cur);
  out
}

/// Whether `t` is a canonical value: `T`, `F`, or a constructor of an enumerated type.
pub(crate) fn is_value(l: &Logic, t: &Term) -> bool {
  match t.view() {
    View::Const(n, _) if &**n == "T" || &**n == "F" => true,
    View::Const(..) => l.enum_type(t.ty()).is_some_and(|e| e.ctors.contains(t)),
    _ => false,
  }
}
