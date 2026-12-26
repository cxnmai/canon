//! Classical reasoning and a kernel-certified evaluator for closed formulas
//! over the booleans. Excluded middle is the tracked postulate
//! `EXCLUDED_MIDDLE`, so every theorem that relies on it reports it.

use crate::{Logic, LogicError, R, shape};
use canon_kernel::{Term, Thm, View};

impl Logic {
  /// The bool theory plus excluded middle, postulated as `EXCLUDED_MIDDLE`.
  pub fn new_classical() -> R<Logic> {
    let mut l = Logic::new()?;
    let p = l.parse("every p : bool. p or not p")?;
    l.lem = Some(l.thy.new_postulate("EXCLUDED_MIDDLE", &p)?);
    Ok(l)
  }

  fn lem(&self) -> R<&Thm> {
    self
      .lem
      .as_ref()
      .ok_or(LogicError::Shape("classical logic is not enabled (use Logic::new_classical)"))
  }

  /// `⊢ p or not p` (uses `EXCLUDED_MIDDLE`).
  pub fn excluded_middle(&self, p: &Term) -> R<Thm> {
    self.spec(p, self.lem()?)
  }

  /// `Γ ⊢ not p` to `Γ ⊢ p = F`.
  pub fn eqf_intro(&self, th: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let (_, p) = th
      .concl()
      .dest_comb()
      .ok_or(LogicError::Shape("eqf_intro: not a negation"))?;
    let th1 = self.mp(&self.not_elim(th)?, &thy.assume(p)?)?; // Γ ∪ {p} ⊢ F
    let f = self.konst("F")?;
    let th2 = self.contr(p, &thy.assume(&f)?)?; // {F} ⊢ p
    self.sym(&thy.deduct_antisym(&th1, &th2)?)
  }

  /// `Γ ⊢ p = F` to `Γ ⊢ not p`.
  pub fn eqf_elim(&self, th: &Thm) -> R<Thm> {
    let (p, _) = th
      .concl()
      .dest_eq()
      .ok_or(LogicError::Shape("eqf_elim: not an equation"))?;
    let f = self.thy.eq_mp(th, &self.thy.assume(p)?)?; // Γ ∪ {p} ⊢ F
    self.not_intro(&self.disch(p, &f)?)
  }

  /// From `Γ ∪ {not p} ⊢ F`, prove `Γ ⊢ p` (proof by contradiction; uses `EXCLUDED_MIDDLE`).
  pub fn ccontr(&self, p: &Term, th: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let from_not = self.contr(p, th)?; // Γ ∪ {~p} ⊢ p
    self.disj_cases(&self.excluded_middle(p)?, &thy.assume(p)?, &from_not)
  }

  /// `⊢ (x = T) or (x = F)` for a boolean term `x` (uses `EXCLUDED_MIDDLE`).
  pub fn bool_cases(&self, x: &Term) -> R<Thm> {
    let thy = &self.thy;
    let (t, f) = (self.konst("T")?, self.konst("F")?);
    let (xt, xf) = (Term::mk_eq(x, &t)?, Term::mk_eq(x, &f)?);
    let not_x = Term::comb(&self.konst("not")?, x)?;
    let left = self.disj1(&self.eqt_intro(&thy.assume(x)?)?, &xf)?;
    let right = self.disj2(&xt, &self.eqf_intro(&thy.assume(&not_x)?)?)?;
    self.disj_cases(&self.excluded_middle(x)?, &left, &right)
  }

  // ---- evaluation of closed boolean formulas ----

  fn tf(&self, v: bool) -> R<Term> {
    self.konst(if v { "T" } else { "F" })
  }

  /// `⊢ not φ` from a proof of `{φ} ⊢ F`.
  fn refute(&self, phi: &Term, f: &Thm) -> R<Thm> {
    self.not_intro(&self.disch(phi, f)?)
  }

  /// `⊢ (A op B) = W` for boolean constants `A`, `B`.
  fn bin_table(&self, op: &str, a: bool, b: bool) -> R<Thm> {
    let thy = &self.thy;
    let (ta, tb) = (self.tf(a)?, self.tf(b)?);
    let phi = if op == "=" {
      Term::mk_eq(&ta, &tb)?
    } else {
      self.mk_binop(op, &ta, &tb)?
    };
    let truth = self.truth();
    let h = || thy.assume(&phi);
    let fls = self.konst("F")?;
    let holds = match (op, a, b) {
      ("and", true, true) => Some(self.conj(truth, truth)?),
      ("or", true, _) => Some(self.disj1(truth, &tb)?),
      ("or", false, true) => Some(self.disj2(&ta, truth)?),
      ("imp", false, _) => Some(self.disch(&ta, &self.contr(&tb, &thy.assume(&fls)?)?)?),
      ("imp", true, true) => Some(self.disch(&ta, truth)?),
      ("=", x, y) if x == y => Some(thy.refl(&ta)?),
      _ => None,
    };
    if let Some(th) = holds {
      return self.eqt_intro(&th);
    }
    let f = match (op, a, b) {
      ("and", false, _) => self.conjunct1(&h()?)?,
      ("and", true, false) => self.conjunct2(&h()?)?,
      ("or", false, false) => self.disj_cases(&h()?, &thy.assume(&fls)?, &thy.assume(&fls)?)?,
      ("imp", true, false) => self.mp(&h()?, truth)?,
      ("=", true, false) => thy.eq_mp(&h()?, truth)?,
      ("=", false, true) => thy.eq_mp(&self.sym(&h()?)?, truth)?,
      _ => return shape("bin_table: unknown operator"),
    };
    self.eqf_intro(&self.refute(&phi, &f)?)
  }

  /// `⊢ not V = W` for a boolean constant `V`.
  fn not_table(&self, v: bool) -> R<Thm> {
    let thy = &self.thy;
    let fls = self.konst("F")?;
    if v {
      let phi = Term::comb(&self.konst("not")?, &self.tf(true)?)?;
      let f = self.mp(&self.not_elim(&thy.assume(&phi)?)?, self.truth())?;
      self.eqf_intro(&self.refute(&phi, &f)?)
    } else {
      self.eqt_intro(&self.not_intro(&self.disch(&fls, &thy.assume(&fls)?)?)?)
    }
  }

  /// For `lam = \x. body` and a value `v`: `body[v]`.
  pub(crate) fn instance(&self, lam: &Term, v: &Term) -> R<Term> {
    let red = self.head_beta(&Term::comb(lam, v)?)?;
    Ok(red.concl().dest_eq().expect("equation").1.clone())
  }

  /// From `{x = v}`, `⊢ body[x] = body[v]`, for `lam = \y. body[y]`.
  pub(crate) fn rewrite_case(&self, lam: &Term, x: &Term, v: &Term, xv: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let at_x = self.head_beta(&Term::comb(lam, x)?)?; // ⊢ lam x = body[x]
    let at_v = self.head_beta(&Term::comb(lam, v)?)?; // ⊢ lam v = body[v]
    let ap = self.ap_term(lam, xv)?; // {x = v} ⊢ lam x = lam v
    Ok(thy.trans(&thy.trans(&self.sym(&at_x)?, &ap)?, &at_v)?)
  }

  /// For `t = (every x. body)` over a finite type with values `v0 … v(n-1)`:
  /// `⊢ t = body[v0] and … and body[v(n-1)]`; for `?`, the disjunction.
  pub(crate) fn quant_conv(&self, t: &Term, lam: &Term, forall: bool) -> R<Thm> {
    let thy = &self.thy;
    let View::Abs(_, ty) = lam.view() else {
      return shape("quant_conv: not an abstraction");
    };
    let vals = self
      .finite_values(ty)
      .ok_or(LogicError::Shape("eval: quantifier over a type that is not finite"))?;
    let n = vals.len();
    let insts: Vec<Term> = vals
      .iter()
      .map(|v| self.instance(lam, v))
      .collect::<R<_>>()?;
    let rhs = if forall { self.conj_list(&insts)? } else { self.disj_list(&insts)? };
    let x = self.fresh("x", ty, &[t, &rhs])?;
    let items: Vec<Term> = vals
      .iter()
      .map(|v| Term::mk_eq(&x, v))
      .collect::<Result<_, _>>()?;
    let cases = self.finite_cases(&x)?; // ⊢ x = v0 or …
    let (to_rhs, from_rhs) = if forall {
      let all = thy.assume(t)?;
      let to = self.conj_in(
        &vals
          .iter()
          .map(|v| self.spec(v, &all))
          .collect::<R<Vec<_>>>()?,
      )?;
      let h = thy.assume(&rhs)?;
      let case_ths = (0..n)
        .map(|i| {
          let eq = self.rewrite_case(lam, &x, &vals[i], &thy.assume(&items[i])?)?;
          Ok(thy.eq_mp(&self.sym(&eq)?, &self.conj_out(&h, n, i)?)?)
        })
        .collect::<R<Vec<_>>>()?;
      let from = self.generalize(&x, &self.disj_elim(&cases, &items, &case_ths)?)?;
      (to, from)
    } else {
      let hx = thy.assume(&self.instance(lam, &x)?)?;
      let case_ths = (0..n)
        .map(|i| {
          let eq = self.rewrite_case(lam, &x, &vals[i], &thy.assume(&items[i])?)?;
          self.disj_in(&insts, i, &thy.eq_mp(&eq, &hx)?)
        })
        .collect::<R<Vec<_>>>()?;
      let to = self.choose(&x, &thy.assume(t)?, &self.disj_elim(&cases, &items, &case_ths)?)?;
      let witnesses = (0..n)
        .map(|i| self.exists(t, &vals[i], &thy.assume(&insts[i])?))
        .collect::<R<Vec<_>>>()?;
      let from = self.disj_elim(&thy.assume(&rhs)?, &insts, &witnesses)?;
      (to, from)
    };
    Ok(thy.deduct_antisym(&from_rhs, &to_rhs)?) // ⊢ t = rhs
  }

  /// `eval` of `a op b` that stops at the first operand that settles it: a
  /// count may be easy to show one way and out of reach the other.
  fn eval_either_way(&self, t: &Term, op: &str, a: &Term, b: &Term) -> R<Thm> {
    let thy = &self.thy;
    let truth = |th: &Thm| matches!(th.concl().dest_eq().expect("equation").1.view(), View::Const(n, _) if &**n == "T");
    // What each operand must be to settle the whole.
    let (wa, wb) = match op {
      "and" => (false, false),
      "or" => (true, true),
      _ => (false, true),
    };
    let ta = self.eval(a);
    if let Ok(ta) = &ta
      && truth(ta) == wa
    {
      return if op == "and" {
        let f = self.mp(&self.not_elim(&self.eqf_elim(ta)?)?, &self.conjunct1(&thy.assume(t)?)?)?;
        self.eqf_intro(&self.refute(t, &f)?)
      } else if op == "or" {
        self.eqt_intro(&self.disj1(&self.eqt_elim(ta)?, b)?)
      } else {
        let f = self.mp(&self.not_elim(&self.eqf_elim(ta)?)?, &thy.assume(a)?)?;
        self.eqt_intro(&self.disch(a, &self.contr(b, &f)?)?)
      };
    }
    let tb = self.eval(b)?;
    if truth(&tb) == wb {
      return match op {
        "and" => {
          let f = self.mp(&self.not_elim(&self.eqf_elim(&tb)?)?, &self.conjunct2(&thy.assume(t)?)?)?;
          self.eqf_intro(&self.refute(t, &f)?)
        },
        "or" => self.eqt_intro(&self.disj2(a, &self.eqt_elim(&tb)?)?),
        _ => self.eqt_intro(&self.disch(a, &self.eqt_elim(&tb)?)?),
      };
    }
    let ta = ta?;
    let head = self.konst(op)?;
    let step = thy.mk_comb(&self.ap_term(&head, &ta)?, &tb)?;
    Ok(thy.trans(&step, &self.bin_table(op, truth(&ta), truth(&tb))?)?)
  }

  /// Evaluate a closed term over finite types to a canonical value: returns
  /// `⊢ t = v` with `v` one of `T`, `F` or a constructor of an enumerated type.
  /// Handles `~`, ` and `, ` or `, ` => `, `=` (on bool and enumerated types),
  /// `!`/`?` over finite types, and beta-redexes. Quantifiers over bool use
  /// `EXCLUDED_MIDDLE`; everything else uses no postulate.
  pub fn eval(&self, t: &Term) -> R<Thm> {
    let thy = &self.thy;
    if crate::finite::is_value(self, t) {
      return Ok(thy.refl(t)?);
    }
    self.values.get(t, || self.compute(t))
  }

  /// `eval` of a term that is not a value yet.
  fn compute(&self, t: &Term) -> R<Thm> {
    let thy = &self.thy;
    if self.nums.is_some()
      && let Some(th) = self.eval_num(t)?
    {
      return Ok(th);
    }
    if let Some(th) = self.eval_enum_if(t)? {
      return Ok(th);
    }
    let hb = self.head_beta(t)?;
    let (_, r) = hb.concl().dest_eq().expect("equation");
    if r != t {
      let r = r.clone();
      return Ok(thy.trans(&hb, &self.eval(&r)?)?);
    }
    let mut args = Vec::new();
    let mut head = t;
    while let Some((f, x)) = head.dest_comb() {
      args.push(x.clone());
      head = f;
    }
    args.reverse();
    let View::Const(name, _) = head.view() else {
      return shape("eval: not a closed term over finite types");
    };
    let rhs = |th: &Thm| th.concl().dest_eq().expect("equation").1.clone();
    if let Some(th) = self.eval_count(t)? {
      return Ok(th);
    }
    if self.user_definition(name).is_some() {
      // A user-defined head: unfold (and beta-reduce), then evaluate.
      let e = self.expand(t)?;
      return Ok(thy.trans(&e, &self.eval(&rhs(&e))?)?);
    }
    let truth = |th: &Thm| matches!(rhs(th).view(), View::Const(n, _) if &**n == "T");
    match (&**name, args.as_slice()) {
      ("not", [a]) => {
        let ta = self.eval(a)?;
        let step = self.ap_term(head, &ta)?;
        Ok(thy.trans(&step, &self.not_table(truth(&ta))?)?)
      },
      (op @ ("and" | "or" | "imp"), [a, b]) if self.counted_things() > 0 => self.eval_either_way(t, op, a, b),
      (op @ ("and" | "or" | "imp" | "="), [a, b]) if a.ty().is_bool() => {
        let (ta, tb) = (self.eval(a)?, self.eval(b)?);
        let step = thy.mk_comb(&self.ap_term(head, &ta)?, &tb)?;
        Ok(thy.trans(&step, &self.bin_table(op, truth(&ta), truth(&tb))?)?)
      },
      ("=", [a, b]) if self.enum_type(a.ty()).is_some() => {
        let (ta, tb) = (self.eval(a)?, self.eval(b)?);
        let step = thy.mk_comb(&self.ap_term(head, &ta)?, &tb)?; // (a = b) = (ci = cj)
        let (ci, cj) = (rhs(&ta), rhs(&tb));
        let table = if ci == cj {
          self.eqt_intro(&thy.refl(&ci)?)?
        } else {
          self.eqf_intro(&self.distinct(&ci, &cj)?)?
        };
        Ok(thy.trans(&step, &table)?)
      },
      ("forall" | "exists", [lam]) if self.nums.is_some() && matches!(lam.view(), View::Abs(_, ty) if *ty == Self::num_ty()?) => {
        self.eval_over_numbers(t)
      },
      (q @ ("forall" | "exists"), [lam]) if matches!(lam.view(), View::Abs(..)) => {
        let conv = self.quant_conv(t, lam, q == "forall")?;
        Ok(thy.trans(&conv, &self.eval(&rhs(&conv))?)?)
      },
      _ => shape("eval: unsupported construct (only T, F, ~, and , or , => , = on finite types, quantifiers over finite types)"),
    }
  }
}
