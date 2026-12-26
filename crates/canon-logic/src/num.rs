//! The natural numbers, built definitionally on two tracked postulates, the
//! way HOL Light builds them:
//! - `INFINITY`: a type `ind` with `ind_suc` one-to-one and `ind_zero` outside
//!   its range;
//! - `SELECT`: Hilbert choice, `every P x. P x => P (select P)`.
//!
//! `num` is the least subset of `ind` holding `ind_zero` and closed under
//! `ind_suc`. Primitive recursion (`num_rec`) is defined with `select` from
//! the least relation closed under the recursion steps, and `+`, `*` and `<=`
//! from it. Every theorem that uses these postulates reports them.

use crate::{Logic, LogicError, R, match_type};
use canon_kernel::{Term, Thm, Type, View};
use std::collections::BTreeMap;

/// The number theory: constants and their characterising theorems.
pub struct Nums {
  pub ty: Type,
  /// Named theorems, e.g. `suc_inj`, `add_suc`.
  pub thms: BTreeMap<&'static str, Thm>,
  pub(crate) defs: BTreeMap<&'static str, Thm>,
  /// Each theorem `every x1 … xn. p` opened to `p` with its variables, for
  /// one-step instantiation (`lemma_at`).
  pub(crate) open: BTreeMap<&'static str, (Vec<Term>, Thm)>,
  /// Whether arithmetic is built: closed arithmetic can be evaluated.
  pub(crate) ready: bool,
  /// `+` associative-commutative normalisation.
  pub(crate) ac: Vec<crate::rewrite::Rule>,
  /// `ac` with `*` distributing and associating (no numerals).
  pub(crate) ring: Vec<crate::rewrite::Rule>,
  /// `ring` with the numeral constructors unfolded.
  pub(crate) bits: Vec<crate::rewrite::Rule>,
}

impl Nums {
  pub fn thm(&self, name: &str) -> &Thm {
    &self.thms[name]
  }
}

/// The right side of an equation theorem.
pub(crate) fn rhs(th: &Thm) -> Term {
  th.concl().dest_eq().expect("equation").1.clone()
}

/// Head and arguments of an application.
pub(crate) fn strip(t: &Term) -> (&Term, Vec<&Term>) {
  let mut args = Vec::new();
  let mut head = t;
  while let Some((f, x)) = head.dest_comb() {
    args.push(x);
    head = f;
  }
  args.reverse();
  (head, args)
}

impl Logic {
  /// The number theory, once `add_numbers` has built it.
  pub fn nums(&self) -> Option<&Nums> {
    self.nums.as_deref()
  }

  /// `⊢ t = t'` with every beta redex in `t` contracted.
  pub fn beta_norm(&self, t: &Term) -> R<Thm> {
    let thy = &self.thy;
    match t.view() {
      View::Comb(f, x) => {
        let th = thy.mk_comb(&self.beta_norm(f)?, &self.beta_norm(x)?)?;
        let r = rhs(&th);
        let (g, _) = r.dest_comb().expect("application");
        if matches!(g.view(), View::Abs(..)) {
          let b = thy.beta(&r)?;
          let n = self.beta_norm(&rhs(&b))?;
          Ok(thy.trans(&thy.trans(&th, &b)?, &n)?)
        } else {
          Ok(th)
        }
      },
      View::Abs(h, ty) => {
        let v = self.fresh(if h.is_empty() { "x" } else { h }, ty, &[t])?;
        let View::Free(name, _) = v.view() else {
          unreachable!("fresh gives a variable")
        };
        let (v, body) = t.dest_abs(name).expect("abstraction")?;
        Ok(thy.abs(&v, &self.beta_norm(&body)?)?)
      },
      _ => Ok(thy.refl(t)?),
    }
  }

  /// `⊢ c = rhs` at the type instance of `c`.
  pub(crate) fn inst_def(&self, def: &Thm, c: &Term) -> R<Thm> {
    let (c0, _) = def.concl().dest_eq().expect("definition");
    let mut theta = BTreeMap::new();
    if !match_type(c0.ty(), c.ty(), &mut theta) {
      return Err(LogicError::Shape("inst_def: not an instance"));
    }
    let theta: Vec<(&str, Type)> = theta.iter().map(|(k, v)| (k.as_str(), v.clone())).collect();
    Ok(self.thy.inst_type(&theta, def)?)
  }

  /// `⊢ c a1 … an = body[a1 … an]` for a definition `⊢ c = \x1 … xn. body`.
  pub(crate) fn unfold_def(&self, def: &Thm, c: &Term, args: &[Term]) -> R<Thm> {
    let mut th = self.inst_def(def, c)?;
    for a in args {
      th = self.beta_rhs(&self.ap_thm(&th, a)?)?;
    }
    Ok(th)
  }

  /// Prove `goal` from the conclusions of `ths` with the automation, then
  /// discharge them: the result's hypotheses are those of `ths`.
  pub(crate) fn by(&self, ths: &[&Thm], goal: &Term) -> R<Thm> {
    let prem: Vec<Term> = ths.iter().map(|t| t.concl().clone()).collect();
    let Some(mut th) = self.prove_logic(&prem, goal)? else {
      if std::env::var_os("CANON_DEBUG").is_some() {
        eprintln!("by: no proof of {}", self.print(goal));
      }
      return Err(LogicError::Shape("num: a proof step failed"));
    };
    for p in ths {
      th = self.prove_hyp(p, &th)?;
    }
    Ok(th)
  }

  /// From `Γ ⊢ P zero` and `Δ ⊢ every n. P n => P (suc n)` (P given as the
  /// body over `n`), prove `Γ ∪ Δ ⊢ every n. P n`.
  pub(crate) fn induct(&self, n: &Term, body: &Term, base: &Thm, step: &Thm) -> R<Thm> {
    let nums = self
      .nums
      .as_deref()
      .ok_or(LogicError::Shape("induct: no numbers"))?;
    let lam = Term::abs(n, body)?;
    let ind = self.spec(&lam, nums.thm("induction"))?;
    let norm = self.beta_norm(ind.concl())?;
    let ind = self.thy.eq_mp(&norm, &ind)?; // ⊢ (P 0 and every n. P n => P (suc n)) => every n. P n
    self.mp(&ind, &self.conj(base, step)?)
  }

  /// Build `num`, `zero`, `suc`, induction and primitive recursion.
  pub fn add_numbers(&mut self) -> R<()> {
    self.forget();
    if self.nums.is_some() {
      return Ok(());
    }
    let ind = Type::app("ind", Vec::new()).and_then(|t| {
      self.thy.new_type("ind", 0)?;
      Ok(t)
    })?;
    self
      .thy
      .new_constant("ind_suc", &Type::fun(ind.clone(), ind.clone())?)?;
    self.thy.new_constant("ind_zero", &ind)?;
    let infinity =
      self.parse("(every x : ind. every y : ind. ind_suc x = ind_suc y => x = y) and (every x : ind. not (ind_suc x = ind_zero))")?;
    let infinity = self.thy.new_postulate("INFINITY", &infinity)?;
    let a = Type::var("a");
    self
      .thy
      .new_constant("select", &Type::fun(Type::fun(a.clone(), Type::bool())?, a)?)?;
    let select_ax = self.parse("every P : 'a -> bool. every x : 'a. P x => P (select P)")?;
    let select_ax = self.thy.new_postulate("SELECT", &select_ax)?;

    let mut defs: BTreeMap<&'static str, Thm> = BTreeMap::new();
    let mut thms: BTreeMap<&'static str, Thm> = BTreeMap::new();
    let def = |l: &mut Logic, defs: &mut BTreeMap<&'static str, Thm>, name: &'static str, src: &str| -> R<Thm> {
      let rhs = l.parse(src)?;
      let th = l.thy.new_basic_definition(name, &rhs)?;
      defs.insert(name, th.clone());
      Ok(th)
    };

    // num ⊆ ind: the least set holding ind_zero, closed under ind_suc.
    let is_num = def(
      self,
      &mut defs,
      "is_num",
      "\\i : ind. every P : ind -> bool. P ind_zero and (every j : ind. P j => P (ind_suc j)) => P i",
    )?;
    let iz = self.parse("ind_zero")?;
    let is_num_c = self.parse("is_num")?;
    let witness = {
      let u = self.unfold_def(&is_num, &is_num_c, std::slice::from_ref(&iz))?; // is_num z = every P. ...
      self.thy.eq_mp(&self.sym(&u)?, &self.by(&[], &rhs(&u))?)?
    };
    let (th_a, th_p) = self
      .thy
      .new_basic_type_definition("num", "num_abs", "num_rep", &witness)?;
    let num = Type::app("num", Vec::new())?;
    let zero_def = def(self, &mut defs, "num_zero", "num_abs ind_zero")?;
    let suc_def = def(self, &mut defs, "num_suc", "\\n : num. num_abs (ind_suc (num_rep n))")?;
    let thy = &self.thy;
    let (absc, repc) = (self.konst("num_abs")?, self.konst("num_rep")?);
    let succ = self.konst("num_suc")?;
    let n = Term::free("n", num.clone())?;
    let rep_n = Term::comb(&repc, &n)?;
    // ⊢ is_num (rep n)
    let ar_n = thy.inst(&[(Term::free("a", num.clone())?, n.clone())], &th_a)?; // abs (rep n) = n
    let p_rep = thy.inst(&[(Term::free("r", ind.clone())?, rep_n.clone())], &th_p)?;
    let is_num_rep = self.generalize(&n, &thy.eq_mp(&self.sym(&p_rep)?, &self.ap_term(&repc, &ar_n)?)?)?;
    // ⊢ is_num i => rep (abs i) = i
    let i = Term::free("i", ind.clone())?;
    let p_i = thy.inst(&[(Term::free("r", ind.clone())?, i.clone())], &th_p)?;
    let rep_abs = {
      let h = thy.assume(&Term::comb(&is_num_c, &i)?)?;
      self.generalize(&i, &self.disch(h.concl(), &thy.eq_mp(&p_i, &h)?)?)?
    };
    let abs_rep = self.generalize(&n, &ar_n)?;
    // is_num closed under ind_suc: every i. is_num i => is_num (ind_suc i).
    let closed = {
      let isuc_i = Term::comb(&self.parse("ind_suc")?, &i)?;
      let ui = self.unfold_def(&is_num, &is_num_c, std::slice::from_ref(&i))?;
      let us = self.unfold_def(&is_num, &is_num_c, std::slice::from_ref(&isuc_i))?;
      let hi = thy.eq_mp(&ui, &thy.assume(ui.concl().dest_eq().unwrap().0)?)?; // every P. ... => P i
      let p = Term::free("P", Type::fun(ind.clone(), Type::bool())?)?;
      let ante = self.parse("(P : ind -> bool) ind_zero and (every j : ind. (P : ind -> bool) j => (P : ind -> bool) (ind_suc j))")?;
      let h = thy.assume(&ante)?;
      let p_i = self.mp(&self.spec(&p, &hi)?, &h)?; // P i
      let p_si = self.mp(&self.spec(&i, &self.conjunct2(&h)?)?, &p_i)?; // P (ind_suc i)
      let body = self.generalize(&p, &self.disch(&ante, &p_si)?)?;
      let th = thy.eq_mp(&self.sym(&us)?, &body)?;
      self.generalize(&i, &self.disch(&Term::comb(&is_num_c, &i)?, &th)?)?
    };
    // rep zero = ind_zero; rep (suc n) = ind_suc (rep n).
    let rep_zero = {
      let rz = self.mp(&self.spec(&iz, &rep_abs)?, &witness)?; // rep (abs z) = z
      thy.trans(&self.ap_term(&repc, &zero_def)?, &rz)?
    };
    let rep_suc = {
      let u = self.unfold_def(&suc_def, &succ, std::slice::from_ref(&n))?; // suc n = abs (ind_suc (rep n))
      let isuc_rep = rhs(&u).dest_comb().unwrap().1.clone();
      let ok = self.mp(&self.spec(&rep_n, &closed)?, &self.spec(&n, &is_num_rep)?)?;
      let ra = self.mp(&self.spec(&isuc_rep, &rep_abs)?, &ok)?;
      self.generalize(&n, &thy.trans(&self.ap_term(&repc, &u)?, &ra)?)?
    };
    let inf1 = self.conjunct1(&infinity)?;
    let inf2 = self.conjunct2(&infinity)?;
    thms.insert("rep_zero", rep_zero.clone());
    thms.insert("rep_suc", rep_suc.clone());
    // suc one-to-one; suc n is never zero (both lean on INFINITY).
    let suc_inj = {
      let m = Term::free("m", num.clone())?;
      let (sm, sn) = (Term::comb(&succ, &m)?, Term::comb(&succ, &n)?);
      let h = thy.assume(&Term::mk_eq(&sm, &sn)?)?;
      let rr = self.ap_term(&repc, &h)?; // rep (suc m) = rep (suc n)
      let ss = thy.trans(&thy.trans(&self.sym(&self.spec(&m, &rep_suc)?)?, &rr)?, &self.spec(&n, &rep_suc)?)?; // ind_suc (rep m) = ind_suc (rep n)
      let rep_m = Term::comb(&repc, &m)?;
      let eq = self.mp(&self.spec(&rep_n, &self.spec(&rep_m, &inf1)?)?, &ss)?; // rep m = rep n
      let aa = self.ap_term(&absc, &eq)?; // abs (rep m) = abs (rep n)
      let mn = thy.trans(&thy.trans(&self.sym(&self.spec(&m, &abs_rep)?)?, &aa)?, &self.spec(&n, &abs_rep)?)?;
      self.generalize(&m, &self.generalize(&n, &self.disch(h.concl(), &mn)?)?)?
    };
    let suc_nz = {
      let sn = Term::comb(&succ, &n)?;
      let zero = self.konst("num_zero")?;
      let h = thy.assume(&Term::mk_eq(&sn, &zero)?)?;
      let rr = self.ap_term(&repc, &h)?; // rep (suc n) = rep zero
      let sz = thy.trans(&thy.trans(&self.sym(&self.spec(&n, &rep_suc)?)?, &rr)?, &rep_zero)?; // ind_suc (rep n) = ind_zero
      let f = self.mp(&self.not_elim(&self.spec(&rep_n, &inf2)?)?, &sz)?;
      self.generalize(&n, &self.not_intro(&self.disch(h.concl(), &f)?)?)?
    };
    thms.insert("suc_inj", suc_inj);
    thms.insert("suc_nz", suc_nz);
    // Induction, through Q i = is_num i and P (abs i).
    let induction = {
      let pty = Type::fun(num.clone(), Type::bool())?;
      let p = Term::free("P", pty)?;
      let hyp = self.parse("(P : num -> bool) num_zero and (every n : num. (P : num -> bool) n => (P : num -> bool) (num_suc n))")?;
      let h = thy.assume(&hyp)?;
      let q = self.parse("\\i : ind. is_num i and (P : num -> bool) (num_abs i)")?;
      let un = self.unfold_def(&is_num, &is_num_c, std::slice::from_ref(&rep_n))?;
      let isn = thy.eq_mp(&un, &self.spec(&n, &is_num_rep)?)?; // every P. P z and ... => P (rep n)
      let at_q = self.spec(&q, &isn)?;
      let at_q = thy.eq_mp(&self.beta_norm(at_q.concl())?, &at_q)?;
      // Discharge Q's antecedent: Q z, and Q closed under ind_suc.
      let suc_abs = {
        // is_num i => suc (abs i) = abs (ind_suc i)
        let hi = thy.assume(&Term::comb(&is_num_c, &i)?)?;
        let ra = self.mp(&self.spec(&i, &rep_abs)?, &hi)?; // rep (abs i) = i
        let abs_i = Term::comb(&absc, &i)?;
        let u = self.unfold_def(&suc_def, &succ, std::slice::from_ref(&abs_i))?; // suc (abs i) = abs (ind_suc (rep (abs i)))
        let isuc = self.parse("ind_suc")?;
        let eq = thy.trans(&u, &self.ap_term(&absc, &self.ap_term(&isuc, &ra)?)?)?;
        self.generalize(&i, &self.disch(hi.concl(), &eq)?)?
      };
      // Q z: is_num z and P (abs z), from P zero and zero = abs z.
      let pz = thy.eq_mp(&self.ap_term(&p, &zero_def)?, &self.conjunct1(&h)?)?;
      let qz = self.conj(&witness, &pz)?;
      // Q j => Q (ind_suc j).
      let j = Term::free("j", ind.clone())?;
      let abs_j = Term::comb(&absc, &j)?;
      let k = self.conj_term(&Term::comb(&is_num_c, &j)?, &Term::comb(&p, &abs_j)?)?;
      let kh = thy.assume(&k)?;
      let isj = self.conjunct1(&kh)?;
      let ps = self.mp(&self.spec(&abs_j, &self.conjunct2(&h)?)?, &self.conjunct2(&kh)?)?; // P (suc (abs j))
      let sa = self.mp(&self.spec(&j, &suc_abs)?, &isj)?; // suc (abs j) = abs (ind_suc j)
      let pas = thy.eq_mp(&self.ap_term(&p, &sa)?, &ps)?; // P (abs (ind_suc j))
      let qs = self.conj(&self.mp(&self.spec(&j, &closed)?, &isj)?, &pas)?;
      let step = self.generalize(&j, &self.disch(&k, &qs)?)?;
      let q_rep = self.mp(&at_q, &self.conj(&qz, &step)?)?; // is_num (rep n) and P (abs (rep n))
      let pn = thy.eq_mp(&self.ap_term(&p, &ar_n)?, &self.conjunct2(&q_rep)?)?;
      let all = self.generalize(&n, &pn)?;
      self.generalize(&p, &self.disch(&hyp, &all)?)?
    };
    thms.insert("induction", induction);
    thms.insert("select", select_ax.clone());
    self.nums = Some(Box::new(Nums {
      ty: num,
      thms,
      defs,
      open: BTreeMap::new(),
      ready: false,
      ac: Vec::new(),
      ring: Vec::new(),
      bits: Vec::new(),
    }));
    self.add_recursion(&select_ax)?;
    self.add_arith()?;
    self.add_linear()?;
    self.forget();
    Ok(())
  }

  fn conj_term(&self, a: &Term, b: &Term) -> R<Term> {
    self.mk_binop("and", a, b)
  }

  /// `num_rec e f`: `num_rec e f zero = e`, `num_rec e f (suc n) = f (num_rec e f n) n`.
  /// The relation `num_rel e f` is the least one holding `(zero, e)` and
  /// closed under `(m, y) ↦ (suc m, f y m)`; it is functional (by induction),
  /// and `num_rec e f n` is `select` of its value at `n`.
  fn add_recursion(&mut self, select_ax: &Thm) -> R<()> {
    let rel_def = self.thy.new_basic_definition(
      "num_rel",
      &self.parse(
        "\\e : 'a. \\f : 'a -> num -> 'a. \\n : num. \\x : 'a. every Q : num -> 'a -> bool. \
         (Q num_zero e and (every m : num. every y : 'a. Q m y => Q (num_suc m) (f y m))) => Q n x",
      )?,
    )?;
    let rec_def = self.thy.new_basic_definition(
      "num_rec",
      &self.parse("\\e : 'a. \\f : 'a -> num -> 'a. \\n : num. select (num_rel e f n)")?,
    )?;
    let thy = &self.thy;
    let a = Type::var("a");
    let num = Type::app("num", Vec::new())?;
    let fty = Type::fun(a.clone(), Type::fun(num.clone(), a.clone())?)?;
    let (e, f) = (Term::free("e", a.clone())?, Term::free("f", fty)?);
    let relc = rel_def.concl().dest_eq().unwrap().0.clone();
    let recc = rec_def.concl().dest_eq().unwrap().0.clone();
    let (zero, succ) = (self.konst("num_zero")?, self.konst("num_suc")?);
    let nums = self.nums.as_deref().expect("built");
    let (suc_inj, suc_nz) = (nums.thm("suc_inj").clone(), nums.thm("suc_nz").clone());
    let var = |s: &str, ty: &Type| Term::free(s, ty.clone());
    let (n, m, k) = (var("n", &num)?, var("m", &num)?, var("k", &num)?);
    let (x, y, x2, z) = (var("x", &a)?, var("y", &a)?, var("x'", &a)?, var("z", &a)?);
    let rel_ef = Term::comb(&Term::comb(&relc, &e)?, &f)?;
    let rel = |n: &Term, x: &Term| -> R<Term> { Ok(Term::comb(&Term::comb(&rel_ef, n)?, x)?) };
    let unf = |n: &Term, x: &Term| self.unfold_def(&rel_def, &relc, &[e.clone(), f.clone(), n.clone(), x.clone()]);
    let suc = |t: &Term| -> R<Term> { Ok(Term::comb(&succ, t)?) };
    let app_f = |y: &Term, m: &Term| -> R<Term> { Ok(Term::comb(&Term::comb(&f, y)?, m)?) };
    // The closure hypothesis on Q, and its instance at a predicate `q`.
    let qty = Type::fun(num.clone(), Type::fun(a.clone(), Type::bool())?)?;
    let qv = var("Q", &qty)?;
    let fold = |th: &Thm, n: &Term, x: &Term| -> R<Thm> { Ok(thy.eq_mp(&self.sym(&unf(n, x)?)?, th)?) };
    let open = |th: &Thm, n: &Term, x: &Term, q: &Term| -> R<Thm> {
      // From ⊢ R n x, get ⊢ (closure on q) => q n x, beta-normal.
      let all = thy.eq_mp(&unf(n, x)?, th)?;
      let inst = self.spec(q, &all)?;
      Ok(thy.eq_mp(&self.beta_norm(inst.concl())?, &inst)?)
    };
    let closure_of = |q: &Term| -> R<Term> {
      let t = self.parse_with(
        "(Q num_zero e and (every m : num. every y : 'a. Q m y => Q (num_suc m) (f y m)))",
        &[("Q".into(), q.ty().clone()), ("e".into(), a.clone()), ("f".into(), f.ty().clone())],
      )?;
      let t = thy
        .inst(&[(qv.clone(), q.clone())], &thy.assume(&t)?)?
        .concl()
        .clone();
      Ok(rhs(&self.beta_norm(&t)?))
    };
    // (a) R zero e.
    let rel_zero = {
      let h = thy.assume(&closure_of(&qv)?)?;
      let body = self.generalize(&qv, &self.disch(h.concl(), &self.conjunct1(&h)?)?)?;
      fold(&body, &zero, &e)?
    };
    // (b) R m y => R (suc m) (f y m).
    let rel_suc = {
      let rmy = thy.assume(&rel(&m, &y)?)?;
      let h = thy.assume(&closure_of(&qv)?)?;
      let qmy = self.mp(&open(&rmy, &m, &y, &qv)?, &h)?;
      let step = self.spec(&y, &self.spec(&m, &self.conjunct2(&h)?)?)?;
      let qs = self.mp(&step, &qmy)?;
      let body = self.generalize(&qv, &self.disch(h.concl(), &qs)?)?;
      let th = fold(&body, &suc(&m)?, &app_f(&y, &m)?)?;
      self.generalize(&m, &self.generalize(&y, &self.disch(rmy.concl(), &th)?)?)?
    };
    let rel_suc_at = |m: &Term, y: &Term, th: &Thm| -> R<Thm> { self.mp(&self.spec(y, &self.spec(m, &rel_suc)?)?, th) };
    // (c) R zero x => x = e, through Q0 m y = (m = zero => y = e).
    let inv_zero = {
      let q0 = Term::abs(
        &m,
        &Term::abs(&y, &self.mk_binop("imp", &Term::mk_eq(&m, &zero)?, &Term::mk_eq(&y, &e)?)?)?,
      )?;
      let hx = thy.assume(&rel(&zero, &x)?)?;
      let o = open(&hx, &zero, &x, &q0)?;
      let ante = Self::dest_imp(o.concl()).unwrap().0.clone();
      // zero = zero => e = e, and (m = zero => y = e) => (suc m = zero => f y m = e).
      let first = self.disch(&Term::mk_eq(&zero, &zero)?, &thy.refl(&e)?)?;
      let second = {
        let h1 = Term::mk_eq(&m, &zero)?;
        let h2 = Term::mk_eq(&suc(&m)?, &zero)?;
        let fls = self.mp(&self.not_elim(&self.spec(&m, &suc_nz)?)?, &thy.assume(&h2)?)?;
        let goal = Term::mk_eq(&app_f(&y, &m)?, &e)?;
        let inner = self.disch(&h2, &self.contr(&goal, &fls)?)?;
        self.generalize(
          &m,
          &self.generalize(&y, &self.disch(&self.mk_binop("imp", &h1, &Term::mk_eq(&y, &e)?)?, &inner)?)?,
        )?
      };
      let both = self.conj(&first, &second)?;
      if both.concl() != &ante {
        return Err(LogicError::Shape("num_rec: inversion at zero"));
      }
      let xe = self.mp(&self.mp(&o, &both)?, &thy.refl(&zero)?)?;
      self.generalize(&x, &self.disch(hx.concl(), &xe)?)?
    };
    // (d) R (suc n) x => some z. R n z and x = f z n, through
    // Q1 m y = R m y and (every k. m = suc k => some z. R k z and y = f z k).
    let ex_body = |k: &Term, y: &Term| -> R<Term> {
      let inner = self.mk_binop("and", &rel(k, &z)?, &Term::mk_eq(y, &app_f(&z, k)?)?)?;
      Ok(Term::comb(
        &Term::constant("exists", Type::fun(Type::fun(a.clone(), Type::bool())?, Type::bool())?)?,
        &Term::abs(&z, &inner)?,
      )?)
    };
    let inv_suc = {
      let tail = |m: &Term, y: &Term| -> R<Term> {
        let imp = self.mk_binop("imp", &Term::mk_eq(m, &suc(&k)?)?, &ex_body(&k, y)?)?;
        Ok(Term::comb(
          &Term::constant("forall", Type::fun(Type::fun(num.clone(), Type::bool())?, Type::bool())?)?,
          &Term::abs(&k, &imp)?,
        )?)
      };
      let q1 = Term::abs(&m, &Term::abs(&y, &self.mk_binop("and", &rel(&m, &y)?, &tail(&m, &y)?)?)?)?;
      let sn = suc(&n)?;
      let hx = thy.assume(&rel(&sn, &x)?)?;
      let o = open(&hx, &sn, &x, &q1)?;
      // Q1 zero e.
      let t0 = {
        let h = thy.assume(&Term::mk_eq(&zero, &suc(&k)?)?)?;
        let fls = self.mp(&self.not_elim(&self.spec(&k, &suc_nz)?)?, &self.sym(&h)?)?;
        self.generalize(&k, &self.disch(h.concl(), &self.contr(&ex_body(&k, &e)?, &fls)?)?)?
      };
      let q0 = self.conj(&rel_zero, &t0)?;
      // Q1 m y => Q1 (suc m) (f y m).
      let qstep = {
        let hq = thy.assume(&self.mk_binop("and", &rel(&m, &y)?, &tail(&m, &y)?)?)?;
        let rmy = self.conjunct1(&hq)?;
        let r_next = rel_suc_at(&m, &y, &rmy)?;
        let fym = app_f(&y, &m)?;
        let hk = thy.assume(&Term::mk_eq(&suc(&m)?, &suc(&k)?)?)?;
        let mk = self.mp(&self.spec(&k, &self.spec(&m, &suc_inj)?)?, &hk)?; // m = k
        let rky = thy.eq_mp(&self.ap_thm(&self.ap_term(&rel_ef, &mk)?, &y)?, &rmy)?; // R k y
        let fe = self.ap_term(&Term::comb(&f, &y)?, &mk)?; // f y m = f y k
        let wit = self.conj(&rky, &fe)?;
        let ex = self.exists(&ex_body(&k, &fym)?, &y, &wit)?;
        let t = self.generalize(&k, &self.disch(hk.concl(), &ex)?)?;
        let q = self.conj(&r_next, &t)?;
        self.generalize(&m, &self.generalize(&y, &self.disch(hq.concl(), &q)?)?)?
      };
      let got = self.mp(&o, &self.conj(&q0, &qstep)?)?; // Q1 (suc n) x
      let ex = self.mp(&self.spec(&n, &self.conjunct2(&got)?)?, &thy.refl(&sn)?)?;
      self.generalize(&n, &self.generalize(&x, &self.disch(hx.concl(), &ex)?)?)?
    };
    // Register the definitions so `induct` can run, then (e) uniqueness and
    // (f) existence by induction.
    let nums = self.nums.as_deref().expect("built");
    let induction = nums.thm("induction").clone();
    let induct = |body: &Term, base: &Thm, step: &Thm| -> R<Thm> {
      let lam = Term::abs(&n, body)?;
      let ind = self.spec(&lam, &induction)?;
      let ind = thy.eq_mp(&self.beta_norm(ind.concl())?, &ind)?;
      self.mp(&ind, &self.conj(base, step)?)
    };
    let uniq_at = |n: &Term| -> R<Term> {
      let t = self.mk_binop("imp", &rel(n, &x)?, &self.mk_binop("imp", &rel(n, &x2)?, &Term::mk_eq(&x, &x2)?)?)?;
      let forall = |v: &Term, b: &Term| -> R<Term> {
        Ok(Term::comb(
          &Term::constant("forall", Type::fun(Type::fun(v.ty().clone(), Type::bool())?, Type::bool())?)?,
          &Term::abs(v, b)?,
        )?)
      };
      forall(&x, &forall(&x2, &t)?)
    };
    let unique = {
      let base = {
        let (h1, h2) = (thy.assume(&rel(&zero, &x)?)?, thy.assume(&rel(&zero, &x2)?)?);
        let a1 = self.mp(&self.spec(&x, &inv_zero)?, &h1)?;
        let a2 = self.mp(&self.spec(&x2, &inv_zero)?, &h2)?;
        let eq = thy.trans(&a1, &self.sym(&a2)?)?;
        self.generalize(&x, &self.generalize(&x2, &self.disch(h1.concl(), &self.disch(h2.concl(), &eq)?)?)?)?
      };
      let step = {
        let ih = thy.assume(&uniq_at(&n)?)?;
        let sn = suc(&n)?;
        let (h1, h2) = (thy.assume(&rel(&sn, &x)?)?, thy.assume(&rel(&sn, &x2)?)?);
        let e1 = self.mp(&self.spec(&x, &self.spec(&n, &inv_suc)?)?, &h1)?;
        let e2 = self.mp(&self.spec(&x2, &self.spec(&n, &inv_suc)?)?, &h2)?;
        let z2 = var("z'", &a)?;
        let (w1, w2) = (
          self.mk_binop("and", &rel(&n, &z)?, &Term::mk_eq(&x, &app_f(&z, &n)?)?)?,
          self.mk_binop("and", &rel(&n, &z2)?, &Term::mk_eq(&x2, &app_f(&z2, &n)?)?)?,
        );
        let (c1, c2) = (thy.assume(&w1)?, thy.assume(&w2)?);
        let zz = self.mp(
          &self.mp(&self.spec(&z2, &self.spec(&z, &ih)?)?, &self.conjunct1(&c1)?)?,
          &self.conjunct1(&c2)?,
        )?;
        let fz = self.ap_thm(&self.ap_term(&f, &zz)?, &n)?; // f z n = f z' n
        let eq = thy.trans(&thy.trans(&self.conjunct2(&c1)?, &fz)?, &self.sym(&self.conjunct2(&c2)?)?)?;
        let eq = self.choose(&z2, &e2, &eq)?;
        let eq = self.choose(&z, &e1, &eq)?;
        let all = self.generalize(&x, &self.generalize(&x2, &self.disch(h1.concl(), &self.disch(h2.concl(), &eq)?)?)?)?;
        self.generalize(&n, &self.disch(ih.concl(), &all)?)?
      };
      induct(&uniq_at(&n)?, &base, &step)?
    };
    let ex_at = |n: &Term| -> R<Term> {
      Ok(Term::comb(
        &Term::constant("exists", Type::fun(Type::fun(a.clone(), Type::bool())?, Type::bool())?)?,
        &Term::abs(&x, &rel(n, &x)?)?,
      )?)
    };
    let exists = {
      let base = self.exists(&ex_at(&zero)?, &e, &rel_zero)?;
      let step = {
        let ih = thy.assume(&ex_at(&n)?)?;
        let rnx = thy.assume(&rel(&n, &x)?)?;
        let next = rel_suc_at(&n, &x, &rnx)?;
        let ex = self.exists(&ex_at(&suc(&n)?)?, &app_f(&x, &n)?, &next)?;
        let ex = self.choose(&x, &ih, &ex)?;
        self.generalize(&n, &self.disch(ih.concl(), &ex)?)?
      };
      induct(&ex_at(&n)?, &base, &step)?
    };
    // (g) R n (num_rec e f n), by SELECT.
    let rec_at = |n: &Term| -> R<Term> { Ok(Term::comb(&Term::comb(&Term::comb(&recc, &e)?, &f)?, n)?) };
    let rel_rec = {
      let p = Term::comb(&rel_ef, &n)?;
      let sel = thy.inst_type(&[("a", a.clone())], select_ax)?;
      let ex = self.spec(&n, &exists)?;
      let hx = thy.assume(&rel(&n, &x)?)?;
      let got = self.mp(&self.spec(&x, &self.spec(&p, &sel)?)?, &hx)?; // R n (select (R n))
      let got = self.choose(&x, &ex, &got)?;
      let unr = self.unfold_def(&rec_def, &recc, &[e.clone(), f.clone(), n.clone()])?; // rec n = select (R n)
      let eq = self.ap_term(&p, &self.sym(&unr)?)?;
      self.generalize(&n, &thy.eq_mp(&eq, &got)?)?
    };
    let uniq = |n: &Term, a: &Term, b: &Term, ha: &Thm, hb: &Thm| -> R<Thm> {
      self.mp(&self.mp(&self.spec(b, &self.spec(a, &self.spec(n, &unique)?)?)?, ha)?, hb)
    };
    let rec_zero = {
      let rz = self.spec(&zero, &rel_rec)?;
      uniq(&zero, &rec_at(&zero)?, &e, &rz, &rel_zero)?
    };
    let rec_suc = {
      let sn = suc(&n)?;
      let rn = self.spec(&n, &rel_rec)?;
      let next = rel_suc_at(&n, &rec_at(&n)?, &rn)?;
      let rs = self.spec(&sn, &rel_rec)?;
      self.generalize(&n, &uniq(&sn, &rec_at(&sn)?, &app_f(&rec_at(&n)?, &n)?, &rs, &next)?)?
    };
    let nums = self.nums.as_deref_mut().expect("built");
    nums.defs.insert("num_rel", rel_def);
    nums.defs.insert("num_rec", rec_def);
    nums.thms.insert("rec_zero", rec_zero);
    nums.thms.insert("rec_suc", rec_suc);
    Ok(())
  }
}
