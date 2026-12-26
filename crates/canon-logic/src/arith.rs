//! Arithmetic on `num`: `+` and `*` by primitive recursion, `<=` and `<` by
//! witness, binary numerals (`num_bit0 n = n + n`, `num_bit1 n = suc (n + n)`),
//! and kernel-checked evaluation and comparison of closed arithmetic.
//!
//! Every law is proved by induction plus rewriting; evaluation rewrites with
//! the bit-level laws (steps grow with the number of digits); a comparison is
//! decided by computing a witness (`a <= b`: `b = a + d`) or refuting through
//! `n ≠ n + suc k`.

use crate::num::{rhs, strip};
use crate::rewrite::Rule;
use crate::schema::Question;
use crate::{Logic, LogicError, R};
use canon_kernel::{KernelError, Term, Thm, Type, View};
use canon_syntax::Assoc;
use num_bigint::BigUint;
use num_traits::One;

/// Definitions, in order (each may use the ones before it).
const DEFS: [(&str, &str); 7] = [
  ("num_add", "\\m : num. \\n : num. num_rec m (\\y : num. \\k : num. num_suc y) n"),
  ("num_mul", "\\m : num. \\n : num. num_rec num_zero (\\y : num. \\k : num. num_add y m) n"),
  ("num_le", "\\m : num. \\n : num. some d : num. n = num_add m d"),
  ("num_lt", "\\m : num. \\n : num. num_le (num_suc m) n"),
  ("num_bit0", "\\n : num. num_add n n"),
  ("num_bit1", "\\n : num. num_suc (num_add n n)"),
  // The number conditional, by choice: the `z` that is `x` when `b` and `y` otherwise.
  (
    "num_cond",
    "\\b : bool. \\x : num. \\y : num. select (\\z : num. (b => z = x) and (not b => z = y))",
  ),
];

/// What was found of the comparisons in a problem.
#[derive(Default)]
pub(crate) struct Numeric {
  settled: Vec<Settled>,
}

struct Settled {
  facts: Vec<Thm>,
  atoms: Vec<Term>,
  goal: Option<Term>,
  lemmas: Vec<Thm>,
}

impl Logic {
  pub(crate) fn num_ty() -> R<Type> {
    static NUM: std::sync::OnceLock<Type> = std::sync::OnceLock::new();
    match NUM.get() {
      Some(ty) => Ok(ty.clone()),
      None => {
        let ty = Type::app("num", Vec::new())?;
        Ok(NUM.get_or_init(|| ty).clone())
      },
    }
  }

  pub(crate) fn num_def(&self, name: &str) -> R<Thm> {
    self
      .nums
      .as_deref()
      .and_then(|n| n.defs.get(name))
      .cloned()
      .ok_or(LogicError::Shape("arith: numbers not built"))
  }

  /// A term over the number variables m, n, p, k, d.
  pub(crate) fn nt(&self, src: &str) -> R<Term> {
    let num = Self::num_ty()?;
    let frees: Vec<(String, Type)> = ["m", "n", "p", "k", "d", "a", "b", "c", "x"]
      .iter()
      .map(|v| (v.to_string(), num.clone()))
      .collect();
    self.parse_with(src, &frees)
  }

  pub(crate) fn nvar(name: &str) -> R<Term> {
    Ok(Term::free(name, Self::num_ty()?)?)
  }

  /// `body[t/v]`.
  pub(crate) fn subst(&self, body: &Term, v: &Term, t: &Term) -> R<Term> {
    Ok(rhs(&self.thy.beta(&Term::comb(&Term::abs(v, body)?, t)?)?))
  }

  /// `⊢ every n. body` for an equation `body`, by induction on `n`: each case
  /// by rewriting with `rules` (the step also with the hypothesis).
  fn ind_rw(&self, n: &Term, body: &Term, rules: &[Rule]) -> R<Thm> {
    let zero = self.konst("num_zero")?;
    let base = self.rewrite_eq(rules, &self.subst(body, n, &zero)?)?;
    let ih = self.thy.assume(body)?;
    let mut with = rules.to_vec();
    with.push(self.rule(&ih, false)?);
    let sn = Term::comb(&self.konst("num_suc")?, n)?;
    let step = self.rewrite_eq(&with, &self.subst(body, n, &sn)?)?;
    let step = self.generalize(n, &self.disch(body, &step)?)?;
    self.induct(n, body, &base, &step)
  }

  /// For `c = \m n. num_rec E F n`: `⊢ every m. c m zero = E` and
  /// `⊢ every m n. c m (suc n) = F (c m n) n`, beta-reduced.
  fn rec_eqs(&self, name: &str) -> R<(Thm, Thm)> {
    let thy = &self.thy;
    let def = self.num_def(name)?;
    let c = self.parse(name)?;
    let (m, n) = (Self::nvar("m")?, Self::nvar("n")?);
    let (zero, succ) = (self.konst("num_zero")?, self.konst("num_suc")?);
    let num = Self::num_ty()?;
    let fty = Type::fun(num.clone(), Type::fun(num.clone(), num.clone())?)?;
    let un = self.unfold_def(&def, &c, &[m.clone(), n.clone()])?; // c m n = num_rec E F n
    let rec_mn = rhs(&un);
    let (rec_ef, _) = rec_mn.dest_comb().expect("application");
    let (rec_e, f_t) = rec_ef.dest_comb().expect("application");
    let (_, e_t) = rec_e.dest_comb().expect("application");
    let nums = self.nums.as_deref().expect("built");
    let inst = |th: &Thm| -> R<Thm> {
      let th = thy.inst_type(&[("a", num.clone())], th)?;
      Ok(thy.inst(
        &[(Term::free("e", num.clone())?, e_t.clone()), (Term::free("f", fty.clone())?, f_t.clone())],
        &th,
      )?)
    };
    let (rz, rs) = (inst(nums.thm("rec_zero"))?, inst(nums.thm("rec_suc"))?);
    let u0 = self.unfold_def(&def, &c, &[m.clone(), zero])?;
    let eq0 = self.generalize(&m, &thy.trans(&u0, &rz)?)?;
    let sn = Term::comb(&succ, &n)?;
    let us = self.unfold_def(&def, &c, &[m.clone(), sn])?;
    let step = thy.trans(&us, &self.spec(&n, &rs)?)?;
    let step = thy.trans(&step, &self.beta_norm(&rhs(&step))?)?;
    let fold = self.rule(&self.sym(&un)?, false)?;
    let step = thy.trans(&step, &self.rewrite(&[fold], &rhs(&step))?)?;
    Ok((eq0, self.generalize(&m, &self.generalize(&n, &step)?)?))
  }

  pub(crate) fn add_arith(&mut self) -> R<()> {
    for (name, src) in DEFS {
      let rhs = self.parse(src)?;
      let th = self.thy.new_basic_definition(name, &rhs)?;
      self
        .nums
        .as_deref_mut()
        .expect("built")
        .defs
        .insert(name, th);
    }
    for (sym, c, prec, assoc) in [
      ("+", "num_add", 65, Assoc::Left),
      ("-", canon_syntax::MINUS, 65, Assoc::Left),
      ("*", "num_mul", 70, Assoc::Left),
      ("<", "num_lt", 40, Assoc::None),
      ("<=", "num_le", 40, Assoc::None),
    ] {
      self.nota.infix.push((sym.into(), c.into(), prec, assoc));
    }
    let thy = &self.thy;
    let (m, n, p, k) = (Self::nvar("m")?, Self::nvar("n")?, Self::nvar("p")?, Self::nvar("k")?);
    let r = |th: &Thm| self.rule(th, false);
    let ro = |th: &Thm| self.rule(th, true);
    let all = |vs: &[&Term], th: Thm| -> R<Thm> {
      let mut th = th;
      for v in vs.iter().rev() {
        th = self.generalize(v, &th)?;
      }
      Ok(th)
    };
    let ind = |v: &Term, src: &str, rules: &[Rule]| -> R<Thm> { self.ind_rw(v, &self.nt(src)?, rules) };

    // Addition.
    let (add_zero, add_suc) = self.rec_eqs("num_add")?;
    let base = [r(&add_zero)?, r(&add_suc)?];
    let add_0_left = ind(&n, "num_add num_zero n = n", &base)?;
    let add_suc_left = all(&[&m], ind(&n, "num_add (num_suc m) n = num_suc (num_add m n)", &base)?)?;
    let mut suc_rules = base.to_vec();
    suc_rules.extend([r(&add_0_left)?, r(&add_suc_left)?]);
    let add_comm = all(&[&m], ind(&n, "num_add m n = num_add n m", &suc_rules)?)?;
    let add_assoc = all(&[&m, &n], ind(&p, "num_add (num_add m n) p = num_add m (num_add n p)", &base)?)?;
    let add_lcomm = {
      let at = |th: &Thm, a: &Term, b: &Term| -> R<Thm> { self.spec(b, &self.spec(a, th)?) };
      let at3 = |th: &Thm, a: &Term, b: &Term, c: &Term| -> R<Thm> { self.spec(c, &at(th, a, b)?) };
      let addc = self.konst("num_add")?;
      let t1 = self.sym(&at3(&add_assoc, &m, &n, &p)?)?; // m + (n + p) = (m + n) + p
      let t2 = self.ap_thm(&self.ap_term(&addc, &at(&add_comm, &m, &n)?)?, &p)?; // (m + n) + p = (n + m) + p
      let t3 = at3(&add_assoc, &n, &m, &p)?; // (n + m) + p = n + (m + p)
      all(&[&m, &n, &p], thy.trans(&thy.trans(&t1, &t2)?, &t3)?)?
    };
    let mut add_ac = suc_rules.clone();
    add_ac.extend([r(&add_assoc)?, ro(&add_comm)?, ro(&add_lcomm)?]);

    // Multiplication.
    let (mul_zero, mul_suc) = self.rec_eqs("num_mul")?;
    let mut mul_rules = add_ac.clone();
    mul_rules.extend([r(&mul_zero)?, r(&mul_suc)?]);
    let mul_0_left = ind(&n, "num_mul num_zero n = num_zero", &mul_rules)?;
    let mul_suc_left = all(&[&m], ind(&n, "num_mul (num_suc m) n = num_add (num_mul m n) n", &mul_rules)?)?;
    let mut mul2 = mul_rules.clone();
    mul2.extend([r(&mul_0_left)?, r(&mul_suc_left)?]);
    let mul_comm = all(&[&m], ind(&n, "num_mul m n = num_mul n m", &mul2)?)?;
    let left_distrib = all(
      &[&m, &n],
      ind(&p, "num_mul m (num_add n p) = num_add (num_mul m n) (num_mul m p)", &mul_rules)?,
    )?;
    let right_distrib = all(
      &[&m, &n],
      ind(&p, "num_mul (num_add m n) p = num_add (num_mul m p) (num_mul n p)", &mul_rules)?,
    )?;
    let mut assoc_rules = mul_rules.clone();
    assoc_rules.push(r(&left_distrib)?);
    let mul_assoc = all(&[&m, &n], ind(&p, "num_mul (num_mul m n) p = num_mul m (num_mul n p)", &assoc_rules)?)?;
    let mut ring = mul2.clone();
    ring.extend([r(&left_distrib)?, r(&right_distrib)?, r(&mul_assoc)?]);

    // Binary numerals.
    let (b0_def, b1_def) = (self.num_def("num_bit0")?, self.num_def("num_bit1")?);
    let b0 = self.konst("num_bit0")?;
    let b1 = self.konst("num_bit1")?;
    let unfold_bit = |c: &Term, def: &Thm| -> R<Thm> { all(&[&n], self.unfold_def(def, c, std::slice::from_ref(&n))?) };
    let (b0_eq, b1_eq) = (unfold_bit(&b0, &b0_def)?, unfold_bit(&b1, &b1_def)?);
    let mut bit_rules = mul2.clone();
    bit_rules.extend([r(&right_distrib)?, r(&b0_eq)?, r(&b1_eq)?]);
    let law = |vs: &[&Term], src: &str| -> R<Thm> { all(vs, self.rewrite_eq(&bit_rules, &self.nt(src)?)?) };
    let laws = [
      ("suc_zero", law(&[], "num_suc num_zero = num_bit1 num_zero")?),
      ("suc_bit0", law(&[&n], "num_suc (num_bit0 n) = num_bit1 n")?),
      ("suc_bit1", law(&[&n], "num_suc (num_bit1 n) = num_bit0 (num_suc n)")?),
      ("bit0_zero", law(&[], "num_bit0 num_zero = num_zero")?),
      ("add_bit00", law(&[&m, &n], "num_add (num_bit0 m) (num_bit0 n) = num_bit0 (num_add m n)")?),
      ("add_bit01", law(&[&m, &n], "num_add (num_bit0 m) (num_bit1 n) = num_bit1 (num_add m n)")?),
      ("add_bit10", law(&[&m, &n], "num_add (num_bit1 m) (num_bit0 n) = num_bit1 (num_add m n)")?),
      (
        "add_bit11",
        law(&[&m, &n], "num_add (num_bit1 m) (num_bit1 n) = num_bit0 (num_suc (num_add m n))")?,
      ),
      ("mul_bit0", law(&[&m, &n], "num_mul (num_bit0 m) n = num_bit0 (num_mul m n)")?),
      ("mul_bit1", law(&[&m, &n], "num_mul (num_bit1 m) n = num_add (num_bit0 (num_mul m n)) n")?),
    ];

    // n ≠ n + suc k, by induction on n.
    let (zero, succ) = (self.konst("num_zero")?, self.konst("num_suc")?);
    let nums = self.nums.as_deref().expect("built");
    let (suc_inj, suc_nz) = (nums.thm("suc_inj").clone(), nums.thm("suc_nz").clone());
    let no_wrap = {
      let goal = |n: &Term| -> R<Term> { self.subst(&self.nt("not (n = num_add n (num_suc k))")?, &Self::nvar("n")?, n) };
      let base = {
        let h = thy.assume(&self.subst(&self.nt("n = num_add n (num_suc k)")?, &n, &zero)?)?; // 0 = 0 + suc k
        let rw = self.rewrite(&add_ac, &rhs(&h))?; // 0 + suc k = suc k
        let z = thy.trans(&h, &rw)?;
        let fls = self.mp(&self.not_elim(&self.spec(&k, &suc_nz)?)?, &self.sym(&z)?)?;
        self.generalize(&k, &self.not_intro(&self.disch(h.concl(), &fls)?)?)?
      };
      let step = {
        let ih_t = self.generalize_term(&k, &goal(&n)?)?;
        let ih = thy.assume(&ih_t)?;
        let sn = Term::comb(&succ, &n)?;
        let h = thy.assume(&self.subst(&self.nt("n = num_add n (num_suc k)")?, &n, &sn)?)?; // suc n = suc n + suc k
        let rw = self.rewrite(&add_ac, &rhs(&h))?; // suc n + suc k = suc (suc (n + k))
        let ss = thy.trans(&h, &rw)?;
        let (_, inner) = rhs(&ss)
          .dest_comb()
          .map(|(a, b)| (a.clone(), b.clone()))
          .expect("suc application");
        let eq = self.mp(&self.spec(&inner, &self.spec(&n, &suc_inj)?)?, &ss)?; // n = suc (n + k)
        let back = self.rewrite(&add_ac, &self.nt("num_add n (num_suc k)")?)?; // n + suc k = suc (n + k)
        let eq = thy.trans(&eq, &self.sym(&back)?)?; // n = n + suc k
        let fls = self.mp(&self.not_elim(&self.spec(&k, &ih)?)?, &eq)?;
        let th = self.generalize(&k, &self.not_intro(&self.disch(h.concl(), &fls)?)?)?;
        self.generalize(&n, &self.disch(&ih_t, &th)?)?
      };
      let body = self.generalize_term(&k, &goal(&n)?)?;
      self.induct(&n, &body, &base, &step)?
    };
    // not ((n + suc k) <= n).
    let le_wrap = {
      let le_def = self.num_def("num_le")?;
      let lec = self.konst("num_le")?;
      let lhs_t = self.nt("num_add n (num_suc k)")?;
      let u = self.unfold_def(&le_def, &lec, &[lhs_t.clone(), n.clone()])?; // (n + suc k <= n) = some d. n = (n + suc k) + d
      let h = thy.assume(u.concl().dest_eq().unwrap().0)?;
      let ex = thy.eq_mp(&u, &h)?;
      let d = Self::nvar("d")?;
      let hd = thy.assume(&self.nt("n = num_add (num_add n (num_suc k)) d")?)?;
      let moved = self.rewrite_eq(
        &add_ac,
        &self.nt("num_add (num_add n (num_suc k)) d = num_add n (num_suc (num_add k d))")?,
      )?;
      let eq = thy.trans(&hd, &moved)?;
      let kd = self.nt("num_add k d")?;
      let fls = self.mp(&self.not_elim(&self.spec(&kd, &self.spec(&n, &no_wrap)?)?)?, &eq)?;
      let fls = self.choose(&d, &ex, &fls)?;
      all(&[&n, &k], self.not_intro(&self.disch(h.concl(), &fls)?)?)?
    };

    // `num_cond T m n = m` and `num_cond F m n = n`, from SELECT.
    let cond_laws = {
      let (mt, nt) = (Self::nvar("m")?, Self::nvar("n")?);
      let cond = self.konst("num_cond")?;
      let sel = self
        .thy
        .inst_type(&[("a", Self::num_ty()?)], self.nums.as_deref().expect("built").thm("select"))?;
      let mut out = Vec::new();
      for (b, pick) in [("T", &mt), ("F", &nt)] {
        let lam_src = format!("\\z : num. ({b} => z = m) and (not {b} => z = n)");
        let lam = self.nt(&lam_src)?;
        let inst = self.spec(pick, &self.spec(&lam, &sel)?)?; // P pick => P (select P), beta-redexes inside
        let inst = thy.eq_mp(&self.beta_norm(inst.concl())?, &inst)?;
        let (tt, ff) = (self.konst("T")?, self.konst("F")?);
        let not_f = self.not_intro(&self.disch(&ff, &thy.assume(&ff)?)?)?;
        let (mn, nm) = (Term::mk_eq(&mt, &nt)?, Term::mk_eq(&nt, &mt)?);
        let (case1, case2) = if b == "T" {
          let not_t = Term::comb(&self.konst("not")?, &tt)?;
          let absurd = self.mp(&self.not_elim(&thy.assume(&not_t)?)?, self.truth())?;
          (self.disch(&tt, &thy.refl(&mt)?)?, self.disch(&not_t, &self.contr(&mn, &absurd)?)?)
        } else {
          let not_f_t = not_f.concl().clone();
          (
            self.disch(&ff, &self.contr(&nm, &thy.assume(&ff)?)?)?,
            self.disch(&not_f_t, &thy.refl(&nt)?)?,
          )
        };
        let both = self.mp(&inst, &self.conj(&case1, &case2)?)?; // (T => select P = m) and (not T => select P = n)
        let chosen = if b == "T" {
          self.mp(&self.conjunct1(&both)?, self.truth())?
        } else {
          self.mp(&self.conjunct2(&both)?, &not_f)?
        };
        let unfolded = self.unfold_def(&self.num_def("num_cond")?, &cond, &[self.konst(b)?, mt.clone(), nt.clone()])?;
        out.push(all(&[&mt, &nt], thy.trans(&unfolded, &chosen)?)?);
      }
      out
    };
    let mut cond_laws = cond_laws.into_iter();
    let (cond_true, cond_false) = (cond_laws.next().expect("two laws"), cond_laws.next().expect("two laws"));

    let nums = self.nums.as_deref_mut().expect("built");
    for (name, th) in [
      ("cond_true", cond_true),
      ("cond_false", cond_false),
      ("add_zero", add_zero),
      ("add_suc", add_suc),
      ("add_0_left", add_0_left),
      ("add_suc_left", add_suc_left),
      ("add_comm", add_comm),
      ("add_assoc", add_assoc),
      ("mul_zero", mul_zero),
      ("mul_suc", mul_suc),
      ("mul_comm", mul_comm),
      ("left_distrib", left_distrib),
      ("right_distrib", right_distrib),
      ("no_wrap", no_wrap),
      ("le_wrap", le_wrap),
      ("add_lcomm", add_lcomm),
      ("mul_0_left", mul_0_left),
      ("mul_assoc", mul_assoc),
    ] {
      nums.thms.insert(name, th);
    }
    for (name, th) in laws {
      nums.thms.insert(name, th);
    }
    nums.ready = true;
    nums.ac = add_ac;
    nums.ring = ring;
    nums.bits = bit_rules;
    Ok(())
  }

  /// `every v. t`.
  fn generalize_term(&self, v: &Term, t: &Term) -> R<Term> {
    let forall = Term::constant("forall", Type::fun(Type::fun(v.ty().clone(), Type::bool())?, Type::bool())?)?;
    Ok(Term::comb(&forall, &Term::abs(v, t)?)?)
  }

  // ---- numerals ----

  /// The binary numeral for `v`.
  pub fn numeral(&self, v: u128) -> R<Term> {
    self.numeral_big(&BigUint::from(v))
  }

  /// The binary numeral for any whole number (as deep as a term can be).
  pub fn numeral_big(&self, v: &BigUint) -> R<Term> {
    canon_syntax::numeral_big(&self.thy, v).ok_or(LogicError::Kernel(KernelError::TooDeep))
  }

  /// The value of a binary numeral, if `t` is one that fits in 128 bits.
  pub fn numeral_value(&self, t: &Term) -> Option<u128> {
    canon_syntax::numeral_value(t)
  }

  /// The value of a binary numeral, if `t` is one.
  pub fn numeral_value_big(&self, t: &Term) -> Option<BigUint> {
    canon_syntax::numeral_value_big(t)
  }

  /// Whether `t` is a binary numeral.
  pub(crate) fn is_numeral(&self, t: &Term) -> bool {
    canon_syntax::is_numeral(t)
  }

  /// `num_cond b x y`: `x` if `b` holds, else `y` (by choice).
  pub fn num_cond(&self, b: &Term, x: &Term, y: &Term) -> R<Term> {
    let c = self.konst("num_cond")?;
    Ok(Term::comb(&Term::comb(&Term::comb(&c, b)?, x)?, y)?)
  }

  /// `⊢ t = v` for a closed term built from numerals, `num_suc`, `+` and `*`,
  /// computed digit by digit with the binary laws.
  pub fn num_eval(&self, t: &Term) -> R<Thm> {
    if !self.nums.as_deref().is_some_and(|n| n.ready) {
      return Err(LogicError::Shape("num_eval: no numbers"));
    }
    if self.is_numeral(t) {
      return Ok(self.thy.refl(t)?);
    }
    self.sums.get(t, || self.num_compute(t))
  }

  /// `num_eval` of a term that is not a numeral yet.
  fn num_compute(&self, t: &Term) -> R<Thm> {
    let (h, args) = strip(t);
    let View::Const(name, _) = h.view() else {
      return Err(LogicError::Shape("num_eval: not closed arithmetic"));
    };
    let thy = &self.thy;
    match (&**name, args.as_slice()) {
      ("num_suc", [a]) => {
        let ea = self.num_eval(a)?;
        Ok(thy.trans(&self.ap_term(h, &ea)?, &self.suc_numeral(&rhs(&ea))?)?)
      },
      ("num_bit0" | "num_bit1", [a]) => {
        let ea = self.num_eval(a)?;
        let th = self.ap_term(h, &ea)?; // bit a = bit A
        let one = &**name == "num_bit1";
        Ok(thy.trans(&th, &self.bit_numeral(one, &rhs(&ea))?)?)
      },
      ("num_add" | "num_mul", [a, b]) => {
        let (ea, eb) = (self.num_eval(a)?, self.num_eval(b)?);
        let th = thy.mk_comb(&self.ap_term(h, &ea)?, &eb)?;
        let (x, y) = (rhs(&ea), rhs(&eb));
        if &**name == "num_mul" && Self::mul_cost(&x, &y) > Self::MAX_MUL_COST {
          return Err(LogicError::Kernel(KernelError::TooDeep));
        }
        let step = if &**name == "num_add" {
          self.add_numerals(&x, &y)?
        } else {
          self.mul_numerals(&x, &y)?
        };
        Ok(thy.trans(&th, &step)?)
      },
      _ => {
        if std::env::var_os("CANON_DEBUG").is_some() {
          eprintln!("num_eval: {}", self.print_plain(t));
        }
        Err(LogicError::Shape("num_eval: not closed arithmetic"))
      },
    }
  }

  /// Digit steps allowed to multiply two numbers (the work is cubic in
  /// their length: about 130 bits by 130 bits). Past it the product is not
  /// computed, like any number too large for a term.
  const MAX_MUL_COST: u64 = 5_000_000;

  fn mul_cost(x: &Term, y: &Term) -> u64 {
    let len = |mut t: &Term| {
      let mut n = 0u64;
      while let Some((_, rest)) = Self::dest_digit(t) {
        n += 1;
        t = rest;
      }
      n
    };
    let (a, b) = (len(x), len(y));
    a * b * (a + b)
  }

  /// A numeral's lowest digit and the rest: `Some((one, rest))`, `None` for zero.
  fn dest_digit(t: &Term) -> Option<(bool, &Term)> {
    let (f, rest) = t.dest_comb()?;
    match f.view() {
      View::Const(c, _) if &**c == "num_bit0" => Some((false, rest)),
      View::Const(c, _) if &**c == "num_bit1" => Some((true, rest)),
      _ => None,
    }
  }

  /// The law `name` at `args` (all its variables, in order).
  fn num_law(&self, name: &str, args: &[&Term]) -> R<Thm> {
    let nums = self.nums.as_deref().expect("built");
    match nums.open.get(name) {
      Some((vars, th)) if vars.len() == args.len() => {
        let theta: Vec<(Term, Term)> = vars
          .iter()
          .cloned()
          .zip(args.iter().map(|a| (*a).clone()))
          .collect();
        Ok(self.thy.inst(&theta, th)?)
      },
      _ => args
        .iter()
        .try_fold(nums.thm(name).clone(), |th, a| self.spec(a, &th)),
    }
  }

  /// `⊢ bit n = N` for a canonical numeral `n`: `bit0 zero` is `zero`.
  fn bit_numeral(&self, one: bool, n: &Term) -> R<Thm> {
    if !one && matches!(n.view(), View::Const(c, _) if &**c == "num_zero") {
      return self.num_law("bit0_zero", &[]);
    }
    let b = self.konst(if one { "num_bit1" } else { "num_bit0" })?;
    Ok(self.thy.refl(&Term::comb(&b, n)?)?)
  }

  /// `⊢ suc n = N` for a canonical numeral `n`.
  fn suc_numeral(&self, n: &Term) -> R<Thm> {
    let thy = &self.thy;
    let Some((one, m)) = Self::dest_digit(n) else {
      return self.num_law("suc_zero", &[]);
    };
    if !one {
      return self.num_law("suc_bit0", &[m]); // suc (bit0 m) = bit1 m
    }
    let step = self.num_law("suc_bit1", &[m])?; // suc (bit1 m) = bit0 (suc m)
    let inner = self.suc_numeral(m)?;
    let bit0 = self.konst("num_bit0")?;
    Ok(thy.trans(&step, &self.ap_term(&bit0, &inner)?)?)
  }

  /// `⊢ x + y = Z` for canonical numerals.
  fn add_numerals(&self, x: &Term, y: &Term) -> R<Thm> {
    let thy = &self.thy;
    let (Some((a, m)), Some((b, n))) = (Self::dest_digit(x), Self::dest_digit(y)) else {
      return if Self::dest_digit(x).is_none() {
        self.num_law("add_0_left", &[y])
      } else {
        self.num_law("add_zero", &[x])
      };
    };
    let law = self.num_law(
      ["add_bit00", "add_bit01", "add_bit10", "add_bit11"][usize::from(a) * 2 + usize::from(b)],
      &[m, n],
    )?;
    let sub = self.add_numerals(m, n)?; // m + n = S
    let (bit0, bit1) = (self.konst("num_bit0")?, self.konst("num_bit1")?);
    let tail = match (a, b) {
      (false, false) => {
        let t = self.ap_term(&bit0, &sub)?;
        return self.trans_bit0(&thy.trans(&law, &t)?);
      },
      (true, true) => {
        let suc = self.ap_term(&self.konst("num_suc")?, &sub)?; // suc (m + n) = suc S
        let done = thy.trans(&suc, &self.suc_numeral(&rhs(&sub))?)?;
        self.ap_term(&bit0, &done)?
      },
      _ => self.ap_term(&bit1, &sub)?,
    };
    Ok(thy.trans(&law, &tail)?)
  }

  /// `⊢ t = u` with a trailing `bit0 zero` in `u` replaced by `zero`.
  fn trans_bit0(&self, th: &Thm) -> R<Thm> {
    let u = rhs(th);
    let zero_inside = Self::dest_digit(&u).is_some_and(|(one, n)| !one && matches!(n.view(), View::Const(c, _) if &**c == "num_zero"));
    if zero_inside {
      return Ok(self.thy.trans(th, &self.num_law("bit0_zero", &[])?)?);
    }
    Ok(th.clone())
  }

  /// `⊢ x * y = Z` for canonical numerals.
  fn mul_numerals(&self, x: &Term, y: &Term) -> R<Thm> {
    let thy = &self.thy;
    if Self::dest_digit(y).is_none() {
      return self.num_law("mul_zero", &[x]);
    }
    let Some((one, m)) = Self::dest_digit(x) else {
      return self.num_law("mul_0_left", &[y]);
    };
    let bit0 = self.konst("num_bit0")?;
    let sub = self.mul_numerals(m, y)?; // m * y = P
    let doubled = self.ap_term(&bit0, &sub)?; // bit0 (m * y) = bit0 P
    if !one {
      return self.trans_bit0(&thy.trans(&self.num_law("mul_bit0", &[m, y])?, &doubled)?);
    }
    // bit1 m * y = bit0 (m * y) + y
    let doubled = self.trans_bit0(&doubled)?;
    let law = self.num_law("mul_bit1", &[m, y])?;
    let add = self.konst("num_add")?;
    let step = thy.mk_comb(&self.ap_term(&add, &doubled)?, &thy.refl(y)?)?; // bit0 (m*y) + y = 2P + y
    let sum = self.add_numerals(&rhs(&doubled), y)?;
    Ok(thy.trans(&thy.trans(&law, &step)?, &sum)?)
  }

  /// `⊢ t = T` or `⊢ t = F` for `a = b`, `num_le a b` or `num_lt a b` over
  /// closed arithmetic.
  pub fn num_decide(&self, t: &Term) -> R<Thm> {
    let thy = &self.thy;
    let (f, b) = t
      .dest_comb()
      .ok_or(LogicError::Shape("num_decide: not a comparison"))?;
    let (op, a) = f
      .dest_comb()
      .ok_or(LogicError::Shape("num_decide: not a comparison"))?;
    let View::Const(name, _) = op.view() else {
      return Err(LogicError::Shape("num_decide: not a comparison"));
    };
    let name = name.to_string();
    if name == "num_lt" {
      let def = self.num_def("num_lt")?;
      let u = self.unfold_def(&def, op, &[a.clone(), b.clone()])?; // (a < b) = num_le (suc a) b
      return Ok(thy.trans(&u, &self.num_decide(&rhs(&u))?)?);
    }
    if name != "=" && name != "num_le" {
      return Err(LogicError::Shape("num_decide: not a comparison"));
    }
    let (ea, eb) = (self.num_eval(a)?, self.num_eval(b)?);
    let cong = thy.mk_comb(&self.ap_term(op, &ea)?, &eb)?; // (a R b) = (A R B)
    let (x, y) = (rhs(&ea), rhs(&eb));
    let (vx, vy) = (self.numeral_value_big(&x).expect("numeral"), self.numeral_value_big(&y).expect("numeral"));
    let nums = self.nums.as_deref().expect("built");
    let decided = if name == "=" {
      if vx == vy {
        self.eqt_intro(&thy.refl(&x)?)?
      } else {
        let (lo, swap) = if vx < vy { (&x, false) } else { (&y, true) };
        let k = self.numeral_big(&(if swap { &vx - &vy } else { &vy - &vx } - BigUint::one()))?;
        let sk = Term::comb(&self.konst("num_suc")?, &k)?;
        let sum = Term::comb(&Term::comb(&self.konst("num_add")?, lo)?, &sk)?;
        let s = self.num_eval(&sum)?; // lo + suc k = hi
        let nw = self.spec(&k, &self.spec(lo, nums.thm("no_wrap"))?)?; // not (lo = lo + suc k)
        let eqc = Term::constant("=", Type::fun(x.ty().clone(), Type::fun(x.ty().clone(), Type::bool())?)?)?;
        let to = self.ap_term(&self.konst("not")?, &self.ap_term(&Term::comb(&eqc, lo)?, &s)?)?; // not (lo = lo + suc k) = not (lo = hi)
        let ne = thy.eq_mp(&to, &nw)?; // not (lo = hi)
        let ne = if swap {
          // not (y = x) to not (x = y).
          let a1 = self.sym(&thy.assume(&Term::mk_eq(&x, &y)?)?)?;
          let a2 = self.sym(&thy.assume(&Term::mk_eq(&y, &x)?)?)?;
          let flip = thy.deduct_antisym(&a2, &a1)?; // (x = y) = (y = x)
          thy.eq_mp(&self.sym(&self.ap_term(&self.konst("not")?, &flip)?)?, &ne)?
        } else {
          ne
        };
        self.eqf_intro(&ne)?
      }
    } else if vx <= vy {
      let d = self.numeral_big(&(&vy - &vx))?;
      let sum = Term::comb(&Term::comb(&self.konst("num_add")?, &x)?, &d)?;
      let s = self.num_eval(&sum)?; // x + d = y
      let def = self.num_def("num_le")?;
      let u = self.unfold_def(&def, op, &[x.clone(), y.clone()])?; // (x <= y) = some d. y = x + d
      let ex = self.exists(&rhs(&u), &d, &self.sym(&s)?)?;
      self.eqt_intro(&thy.eq_mp(&self.sym(&u)?, &ex)?)?
    } else {
      let k = self.numeral_big(&(&vx - &vy - BigUint::one()))?;
      let sk = Term::comb(&self.konst("num_suc")?, &k)?;
      let sum = Term::comb(&Term::comb(&self.konst("num_add")?, &y)?, &sk)?;
      let s = self.num_eval(&sum)?; // y + suc k = x
      let lw = self.spec(&k, &self.spec(&y, nums.thm("le_wrap"))?)?; // not ((y + suc k) <= y)
      let to = self.ap_term(&self.konst("not")?, &self.ap_thm(&self.ap_term(op, &s)?, &y)?)?;
      self.eqf_intro(&thy.eq_mp(&to, &lw)?)?
    };
    Ok(thy.trans(&cong, &decided)?)
  }
  // ---- arithmetic inside evaluation and proof ----

  /// `eval` on numbers: a numeral is a value; `+`, `*`, `num_suc` and
  /// comparisons compute on evaluated arguments. `None`: not a number construct.
  pub(crate) fn eval_num(&self, t: &Term) -> R<Option<Thm>> {
    if self.is_numeral(t) {
      return Ok(Some(self.thy.refl(t)?));
    }
    let (h, args) = strip(t);
    let View::Const(name, _) = h.view() else { return Ok(None) };
    if &**name == "num_cond" && args.len() == 3 {
      let thy = &self.thy;
      let tb = self.eval(args[0])?;
      let head = thy.mk_comb(&self.ap_term(h, &tb)?, &thy.refl(args[1])?)?;
      let head = thy.mk_comb(&head, &thy.refl(args[2])?)?; // num_cond b x y = num_cond T/F x y
      let nums = self.nums.as_deref().expect("built");
      let law = if matches!(rhs(&tb).view(), View::Const(n, _) if &**n == "T") {
        "cond_true"
      } else {
        "cond_false"
      };
      let law = self.spec(args[2], &self.spec(args[1], nums.thm(law))?)?;
      let th = thy.trans(&head, &law)?;
      return Ok(Some(thy.trans(&th, &self.eval(&rhs(&th))?)?));
    }
    let num = Self::num_ty()?;
    let arith = matches!((&**name, args.len()), ("num_add" | "num_mul", 2) | ("num_suc", 1));
    let cmp = matches!((&**name, args.len()), ("num_le" | "num_lt", 2)) || (&**name == "=" && args.len() == 2 && args[0].ty() == &num);
    if !arith && !cmp {
      return Ok(None);
    }
    let mut th = self.thy.refl(h)?;
    for a in &args {
      th = self.thy.mk_comb(&th, &self.eval(a)?)?;
    }
    let r = rhs(&th);
    let step = if arith { self.num_eval(&r)? } else { self.num_decide(&r)? };
    Ok(Some(self.thy.trans(&th, &step)?))
  }

  /// `⊢ t = t'`: user definitions unfolded, words with known values
  /// replaced (`vals`), then closed arithmetic computed and closed
  /// comparisons decided, bottom-up. Binder bodies are left alone.
  fn num_conv(&self, vals: &[Rule], t: &Term) -> R<Thm> {
    let thy = &self.thy;
    let ex = self.expand(t)?;
    let th = thy.trans(&ex, &self.rewrite(vals, &rhs(&ex))?)?;
    Ok(thy.trans(&th, &self.num_fold(&rhs(&th))?)?)
  }

  /// Closed arithmetic and comparisons computed bottom-up. A result too
  /// large for a term (`TooDeep`) is left as it is: it cannot be used.
  fn num_fold(&self, t: &Term) -> R<Thm> {
    self.or_refl(t, self.num_folded(t)?)
  }

  /// `num_fold`, or `None` when nothing in `t` computes.
  fn num_folded(&self, t: &Term) -> R<Option<Thm>> {
    let thy = &self.thy;
    if self.is_numeral(t) {
      return Ok(None);
    }
    let View::Comb(f, x) = t.view() else { return Ok(None) };
    let th = self.comb_parts(t, self.num_folded(f)?, self.num_folded(x)?)?;
    let r = th.as_ref().map_or_else(|| t.clone(), rhs);
    let (h, args) = strip(&r);
    let View::Const(name, _) = h.view() else { return Ok(th) };
    if !args.iter().all(|a| self.is_numeral(a)) {
      return Ok(th);
    }
    let step = match (&**name, args.len()) {
      ("num_add" | "num_mul", 2) | ("num_suc", 1) => self.num_eval(&r),
      ("num_le" | "num_lt" | "=", 2) => self.num_decide(&r),
      _ => return Ok(th),
    };
    match too_big(step)? {
      Some(step) => Ok(Some(match th {
        Some(th) => thy.trans(&th, &step)?,
        None => step,
      })),
      None => Ok(th),
    }
  }

  /// The equations between numbers among the conjuncts of `th`.
  fn number_equations(&self, th: &Thm, out: &mut Vec<Thm>) -> R<()> {
    let t = th.concl();
    if let Some((_, _)) = t
      .dest_comb()
      .and_then(|(f, _)| f.dest_comb())
      .filter(|(op, _)| matches!(op.view(), View::Const(c, _) if &**c == "and"))
    {
      self.number_equations(&self.conjunct1(th)?, out)?;
      return self.number_equations(&self.conjunct2(th)?, out);
    }
    if t
      .dest_eq()
      .is_some_and(|(l, _)| l.ty() == &Self::num_ty().expect("num"))
    {
      out.push(th.clone());
    }
    Ok(())
  }

  /// Whether `t` is a number a premise may give a value: a word or an
  /// application (`age ann`), not arithmetic or a numeral.
  fn is_unknown(&self, t: &Term) -> bool {
    if self.is_numeral(t) {
      return false;
    }
    let (h, _) = strip(t);
    match h.view() {
      View::Free(..) => true,
      View::Const(c, _) => !matches!(
        &**c,
        "num_add" | "num_mul" | "num_suc" | "num_cond" | "num_bit0" | "num_bit1" | "num_zero"
      ),
      _ => false,
    }
  }

  /// What `facts` say of the comparisons in a problem and of each other. The
  /// questions of one file share most of this, so it is remembered.
  fn settled_comparisons(&self, facts: &[Thm], premises: &[Term], g2: &Term) -> R<Vec<Thm>> {
    const REMEMBERED: usize = 64;
    let atoms = self.comparisons(premises, g2)?;
    let own = self.is_comparison(g2).then(|| g2.clone());
    let same = |a: &Thm, b: &Thm| a.concl() == b.concl() && a.hyps() == b.hyps();
    if let Some(s) = self
      .numeric
      .borrow()
      .settled
      .iter()
      .find(|s| s.atoms == atoms && s.goal == own && s.facts.len() == facts.len() && s.facts.iter().zip(facts).all(|(a, b)| same(a, b)))
    {
      return Ok(s.lemmas.clone());
    }
    let key = atoms.clone();
    let mut extra: Vec<Thm> = Vec::new();
    let mut open = Vec::new();
    for a in atoms {
      let not_a = Term::comb(&self.konst("not")?, &a)?;
      match self
        .lin_prove(facts, &a)?
        .map_or_else(|| self.lin_prove(facts, &not_a), |th| Ok(Some(th)))?
      {
        Some(th) => extra.push(th),
        None => open.push(a),
      }
    }
    if self.is_comparison(g2) {
      open.push(g2.clone());
    }
    extra.extend(self.lin_lemmas(facts, &open)?);
    // Lemmas about a binder's generic instance hold for every value of it.
    let extra: Vec<Thm> = extra
      .into_iter()
      .map(|th| {
        let mut vs = std::collections::BTreeSet::new();
        th.concl().free_vars(&mut vs);
        vs.into_iter()
          .filter(|(n, _)| &**n == GENERIC)
          .try_fold(th, |th, (n, ty)| self.generalize(&Term::free(&n, ty)?, &th))
      })
      .collect::<R<_>>()?;
    let known = &mut self.numeric.borrow_mut().settled;
    if known.len() == REMEMBERED {
      known.remove(0);
    }
    known.push(Settled {
      facts: facts.to_vec(),
      atoms: key,
      goal: own,
      lemmas: extra.clone(),
    });
    Ok(extra)
  }

  /// `prove` with arithmetic: a premise `w = e` (or `e = w`) whose `e`
  /// computes gives the word `w` its value; every premise and the goal then
  /// have known words replaced and closed arithmetic computed before the
  /// logical search, and the proof is carried back to the originals. The
  /// premises that fixed a value become hypotheses where it was used.
  pub(crate) fn prove_arith(&self, premises: &[Term], goal: &Term) -> R<Option<Thm>> {
    let question = Question::new(premises, goal);
    self
      .number_proofs
      .get(&question, || self.prove_arith_anew(premises, goal))
  }

  fn prove_arith_anew(&self, premises: &[Term], goal: &Term) -> R<Option<Thm>> {
    let thy = &self.thy;
    let num = Self::num_ty()?;
    let mut eqs: Vec<Thm> = Vec::new();
    for p in premises {
      self.number_equations(&thy.assume(p)?, &mut eqs)?;
    }
    let mut rules: Vec<Rule> = Vec::new();
    let mut known: Vec<Term> = Vec::new();
    // The equations that gave a value stay facts: an instance of a rule's
    // condition at the same word (`15 <= quarters ann`) is settled by them.
    let mut given: Vec<Thm> = Vec::new();
    loop {
      let mut grew = false;
      for th in &eqs {
        let (l, r) = th.concl().dest_eq().expect("equation");
        debug_assert!(l.ty() == &num);
        for (w, e, flip) in [(l, r, false), (r, l, true)] {
          if !self.is_unknown(w) || known.contains(w) {
            continue;
          }
          let c = self.num_conv(&rules, e)?;
          if !self.is_numeral(&rhs(&c)) {
            continue;
          }
          let h = if flip { self.sym(th)? } else { th.clone() };
          rules.push(self.rule(&thy.trans(&h, &c)?, false)?);
          given.push(th.clone());
          known.push(w.clone());
          grew = true;
          break;
        }
      }
      if !grew {
        break;
      }
    }
    let pconv: Vec<Thm> = premises
      .iter()
      .map(|p| self.num_conv(&rules, p))
      .collect::<R<_>>()?;
    let gconv = self.num_conv(&rules, goal)?;
    let simplified: Vec<Term> = pconv.iter().map(rhs).collect();
    let g2 = rhs(&gconv);
    let mut facts = Vec::new();
    for s in &simplified {
      facts.extend(self.assumed_facts(s)?);
    }
    for th in &given {
      self.lin_facts(th, &mut facts)?;
    }
    let found = if matches!(g2.view(), View::Const(c, _) if &**c == "T") {
      Some(self.truth().clone())
    } else if let Some(f) = self.lin_refute_whole(&facts)? {
      Some(self.contr(&g2, &f)?)
    } else if let Some(th) = self.lin_prove(&facts, &g2)? {
      Some(th)
    } else {
      // Settle the comparisons inside the formulas first (their instances
      // at the problem's words under a binder), then search logically.
      let extra = self.settled_comparisons(&facts, &simplified, &g2)?;
      if extra.is_empty() && simplified == premises && &g2 == goal {
        return self.search(premises, goal);
      }
      let mut with = simplified.clone();
      with.extend(extra.iter().map(|th| th.concl().clone()));
      match self.search(&with, &g2)? {
        Some(mut th) => {
          for x in &extra {
            if th.hyps().contains(x.concl()) {
              th = self.prove_hyp(x, &th)?;
            }
          }
          Some(th)
        },
        None => None,
      }
    };
    let Some(mut th) = found else { return Ok(None) };
    for (p, c) in premises.iter().zip(&pconv) {
      if th.hyps().contains(&rhs(c)) {
        th = self.prove_hyp(&thy.eq_mp(c, &thy.assume(p)?)?, &th)?;
      }
    }
    Ok(Some(thy.eq_mp(&self.sym(&gconv)?, &th)?))
  }
}

/// `Ok(None)` for a result too large for a term, any other error as it is.
pub(crate) fn too_big<T>(r: R<T>) -> R<Option<T>> {
  match r {
    Ok(v) => Ok(Some(v)),
    Err(LogicError::Kernel(KernelError::TooDeep)) => Ok(None),
    Err(e) => Err(e),
  }
}

/// The variable a binder's body is also instantiated at by `comparisons`:
/// lemmas about it are then generalized, so the prover can use them at any
/// value (for example the situation it opens a goal's `ought` with).
const GENERIC: &str = "gen·";

impl Logic {
  /// Number comparisons occurring in `premises` and `goal` (not the goal
  /// itself), a binder's body instantiated at each word of its type and at
  /// `GENERIC`.
  fn comparisons(&self, premises: &[Term], goal: &Term) -> R<Vec<Term>> {
    let mut vs = std::collections::BTreeSet::new();
    for t in premises.iter().chain([goal]) {
      t.free_vars(&mut vs);
    }
    let words: Vec<Term> = vs
      .into_iter()
      .map(|(n, ty)| Term::free(&n, ty))
      .collect::<Result<_, _>>()?;
    let mut out = Vec::new();
    let mut budget = Self::MAX_INSTANCES;
    for t in premises.iter().chain([goal]) {
      self.comparisons_in(t, &words, &mut out, &mut budget)?;
    }
    out.retain(|a| a != goal);
    Ok(out)
  }

  /// Whether `t` mentions a comparison of numbers (also inside binders).
  fn mentions_comparison(&self, t: &Term) -> bool {
    match t.view() {
      View::Const(c, ty) => match &**c {
        "num_le" | "num_lt" => true,
        "=" => ty
          .dest_fun()
          .is_some_and(|(a, _)| Self::num_ty().is_ok_and(|n| *a == n)),
        _ => false,
      },
      View::Comb(f, x) => self.mentions_comparison(f) || self.mentions_comparison(x),
      View::Abs(..) => {
        let Some(Ok((_, body))) = t.dest_abs("c·") else { return false };
        self.mentions_comparison(&body)
      },
      View::Free(..) => false,
    }
  }

  /// A binder body is instantiated at most this many times per problem.
  const MAX_INSTANCES: usize = 2_000;

  fn comparisons_in(&self, t: &Term, words: &[Term], out: &mut Vec<Term>, budget: &mut usize) -> R<()> {
    const MAX_ATOMS: usize = 64;
    if out.len() >= MAX_ATOMS {
      return Ok(());
    }
    if self.is_comparison(t) {
      if !out.contains(t) {
        out.push(t.clone());
      }
      return Ok(());
    }
    match t.view() {
      View::Comb(f, x) => {
        self.comparisons_in(f, words, out, budget)?;
        self.comparisons_in(x, words, out, budget)
      },
      // Only a binder whose body compares numbers can give a comparison.
      View::Abs(_, ty) if self.mentions_comparison(t) => {
        let generic = Term::free(GENERIC, ty.clone())?;
        for w in words.iter().filter(|w| w.ty() == ty).chain([&generic]) {
          if *budget == 0 {
            break;
          }
          *budget -= 1;
          let body = rhs(&self.thy.beta(&Term::comb(t, w)?)?);
          self.comparisons_in(&body, words, out, budget)?;
        }
        Ok(())
      },
      _ => Ok(()),
    }
  }
}
