//! Linear arithmetic over `num`: comparisons (`=`, `<`, `<=`) between sums
//! of unknowns times constants plus a constant. Any other number-valued
//! term (`x * y`, `age p`) counts as one unknown.
//!
//! - Normal form (`lin_nf`, kernel conversion): `k1 * x1 + (k2 * x2 + (… + c))`,
//!   unknowns sorted by `term_cmp`, coefficients and `c` numerals.
//! - Refutation (`lin_refute`): facts `L <= R` are untrusted input to
//!   Fourier–Motzkin elimination over the rationals (unknowns are at least
//!   0), which finds multipliers `c_i` with `Σ c_i (R_i - L_i)` a negative
//!   constant minus nonnegative terms. The kernel replays them: scale, add,
//!   normalise, and `Σ c_i L_i = Σ c_i R_i + suc K` contradicts `le_wrap`.
//!   Strict facts become `a + 1 <= b`.
//! - Whole numbers (`lin_refute_whole`): bounds the facts rule out are turned
//!   round and added, so `2 * x = 1` is refuted. Not a complete procedure.

use crate::arith::too_big;
use crate::num::{rhs, strip};
use crate::rewrite::{Rule, term_cmp};
use crate::schema::FastMap;
use crate::{Logic, LogicError, R};
use canon_kernel::{Term, Thm, Type, View};
use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;

fn is_const(t: &Term, name: &str) -> bool {
  matches!(t.view(), View::Const(c, _) if &**c == name)
}

/// `name a b` for a two-argument constant application.
fn bin<'t>(t: &'t Term, name: &str) -> Option<(&'t Term, &'t Term)> {
  match strip(t) {
    (h, args) if is_const(h, name) && args.len() == 2 => Some((args[0], args[1])),
    _ => None,
  }
}

/// The constants arithmetic is built from.
pub(crate) struct Ops {
  add: Term,
  mul: Term,
  suc: Term,
  le: Term,
  not: Term,
  num: Type,
}

impl Ops {
  fn app(f: &Term, a: &Term, b: &Term) -> R<Term> {
    Ok(Term::comb(&Term::comb(f, a)?, b)?)
  }
  fn add(&self, a: &Term, b: &Term) -> R<Term> {
    Self::app(&self.add, a, b)
  }
  fn mul(&self, a: &Term, b: &Term) -> R<Term> {
    Self::app(&self.mul, a, b)
  }
  fn le(&self, a: &Term, b: &Term) -> R<Term> {
    Self::app(&self.le, a, b)
  }
  fn suc(&self, a: &Term) -> R<Term> {
    Ok(Term::comb(&self.suc, a)?)
  }
}

/// The facts a refutation adds up: each multiplier (never zero), with the
/// conclusion and hypotheses of its fact.
pub(crate) type Certificate = Vec<(BigInt, Term, Vec<Term>)>;

/// A linear form as data: coefficient per unknown, and a constant.
#[derive(Clone, Debug)]
struct Form {
  terms: Vec<(Term, BigInt)>,
  c: BigInt,
}

/// One Fourier–Motzkin row: `Σ a_j x_j + c >= 0`, derived (see `Node`) as
/// a combination of the input rows, minus nonnegative terms.
#[derive(Clone)]
struct Row {
  a: Vec<BigInt>,
  c: BigInt,
  node: usize,
}

/// How a row came about: an input, or `(p * P + q * Q) / div`.
enum Node {
  Input(usize),
  Comb {
    p: BigInt,
    left: usize,
    q: BigInt,
    right: usize,
    div: BigInt,
  },
}

/// Rows are compared for subsumption pairwise up to this many.
const SUBSUME_ROWS: usize = 300;

/// Fourier–Motzkin elimination over the rationals, unknowns at least 0.
/// Rows are normalised by their gcd and de-duplicated; a row with the same
/// coefficients as a stronger one, or no stronger in any unknown, is dropped.
/// Equalities (a row and its negation) eliminate an unknown by substitution;
/// otherwise the unknown with the fewest combinations goes first.
struct Elim {
  rows: Vec<Row>,
  nodes: Vec<Node>,
  work: usize,
}

fn zeroed(a: &[BigInt]) -> bool {
  a.iter().all(Zero::is_zero)
}

impl Elim {
  fn new(forms: &[Form]) -> Elim {
    let mut atoms: Vec<&Term> = Vec::new();
    for f in forms {
      for (x, _) in &f.terms {
        if !atoms.contains(&x) {
          atoms.push(x);
        }
      }
    }
    let mut e = Elim {
      rows: Vec::new(),
      nodes: Vec::new(),
      work: 0,
    };
    let mut set = RowSet::default();
    for (i, f) in forms.iter().enumerate() {
      let mut a = vec![BigInt::zero(); atoms.len()];
      for (x, k) in &f.terms {
        a[atoms.iter().position(|y| *y == x).expect("collected")] += k;
      }
      e.nodes.push(Node::Input(i));
      let row = Row {
        a,
        c: f.c.clone(),
        node: e.nodes.len() - 1,
      };
      let row = e.normalize(row);
      set.add(row);
    }
    e.rows = set.rows;
    e
  }

  /// `row` divided by the gcd of its coefficients and constant.
  fn normalize(&mut self, mut row: Row) -> Row {
    let g = row.a.iter().fold(row.c.clone(), |g, x| g.gcd(x));
    if g > BigInt::one() {
      row.a.iter_mut().for_each(|x| *x /= &g);
      row.c /= &g;
      self.nodes.push(Node::Comb {
        p: BigInt::one(),
        left: row.node,
        q: BigInt::zero(),
        right: row.node,
        div: g,
      });
      row.node = self.nodes.len() - 1;
    }
    row
  }

  /// `p * l + q * r`, normalised.
  fn combine(&mut self, p: &BigInt, l: &Row, q: &BigInt, r: &Row) -> Row {
    let a = l.a.iter().zip(&r.a).map(|(x, y)| x * p + y * q).collect();
    let c = &l.c * p + &r.c * q;
    self.nodes.push(Node::Comb {
      p: p.clone(),
      left: l.node,
      q: q.clone(),
      right: r.node,
      div: BigInt::one(),
    });
    let row = Row {
      a,
      c,
      node: self.nodes.len() - 1,
    };
    self.normalize(row)
  }

  fn contradiction(&self) -> Option<&Row> {
    self
      .rows
      .iter()
      .find(|r| r.c.is_negative() && r.a.iter().all(|x| !x.is_positive()))
  }

  /// The unknown to eliminate next, and the equality (indices of `e >= 0`
  /// and `-e >= 0`) to eliminate it with, if there is one.
  fn pick(&self) -> Option<(usize, Option<(usize, usize)>)> {
    let n = self.rows.first()?.a.len();
    let mut best: Option<(usize, usize)> = None; // (cost, unknown)
    let mut counts = Vec::with_capacity(n);
    for j in 0..n {
      let (mut pos, mut neg) = (0usize, 0usize);
      for r in &self.rows {
        match r.a[j].sign() {
          Sign::Plus => pos += 1,
          Sign::Minus => neg += 1,
          Sign::NoSign => {},
        }
      }
      counts.push((pos, neg));
      if pos + neg > 0 && best.is_none_or(|(c, _)| pos * neg < c) {
        best = Some((pos * neg, j));
      }
    }
    // An equality: substitute an unknown away.
    let mut keys: FastMap<(&[BigInt], &BigInt), usize> = FastMap::default();
    for (i, r) in self.rows.iter().enumerate() {
      keys.insert((&r.a, &r.c), i);
    }
    let mut eq_best: Option<(usize, usize, usize, usize)> = None; // (rows touched, unknown, e+, e-)
    for (i, r) in self.rows.iter().enumerate() {
      if zeroed(&r.a) {
        continue;
      }
      let (na, nc): (Vec<BigInt>, BigInt) = (r.a.iter().map(|x| -x).collect(), -&r.c);
      let Some(&k) = keys.get(&(na.as_slice(), &nc)) else { continue };
      for j in (0..n).filter(|&j| r.a[j].is_positive()) {
        let (pos, neg) = counts[j];
        if eq_best.is_none_or(|(c, ..)| pos + neg < c) {
          eq_best = Some((pos + neg, j, i, k));
        }
      }
    }
    match (best, eq_best) {
      (Some((0, j)), _) => Some((j, None)),
      (_, Some((_, j, i, k))) => Some((j, Some((i, k)))),
      (Some((_, j)), None) => Some((j, None)),
      (None, _) => None,
    }
  }

  /// Eliminate unknown `j`; `None` when the search is too big.
  fn eliminate(&mut self, j: usize, eq: Option<(usize, usize)>) -> Option<()> {
    let rows = std::mem::take(&mut self.rows);
    let mut set = RowSet::default();
    let drop_j = |mut r: Row| {
      r.a[j] = BigInt::zero();
      r
    };
    if let Some((i, k)) = eq {
      // `e` has a positive coefficient at j, `-e` a negative one; every
      // other row meets the one that cancels it. The unknown is at least 0,
      // so `-e` with j dropped holds as well.
      let (ep, en) = (rows[i].clone(), rows[k].clone());
      self.work += rows.len();
      for (t, r) in rows.iter().enumerate() {
        if t == i || t == k {
          continue;
        }
        match r.a[j].sign() {
          Sign::NoSign => set.add(r.clone()),
          Sign::Plus => {
            let row = self.combine(&-&en.a[j], r, &r.a[j], &en);
            set.add(row);
          },
          Sign::Minus => {
            let row = self.combine(&ep.a[j], r, &-&r.a[j], &ep);
            set.add(row);
          },
        }
      }
      set.add(drop_j(en));
    } else {
      let (pos, rest): (Vec<&Row>, Vec<&Row>) = rows.iter().partition(|r| r.a[j].is_positive());
      let neg: Vec<&Row> = rest
        .iter()
        .copied()
        .filter(|r| r.a[j].is_negative())
        .collect();
      let combinations = pos.len().checked_mul(neg.len())?;
      self.work = self.work.checked_add(combinations)?;
      if self.work > crate::budget::get().linear_combinations
        || combinations.checked_add(rest.len())? > crate::budget::get().linear_rows.saturating_mul(4)
      {
        return None;
      }
      for r in &rest {
        set.add(drop_j((*r).clone()));
      }
      for p in &pos {
        for n in &neg {
          let row = self.combine(&-&n.a[j], p, &p.a[j], n);
          set.add(row);
          if set.rows.len() > crate::budget::get().linear_rows.saturating_mul(4) {
            return None;
          }
        }
      }
    }
    self.rows = set.rows;
    if self.rows.len() > crate::budget::get().linear_rows.saturating_mul(4) {
      return None;
    }
    self.prune();
    (self.rows.len() <= crate::budget::get().linear_rows).then_some(())
  }

  /// Drop each row some other row implies: no larger constant and
  /// coefficients no smaller (a row says `a·x + c >= 0`).
  fn prune(&mut self) {
    let n = self.rows.len();
    if n > SUBSUME_ROWS {
      return;
    }
    let mut keep = vec![true; n];
    for i in 0..n {
      for k in 0..n {
        if i == k || !keep[k] {
          continue;
        }
        // Row k implies row i.
        let (r, s) = (&self.rows[k], &self.rows[i]);
        if s.c >= r.c && s.a.iter().zip(&r.a).all(|(x, y)| x >= y) {
          keep[i] = false;
          break;
        }
      }
    }
    let mut it = keep.iter();
    self.rows.retain(|_| *it.next().expect("one flag per row"));
  }

  /// Multipliers over the input rows for the combination `node` is.
  fn certificate(&self, node: usize, inputs: usize) -> Vec<BigInt> {
    // Rational multipliers `(m, den)`, computed once per node reached.
    let mut memo: FastMap<usize, (Vec<BigInt>, BigInt)> = FastMap::default();
    let (m, _) = self.multipliers(node, inputs, &mut memo);
    let g = m.iter().fold(BigInt::zero(), |g, x| g.gcd(x));
    m.into_iter().map(|x| x / &g).collect()
  }

  fn multipliers(&self, node: usize, inputs: usize, memo: &mut FastMap<usize, (Vec<BigInt>, BigInt)>) -> (Vec<BigInt>, BigInt) {
    if let Some(v) = memo.get(&node) {
      return v.clone();
    }
    let v = match &self.nodes[node] {
      Node::Input(i) => {
        let mut m = vec![BigInt::zero(); inputs];
        m[*i] = BigInt::one();
        (m, BigInt::one())
      },
      Node::Comb { p, left, q, right, div } => {
        let (ml, dl) = self.multipliers(*left, inputs, memo);
        let (mr, dr) = if q.is_zero() {
          (vec![BigInt::zero(); inputs], BigInt::one())
        } else {
          self.multipliers(*right, inputs, memo)
        };
        let m: Vec<BigInt> = ml
          .iter()
          .zip(&mr)
          .map(|(x, y)| x * p * &dr + y * q * &dl)
          .collect();
        let den = dl * dr * div;
        let g = m.iter().fold(den.clone(), |g, x| g.gcd(x));
        (m.into_iter().map(|x| x / &g).collect(), den / g)
      },
    };
    memo.insert(node, v.clone());
    v
  }
}

/// Rows without duplicates: one per coefficient vector, the strongest (the
/// smallest constant), in order of first appearance.
#[derive(Default)]
struct RowSet {
  rows: Vec<Row>,
  at: FastMap<Vec<BigInt>, usize>,
}

impl RowSet {
  fn add(&mut self, row: Row) {
    match self.at.get(&row.a) {
      Some(&i) => {
        if row.c < self.rows[i].c {
          self.rows[i] = row;
        }
      },
      None => {
        self.at.insert(row.a.clone(), self.rows.len());
        self.rows.push(row);
      },
    }
  }
}

/// Multipliers `m_i >= 0` for a contradiction among `d_i >= 0` (unknowns
/// at least 0), if elimination finds one within its limits.
fn farkas(forms: &[Form]) -> Option<Vec<BigInt>> {
  let mut e = Elim::new(forms);
  if e.rows.len() > crate::budget::get().linear_rows {
    return None;
  }
  loop {
    if let Some(r) = e.contradiction() {
      return Some(e.certificate(r.node, forms.len()));
    }
    e.prune();
    let (j, eq) = e.pick()?;
    e.eliminate(j, eq)?;
  }
}

impl Logic {
  pub(crate) fn ops(&self) -> R<Ops> {
    let k = |n: &str| self.konst(n);
    Ok(Ops {
      add: k("num_add")?,
      mul: k("num_mul")?,
      suc: k("num_suc")?,
      le: k("num_le")?,
      not: self.konst("not")?,
      num: Self::num_ty()?,
    })
  }

  fn lemma(&self, name: &str) -> R<&Thm> {
    self
      .nums
      .as_deref()
      .and_then(|n| n.thms.get(name))
      .ok_or(LogicError::Shape("linear: numbers not built"))
  }

  /// Instantiate a stored `every x1 … xn. body` lemma.
  fn lemma_at(&self, name: &str, args: &[&Term]) -> R<Thm> {
    if let Some((vars, th)) = self.nums.as_deref().and_then(|n| n.open.get(name))
      && vars.len() == args.len()
    {
      let theta: Vec<(Term, Term)> = vars
        .iter()
        .cloned()
        .zip(args.iter().map(|a| (*a).clone()))
        .collect();
      return Ok(self.thy.inst(&theta, th)?);
    }
    let mut th = self.lemma(name)?.clone();
    for a in args {
      th = self.spec(a, &th)?;
    }
    Ok(th)
  }

  // ---- order lemmas (built once) ----

  /// `⊢ (a <= b) = some d. b = a + d`.
  fn le_unfold(&self, a: &Term, b: &Term) -> R<Thm> {
    let def = self.num_def("num_le")?;
    self.unfold_def(&def, &self.konst("num_le")?, &[a.clone(), b.clone()])
  }

  /// `⊢ a <= b` from `⊢ b = a + d`.
  fn le_intro(&self, a: &Term, b: &Term, d: &Term, th: &Thm) -> R<Thm> {
    let u = self.le_unfold(a, b)?;
    let ex = self.exists(&rhs(&u), d, th)?;
    Ok(self.thy.eq_mp(&self.sym(&u)?, &ex)?)
  }

  /// From `⊢ a <= b`, and `k` proving `q` from `b = a + w` (`w` fresh), `⊢ q`.
  fn le_elim(&self, th: &Thm, w: &Term, k: impl FnOnce(Thm) -> R<Thm>) -> R<Thm> {
    let o = self.ops()?;
    let (a, b) = bin(th.concl(), "num_le").ok_or(LogicError::Shape("le_elim: not <="))?;
    let ex = self.thy.eq_mp(&self.le_unfold(a, b)?, th)?;
    let h = self.thy.assume(&Term::mk_eq(b, &o.add(a, w)?)?)?;
    let q = k(h)?;
    self.choose(w, &ex, &q)
  }

  /// Cases on `n`: `zero` proves `q` from `n = 0`, `succ` from `n = suc e`.
  fn num_split(&self, n: &Term, e: &Term, zero: impl FnOnce(Thm) -> R<Thm>, succ: impl FnOnce(Thm) -> R<Thm>) -> R<Thm> {
    let o = self.ops()?;
    let c = self.lemma_at("num_cases", &[n])?;
    let (l, r) = bin(c.concl(), "or").ok_or(LogicError::Shape("num_split: shape"))?;
    let z = zero(self.thy.assume(l)?)?;
    let s = succ(self.thy.assume(&Term::mk_eq(n, &o.suc(e)?)?)?)?;
    let s = self.choose(e, &self.thy.assume(r)?, &s)?;
    self.disj_cases(&c, &z, &s)
  }

  /// `⊢ every n. n = 0 or (some e. n = suc e)`.
  fn add_num_cases(&mut self) -> R<()> {
    let thy = &self.thy;
    let o = self.ops()?;
    let zero = self.konst("num_zero")?;
    let n = Self::nvar("n")?;
    // n = 0 or some e. n = suc e
    let num_cases = {
      let body = |t: &Term| -> R<Term> { self.subst(&self.nt("n = num_zero or (some e. n = num_suc e)")?, &n, t) };
      let base = self.disj1(&thy.refl(&zero)?, &self.nt("some e. num_zero = num_suc e")?)?;
      let sn = o.suc(&n)?;
      let ex_goal = self.subst(&self.nt("some e. n = num_suc e")?, &n, &sn)?;
      let ex = self.exists(&ex_goal, &n, &thy.refl(&sn)?)?;
      let step = self.disj2(&Term::mk_eq(&sn, &zero)?, &ex)?;
      let step = self.generalize(&n, &self.disch(&body(&n)?, &step)?)?;
      self.induct(&n, &body(&n)?, &base, &step)?
    };
    self
      .nums
      .as_deref_mut()
      .expect("built")
      .thms
      .insert("num_cases", num_cases);
    Ok(())
  }

  pub(crate) fn add_linear(&mut self) -> R<()> {
    self.add_num_cases()?;
    let thy = &self.thy;
    let o = self.ops()?;
    let nums = self.nums.as_deref().expect("built");
    let (ac, ring, bits) = (nums.ac.clone(), nums.ring.clone(), nums.bits.clone());
    let v = |s: &str| Self::nvar(s);
    let all = |vs: &[&str], th: Thm| -> R<Thm> {
      let mut th = th;
      for x in vs.iter().rev() {
        th = self.generalize(&v(x)?, &th)?;
      }
      Ok(th)
    };
    let law = |rules: &[Rule], vs: &[&str], src: &str| -> R<Thm> { all(vs, self.rewrite_eq(rules, &self.nt(src)?)?) };
    let zero = self.konst("num_zero")?;
    let (m, n, a, b, c, d) = (v("m")?, v("n")?, v("a")?, v("b")?, v("c")?, v("d")?);
    let mut out: Vec<(&'static str, Thm)> = vec![
      (
        "lin_same",
        law(
          &ring,
          &["a", "b", "x", "m", "n"],
          "num_add (num_add (num_mul a x) m) (num_add (num_mul b x) n) = num_add (num_mul (num_add a b) x) (num_add m n)",
        )?,
      ),
      (
        "lin_scale",
        law(
          &ring,
          &["c", "k", "x", "m"],
          "num_mul c (num_add (num_mul k x) m) = num_add (num_mul (num_mul c k) x) (num_mul c m)",
        )?,
      ),
      ("lin_atom", law(&bits, &["x"], "x = num_add (num_mul 1 x) 0")?),
      ("lin_suc", law(&bits, &["a"], "num_suc a = num_add a 1")?),
    ];

    // every m b. m <= b or suc b <= m
    let le_total = {
      let body = self.nt("every b. num_le m b or num_le (num_suc b) m")?;
      let base = {
        let th = self.le_intro(&zero, &b, &b, &self.sym(&self.lemma_at("add_0_left", &[&b])?)?)?;
        let goal = self.subst(&body, &m, &zero)?;
        let (_, lam) = goal.dest_comb().expect("every");
        let alt = rhs(&thy.beta(&Term::comb(lam, &b)?)?);
        let (_, r) = bin(&alt, "or").expect("or");
        self.generalize(&b, &self.disj1(&th, r)?)?
      };
      let step = {
        let ih = thy.assume(&body)?;
        let sm = o.suc(&m)?;
        let sb = o.suc(&b)?;
        let left_t = o.le(&sm, &b)?;
        let right_t = o.le(&sb, &sm)?;
        let w = v("lw")?;
        let e = v("le")?;
        let left = self.le_elim(&thy.assume(&o.le(&m, &b)?)?, &w, |h| {
          // h: b = m + w
          self.num_split(
            &w,
            &e,
            |hz| {
              let bm = thy.trans(
                &thy.trans(&h, &self.ap_term(&Term::comb(&o.add, &m)?, &hz)?)?,
                &self.lemma_at("add_zero", &[&m])?,
              )?; // b = m
              let eq = thy.trans(&self.ap_term(&o.suc, &self.sym(&bm)?)?, &self.sym(&self.lemma_at("add_zero", &[&sb])?)?)?; // suc m = suc b + 0
              self.disj2(&left_t, &self.le_intro(&sb, &sm, &zero, &eq)?)
            },
            |hs| {
              let b_eq = thy.trans(&h, &self.ap_term(&Term::comb(&o.add, &m)?, &hs)?)?; // b = m + suc e
              let shift = self.rewrite_eq(&ac, &Term::mk_eq(&rhs(&b_eq), &o.add(&sm, &e)?)?)?;
              self.disj1(&self.le_intro(&sm, &b, &e, &thy.trans(&b_eq, &shift)?)?, &right_t)
            },
          )
        })?;
        let right = self.le_elim(&thy.assume(&o.le(&sb, &m)?)?, &w, |h| {
          // h: m = suc b + w
          let s = self.ap_term(&o.suc, &h)?; // suc m = suc (suc b + w)
          let sw = o.suc(&w)?;
          let shift = self.rewrite_eq(&ac, &Term::mk_eq(&rhs(&s), &o.add(&sb, &sw)?)?)?;
          self.disj2(&left_t, &self.le_intro(&sb, &sm, &sw, &thy.trans(&s, &shift)?)?)
        })?;
        let th = self.disj_cases(&self.spec(&b, &ih)?, &left, &right)?;
        self.generalize(&m, &self.disch(&body, &self.generalize(&b, &th)?)?)?
      };
      self.induct(&m, &body, &base, &step)?
    };
    // every m b. not (m <= b) => suc b <= m
    let not_le = {
      let tot = self.spec(&b, &self.spec(&m, &le_total)?)?;
      let (l, r) = bin(tot.concl(), "or").expect("or");
      let nl = Term::comb(&o.not, l)?;
      let fls = self.mp(&self.not_elim(&thy.assume(&nl)?)?, &thy.assume(l)?)?;
      let th = self.disj_cases(&tot, &self.contr(r, &fls)?, &thy.assume(r)?)?;
      all(&["m", "b"], self.disch(&nl, &th)?)?
    };
    // every m n. m <= n and n <= m => m = n
    let le_antisym = {
      let hyp = self.nt("num_le m n and num_le n m")?;
      let h = thy.assume(&hyp)?;
      let (w1, w2, e) = (v("lw1")?, v("lw2")?, v("le")?);
      let goal = Term::mk_eq(&m, &n)?;
      let th = self.le_elim(&self.conjunct1(&h)?, &w1, |e1| {
        // e1: n = m + w1
        self.le_elim(&self.conjunct2(&h)?, &w2, |e2| {
          // e2: m = n + w2
          self.num_split(
            &w1,
            &e,
            |hz| {
              let nm = thy.trans(
                &thy.trans(&e1, &self.ap_term(&Term::comb(&o.add, &m)?, &hz)?)?,
                &self.lemma_at("add_zero", &[&m])?,
              )?;
              self.sym(&nm)
            },
            |hs| {
              let n_eq = thy.trans(&e1, &self.ap_term(&Term::comb(&o.add, &m)?, &hs)?)?; // n = m + suc e
              let m_eq = thy.trans(&e2, &self.ap_thm(&self.ap_term(&o.add, &n_eq)?, &w2)?)?; // m = (m + suc e) + w2
              let k = o.add(&e, &w2)?;
              let wrap = o.add(&m, &o.suc(&k)?)?;
              let shift = self.rewrite_eq(&ac, &Term::mk_eq(&rhs(&m_eq), &wrap)?)?;
              let bad = thy.trans(&m_eq, &shift)?; // m = m + suc (e + w2)
              let fls = self.mp(&self.not_elim(&self.lemma_at("no_wrap", &[&m, &k])?)?, &bad)?;
              self.contr(&goal, &fls)
            },
          )
        })
      })?;
      all(&["m", "n"], self.disch(&hyp, &th)?)?
    };
    // every a b c d. a <= b and c <= d => a + c <= b + d
    let le_add = {
      let hyp = self.nt("num_le a b and num_le c d")?;
      let h = thy.assume(&hyp)?;
      let (w1, w2) = (v("lw1")?, v("lw2")?);
      let th = self.le_elim(&self.conjunct1(&h)?, &w1, |e1| {
        self.le_elim(&self.conjunct2(&h)?, &w2, |e2| {
          let sum = thy.mk_comb(&self.ap_term(&o.add, &e1)?, &e2)?; // b + d = (a + w1) + (c + w2)
          let (ac_, ww) = (o.add(&a, &c)?, o.add(&w1, &w2)?);
          let shift = self.rewrite_eq(&ac, &Term::mk_eq(&rhs(&sum), &o.add(&ac_, &ww)?)?)?;
          self.le_intro(&ac_, &o.add(&b, &d)?, &ww, &thy.trans(&sum, &shift)?)
        })
      })?;
      all(&["a", "b", "c", "d"], self.disch(&hyp, &th)?)?
    };
    // every c a b. a <= b => c * a <= c * b
    let le_mul = {
      let hyp = o.le(&a, &b)?;
      let w = v("lw")?;
      let th = self.le_elim(&thy.assume(&hyp)?, &w, |e1| {
        let cb = self.ap_term(&Term::comb(&o.mul, &c)?, &e1)?; // c * b = c * (a + w)
        let (ca, cw) = (o.mul(&c, &a)?, o.mul(&c, &w)?);
        let dist = self.rewrite_eq(&ring, &Term::mk_eq(&rhs(&cb), &o.add(&ca, &cw)?)?)?;
        self.le_intro(&ca, &o.mul(&c, &b)?, &cw, &thy.trans(&cb, &dist)?)
      })?;
      all(&["c", "a", "b"], self.disch(&hyp, &th)?)?
    };
    out.extend([
      ("le_total", le_total),
      ("not_le", not_le),
      ("le_antisym", le_antisym),
      ("le_add", le_add),
      ("le_mul", le_mul),
    ]);
    let nums = self.nums.as_deref_mut().expect("built");
    for (name, th) in out {
      nums.thms.insert(name, th);
    }
    // Open every law about numbers once: instantiating it is then one rule.
    let num = Self::num_ty()?;
    let mut open = std::collections::BTreeMap::new();
    for (&name, th) in &self.nums.as_deref().expect("built").thms {
      let (mut th, mut vars) = (th.clone(), Vec::new());
      while let Some((q, lam)) = th.concl().dest_comb()
        && is_const(q, "forall")
        && let View::Abs(hint, ty) = lam.view()
        && *ty == num
      {
        let v = Term::free(hint, ty.clone())?;
        th = self.spec(&v, &th)?;
        vars.push(v);
      }
      if !vars.is_empty() {
        open.insert(name, (vars, th));
      }
    }
    self.nums.as_deref_mut().expect("built").open = open;
    Ok(())
  }

  // ---- normal form ----

  /// `k * x + rest` with `k` a numeral.
  fn dest_lin<'t>(&self, t: &'t Term) -> Option<(&'t Term, &'t Term, &'t Term)> {
    let (kx, rest) = bin(t, "num_add")?;
    let (k, x) = bin(kx, "num_mul")?;
    self.numeral_value_big(k)?;
    Some((k, x, rest))
  }

  /// The data of a normal form.
  fn form(&self, t: &Term) -> R<Form> {
    let mut terms = Vec::new();
    let mut t = t;
    while let Some((k, x, rest)) = self.dest_lin(t) {
      terms.push((x.clone(), BigInt::from(self.numeral_value_big(k).expect("numeral"))));
      t = rest;
    }
    let c = self
      .numeral_value_big(t)
      .ok_or(LogicError::Shape("linear: not a normal form"))?;
    Ok(Form { terms, c: c.into() })
  }

  /// `⊢ t = N`, `N` the linear normal form of `t`.
  pub(crate) fn lin_nf(&self, t: &Term) -> R<Thm> {
    let thy = &self.thy;
    let o = self.ops()?;
    if self.is_numeral(t) {
      return Ok(thy.refl(t)?);
    }
    let (h, args) = strip(t);
    match (h.view(), args.as_slice()) {
      (View::Const(c, _), [a, b]) if &**c == "num_add" => {
        let th = thy.mk_comb(&self.ap_term(&o.add, &self.lin_nf(a)?)?, &self.lin_nf(b)?)?;
        let (p, q) = bin(&rhs(&th), "num_add")
          .map(|(p, q)| (p.clone(), q.clone()))
          .expect("sum");
        Ok(thy.trans(&th, &self.lin_merge(&o, &p, &q)?)?)
      },
      (View::Const(c, _), [a, b]) if &**c == "num_mul" => {
        if self.is_numeral(a) {
          let nb = self.lin_nf(b)?;
          let th = self.ap_term(&Term::comb(&o.mul, a)?, &nb)?;
          return Ok(thy.trans(&th, &self.lin_scale(&o, a, &rhs(&nb))?)?);
        }
        if self.is_numeral(b) {
          let sw = self.lemma_at("mul_comm", &[a, b])?;
          return Ok(thy.trans(&sw, &self.lin_nf(&rhs(&sw))?)?);
        }
        let (na, nb) = (self.lin_nf(a)?, self.lin_nf(b)?);
        if self.is_numeral(&rhs(&na)) || self.is_numeral(&rhs(&nb)) {
          let th = thy.mk_comb(&self.ap_term(&o.mul, &na)?, &nb)?;
          return Ok(thy.trans(&th, &self.lin_nf(&rhs(&th))?)?);
        }
        self.lemma_at("lin_atom", &[t])
      },
      (View::Const(c, _), [a]) if &**c == "num_suc" => {
        let th = self.lemma_at("lin_suc", &[a])?;
        Ok(thy.trans(&th, &self.lin_nf(&rhs(&th))?)?)
      },
      _ => self.lemma_at("lin_atom", &[t]),
    }
  }

  /// `⊢ P + Q = N` for normal forms `P`, `Q`.
  fn lin_merge(&self, o: &Ops, p: &Term, q: &Term) -> R<Thm> {
    let thy = &self.thy;
    // `f k x (P' + Q') `: the head term `k * x + _` applied to a merge.
    let keep = |th: &Thm, kx: &Term, p2: &Term, q2: &Term| -> R<Thm> {
      let rest = self.lin_merge(o, p2, q2)?;
      Ok(thy.trans(th, &self.ap_term(&Term::comb(&o.add, kx)?, &rest)?)?)
    };
    match (self.dest_lin(p), self.dest_lin(q)) {
      (None, None) => self.num_eval(&o.add(p, q)?),
      (Some((k, x, p2)), Some((m, y, q2))) if term_cmp(x, y) == Ordering::Equal => {
        let th = self.lemma_at("lin_same", &[k, m, x, p2, q2])?; // = (k + m) * x + (P' + Q')
        let coef = self.ap_thm(&self.ap_term(&o.mul, &self.num_eval(&o.add(k, m)?)?)?, x)?;
        let rest = self.lin_merge(o, p2, q2)?;
        Ok(thy.trans(&th, &thy.mk_comb(&self.ap_term(&o.add, &coef)?, &rest)?)?)
      },
      (Some((k, x, p2)), other) if other.is_none_or(|(_, y, _)| term_cmp(x, y) == Ordering::Less) => {
        let kx = o.mul(k, x)?;
        keep(&self.lemma_at("add_assoc", &[&kx, p2, q])?, &kx, p2, q)
      },
      (_, Some((m, y, q2))) => {
        let my = o.mul(m, y)?;
        keep(&self.lemma_at("add_lcomm", &[p, &my, q2])?, &my, p, q2)
      },
      (Some(_), None) => unreachable!("covered by the guard"),
    }
  }

  /// `⊢ c * P = N` for a numeral `c` and a normal form `P`.
  fn lin_scale(&self, o: &Ops, c: &Term, p: &Term) -> R<Thm> {
    let thy = &self.thy;
    if self.numeral_value_big(c).is_some_and(|v| v.is_zero()) {
      return self.lemma_at("mul_0_left", &[p]);
    }
    let Some((k, x, p2)) = self.dest_lin(p) else {
      return self.num_eval(&o.mul(c, p)?);
    };
    let th = self.lemma_at("lin_scale", &[c, k, x, p2])?; // = (c * k) * x + c * P'
    let coef = self.ap_thm(&self.ap_term(&o.mul, &self.num_eval(&o.mul(c, k)?)?)?, x)?;
    let rest = self.lin_scale(o, c, p2)?;
    Ok(thy.trans(&th, &thy.mk_comb(&self.ap_term(&o.add, &coef)?, &rest)?)?)
  }

  // ---- facts and refutation ----

  /// `lin_facts` of `{t} ⊢ t`.
  pub(crate) fn assumed_facts(&self, t: &Term) -> R<Vec<Thm>> {
    self.number_facts.get(t, || {
      let mut out = Vec::new();
      self.lin_facts(&self.thy.assume(t)?, &mut out)?;
      Ok(out)
    })
  }

  /// `⊢ L <= R` facts (normal forms) that follow directly from `th`: its
  /// conjuncts that compare numbers, with `a < b` as `suc a <= b`, `a = b`
  /// as two facts, and `not (a <= b)` as `suc b <= a`.
  pub(crate) fn lin_facts(&self, th: &Thm, out: &mut Vec<Thm>) -> R<()> {
    let thy = &self.thy;
    let o = self.ops()?;
    let t = th.concl().clone();
    if bin(&t, "and").is_some() {
      self.lin_facts(&self.conjunct1(th)?, out)?;
      return self.lin_facts(&self.conjunct2(th)?, out);
    }
    let raw: Vec<Thm> = if bin(&t, "num_le").is_some() {
      vec![th.clone()]
    } else if let Some((a, b)) = bin(&t, "num_lt") {
      vec![thy.eq_mp(&self.unfold_lt(a, b)?, th)?]
    } else if let Some((a, b)) = t.dest_eq().filter(|(a, _)| a.ty() == &o.num) {
      let zero = self.konst("num_zero")?;
      let ab = thy.trans(&self.sym(th)?, &self.sym(&self.lemma_at("add_zero", &[a])?)?)?; // b = a + 0
      let ba = thy.trans(th, &self.sym(&self.lemma_at("add_zero", &[b])?)?)?; // a = b + 0
      vec![self.le_intro(a, b, &zero, &ab)?, self.le_intro(b, a, &zero, &ba)?]
    } else if let Some((n, inner)) = t.dest_comb()
      && is_const(n, "not")
    {
      if let Some((a, b)) = bin(inner, "num_le") {
        vec![self.mp(&self.lemma_at("not_le", &[a, b])?, th)?]
      } else if let Some((a, b)) = bin(inner, "num_lt") {
        let to = self.ap_term(&o.not, &self.unfold_lt(a, b)?)?; // not (a < b) = not (suc a <= b)
        let sa = o.suc(a)?;
        vec![self.mp(&self.lemma_at("not_le", &[&sa, b])?, &thy.eq_mp(&to, th)?)?]
      } else {
        Vec::new()
      }
    } else {
      Vec::new()
    };
    for f in raw {
      let (l, r) = bin(f.concl(), "num_le").expect("a <= fact");
      // A fact with numbers too large to write is of no use.
      let norm = too_big((|| -> R<Thm> {
        let conv = thy.mk_comb(&self.ap_term(&o.le, &self.lin_nf(l)?)?, &self.lin_nf(r)?)?;
        Ok(thy.eq_mp(&conv, &f)?)
      })())?;
      out.extend(norm);
    }
    Ok(())
  }

  /// `⊢ (a < b) = (suc a <= b)`.
  fn unfold_lt(&self, a: &Term, b: &Term) -> R<Thm> {
    let def = self.num_def("num_lt")?;
    self.unfold_def(&def, &self.konst("num_lt")?, &[a.clone(), b.clone()])
  }

  /// `R - L` for each normalised fact `L <= R`.
  fn diffs(&self, facts: &[Thm]) -> R<Vec<Form>> {
    facts
      .iter()
      .map(|f| {
        let (l, r) = bin(f.concl(), "num_le").expect("normalised fact");
        let (l, r) = (self.form(l)?, self.form(r)?);
        let mut terms = r.terms.clone();
        for (x, k) in l.terms {
          match terms.iter_mut().find(|(y, _)| *y == x) {
            Some((_, j)) => *j -= k,
            None => terms.push((x, -k)),
          }
        }
        Ok(Form { terms, c: r.c - l.c })
      })
      .collect()
  }

  /// Theory lemmas `⊢ l1 => not l2` and `⊢ l1 => l2 => not l3` for literals
  /// (a comparison or its negation) of two or three different `atoms` that
  /// contradict each other given `facts`, and no two of which already do:
  /// what lets the logical search combine comparisons it derives through
  /// rules (`every c. listed c => notice = 60`) or under `ought`
  /// (`a <= 2`, `b <= 2` and `a + b = 5`).
  pub(crate) fn lin_lemmas(&self, facts: &[Thm], atoms: &[Term]) -> R<Vec<Thm>> {
    let o = self.ops()?;
    let base = self.diffs(facts)?;
    // Each literal with its facts and their forms.
    let mut lits: Vec<(usize, Term, Vec<Thm>, Vec<Form>)> = Vec::new();
    for (i, a) in atoms.iter().enumerate() {
      for lit in [a.clone(), Term::comb(&o.not, a)?] {
        let fs = self.assumed_facts(&lit)?;
        if !fs.is_empty() {
          let forms = self.diffs(&fs)?;
          lits.push((i, lit, fs, forms));
        }
      }
    }
    // `⊢ l1 => … => not lk` when the chosen literals refute `facts`.
    let lemma = |chosen: &[usize]| -> R<Option<Thm>> {
      let forms: Vec<Form> = base
        .iter()
        .chain(chosen.iter().flat_map(|&c| &lits[c].3))
        .cloned()
        .collect();
      if farkas(&forms).is_none() {
        return Ok(None);
      }
      let all: Vec<Thm> = facts
        .iter()
        .chain(chosen.iter().flat_map(|&c| &lits[c].2))
        .cloned()
        .collect();
      let Some(fls) = self.lin_refute(&all)? else { return Ok(None) };
      let (&last, rest) = chosen.split_last().expect("literals");
      let mut th = self.not_intro(&self.disch(&lits[last].1, &fls)?)?;
      for &c in rest.iter().rev() {
        th = self.disch(&lits[c].1, &th)?;
      }
      Ok(Some(th))
    };
    let n = lits.len();
    let mut out = Vec::new();
    let mut clash = vec![vec![false; n]; n];
    for x in 0..n {
      for y in x + 1..n {
        if lits[x].0 != lits[y].0
          && out.len() < crate::budget::get().linear_lemmas
          && let Some(th) = lemma(&[x, y])?
        {
          clash[x][y] = true;
          out.push(th);
        }
      }
    }
    let mut checks = 0;
    for x in 0..n {
      for y in x + 1..n {
        if lits[x].0 == lits[y].0 || clash[x][y] {
          continue;
        }
        for z in y + 1..n {
          if out.len() >= crate::budget::get().linear_lemmas || checks >= crate::budget::get().linear_checks {
            return Ok(out);
          }
          if lits[z].0 == lits[x].0 || lits[z].0 == lits[y].0 || clash[x][z] || clash[y][z] {
            continue;
          }
          checks += 1;
          if let Some(th) = lemma(&[x, y, z])? {
            out.push(th);
          }
        }
      }
    }
    Ok(out)
  }

  /// `Γ ⊢ F` from normalised facts, when their linear combination is
  /// contradictory (and small enough to write down).
  pub(crate) fn lin_refute(&self, facts: &[Thm]) -> R<Option<Thm>> {
    if facts.is_empty() {
      return Ok(None);
    }
    let Some(mult) = farkas(&self.diffs(facts)?) else {
      return Ok(None);
    };
    let key: Certificate = facts
      .iter()
      .zip(&mult)
      .filter(|(_, c)| !c.is_zero())
      .map(|(f, c)| (c.clone(), f.concl().clone(), f.hyps().to_vec()))
      .collect();
    self
      .refutations
      .get(&key, || Ok(too_big(self.replay(facts, &mult))?.flatten()))
  }

  /// `lin_refute`, then with what holds because numbers are whole: a bound
  /// that the facts rule out over the fractions gives its opposite, one
  /// whole number further (`x <= 2` ruled out gives `3 <= x`), which may
  /// contradict them. So `2 * x = 7` and `2 * x = 2 * y + 1` are refuted.
  pub(crate) fn lin_refute_whole(&self, facts: &[Thm]) -> R<Option<Thm>> {
    if let Some(f) = self.lin_refute(facts)? {
      return Ok(Some(f));
    }
    let o = self.ops()?;
    let forms = self.diffs(facts)?;
    let mut unknowns: Vec<Term> = Vec::new();
    // The coefficients above 1 of each unknown, and the constants.
    let mut parts: Vec<(Term, BigUint)> = Vec::new();
    let mut constants: Vec<BigUint> = Vec::new();
    for f in &forms {
      if !constants.contains(f.c.magnitude()) {
        constants.push(f.c.magnitude().clone());
      }
      for (x, k) in f.terms.iter().filter(|(_, k)| !k.is_zero()) {
        if !unknowns.contains(x) {
          unknowns.push(x.clone());
        }
        let part = (x.clone(), k.magnitude().clone());
        if !part.1.is_one() && !parts.contains(&part) {
          parts.push(part);
        }
      }
    }
    // With every coefficient 1 the fractions already tell everything here.
    if parts.is_empty() || unknowns.len() > crate::budget::get().linear_unknowns {
      return Ok(None);
    }
    let mut tries: Vec<Term> = Vec::new();
    // `2 * x + 2 * y <= 7` gives `x + y <= 3`: its failure is tried.
    for f in &forms {
      let g = f.terms.iter().fold(BigInt::zero(), |g, (_, k)| g.gcd(k));
      if g <= BigInt::one() || f.c.is_multiple_of(&g) {
        continue;
      }
      let next = f.c.div_floor(&g) + BigInt::one();
      let side = |sign: Sign| -> R<Term> {
        let c = if next.sign() == sign {
          next.magnitude().clone()
        } else {
          BigUint::zero()
        };
        let mut t = self.numeral_big(&c)?;
        for (x, k) in f.terms.iter().filter(|(_, k)| k.sign() == sign) {
          let k = self.numeral_big((k / &g).magnitude())?;
          t = o.add(&o.mul(&k, x)?, &t)?;
        }
        Ok(t)
      };
      tries.push(o.le(&side(Sign::Plus)?, &side(Sign::Minus)?)?);
    }
    for x in &unknowns {
      for y in &unknowns {
        if x != y {
          tries.push(o.le(x, y)?);
        }
      }
    }
    for (x, k) in &parts {
      for c in constants.iter().take(crate::budget::get().linear_constants) {
        let t = o.le(x, &self.numeral_big(&(c / k))?)?;
        if !tries.contains(&t) {
          tries.push(t);
        }
      }
    }
    let mut facts = facts.to_vec();
    let mut cuts = 0;
    loop {
      let before = tries.len();
      let mut left = Vec::new();
      for t in tries {
        let mut with = facts.clone();
        with.extend(self.assumed_facts(&t)?);
        let Some(f) = self.lin_refute(&with)? else {
          left.push(t);
          continue;
        };
        self.lin_facts(&self.not_intro(&self.disch(&t, &f)?)?, &mut facts)?;
        if let Some(f) = self.lin_refute(&facts)? {
          return Ok(Some(f));
        }
        cuts += 1;
        if cuts == crate::budget::get().linear_cuts {
          return Ok(None);
        }
      }
      if left.len() == before {
        return Ok(None);
      }
      tries = left;
    }
  }

  /// The kernel replay of a certificate `mult` for `facts`.
  fn replay(&self, facts: &[Thm], mult: &[BigInt]) -> R<Option<Thm>> {
    let thy = &self.thy;
    let o = self.ops()?;
    // Σ c_i L_i <= Σ c_i R_i
    let mut sum: Option<Thm> = None;
    for (f, c) in facts.iter().zip(mult) {
      if c.is_zero() {
        continue;
      }
      let f = if c.is_one() {
        f.clone()
      } else {
        let (l, r) = bin(f.concl(), "num_le").expect("fact");
        let k = self.numeral_big(&c.magnitude().clone())?;
        self.mp(&self.lemma_at("le_mul", &[&k, l, r])?, f)?
      };
      sum = Some(match sum {
        None => f,
        Some(s) => {
          let (a, b) = bin(s.concl(), "num_le").expect("fact");
          let (c2, d) = bin(f.concl(), "num_le").expect("fact");
          self.mp(&self.lemma_at("le_add", &[a, b, c2, d])?, &self.conj(&s, &f)?)?
        },
      });
    }
    let sum = sum.ok_or(LogicError::Shape("linear: empty certificate"))?;
    let (l, r) = bin(sum.concl(), "num_le").expect("fact");
    let (nl, nr) = (self.lin_nf(l)?, self.lin_nf(r)?);
    let th = thy.eq_mp(&thy.mk_comb(&self.ap_term(&o.le, &nl)?, &nr)?, &sum)?; // LN <= RN
    let (ln, rn) = (rhs(&nl), rhs(&nr));
    let (lf, rf) = (self.form(&ln)?, self.form(&rn)?);
    // LN = RN + suc K, K = (c - 1) + Σ e_j x_j.
    let slack = BigUint::try_from(&lf.c - &rf.c - BigInt::one()).map_err(|_| LogicError::Shape("linear: certificate does not close"))?;
    let mut k = self.numeral_big(&slack)?;
    for (x, e) in &lf.terms {
      let diff = e
        - rf
          .terms
          .iter()
          .find(|(y, _)| y == x)
          .map_or_else(BigInt::zero, |(_, j)| j.clone());
      if let Ok(diff) = BigUint::try_from(diff)
        && !diff.is_zero()
      {
        k = o.add(&k, &o.mul(&self.numeral_big(&diff)?, x)?)?;
      }
    }
    let target = o.add(&rn, &o.suc(&k)?)?;
    let nt = self.lin_nf(&target)?;
    if rhs(&nt) != ln {
      return Err(LogicError::Shape("linear: certificate does not close"));
    }
    let to = thy.mk_comb(&self.ap_term(&o.le, &self.sym(&nt)?)?, &thy.refl(&rn)?)?; // (LN <= RN) = (RN + suc K <= RN)
    let bad = thy.eq_mp(&to, &th)?;
    Ok(Some(self.mp(&self.not_elim(&self.lemma_at("le_wrap", &[&rn, &k])?)?, &bad)?))
  }

  /// `a <= b`.
  pub(crate) fn num_le(&self, a: &Term, b: &Term) -> R<Term> {
    self.ops()?.le(a, b)
  }

  /// Whether these comparisons and negated comparisons exclude each other,
  /// decided without the kernel (`clash_proof` proves it). Terms arithmetic
  /// cannot take apart count as unknowns.
  pub(crate) fn clash(&self, literals: &[&Term]) -> bool {
    let key: Vec<Term> = literals.iter().map(|t| (*t).clone()).collect();
    let decide = || {
      let mut forms = Vec::new();
      for t in literals {
        self.literal_forms(t, &mut forms);
      }
      Ok(farkas(&forms).is_some())
    };
    self
      .clashes
      .get(&key, decide)
      .expect("deciding a clash never fails")
  }

  /// `⊢ l1 => … => not ln` for literals that `clash`.
  pub(crate) fn clash_proof(&self, literals: &[&Term]) -> R<Option<Thm>> {
    let mut facts = Vec::new();
    for t in literals {
      facts.extend(self.assumed_facts(t)?);
    }
    let Some(fls) = self.lin_refute(&facts)? else { return Ok(None) };
    let (last, rest) = literals.split_last().expect("at least one literal");
    let mut th = self.not_intro(&self.disch(last, &fls)?)?;
    for t in rest.iter().rev() {
      th = self.disch(t, &th)?;
    }
    Ok(Some(th))
  }

  /// `l1 => … => not ln`, what `clash_proof` proves.
  pub(crate) fn clash_term(&self, literals: &[&Term]) -> R<Term> {
    let (last, rest) = literals.split_last().expect("at least one literal");
    let mut t = Term::comb(&self.konst("not")?, last)?;
    for l in rest.iter().rev() {
      t = self.mk_binop("imp", l, &t)?;
    }
    Ok(t)
  }

  /// `⊢ a <= b => b <= a => a = b`.
  pub(crate) fn two_bounds(&self, a: &Term, b: &Term) -> R<Thm> {
    let (ab, ba) = (self.num_le(a, b)?, self.num_le(b, a)?);
    let both = self.conj(&self.thy.assume(&ab)?, &self.thy.assume(&ba)?)?;
    let eq = self.mp(&self.lemma_at("le_antisym", &[a, b])?, &both)?;
    self.disch(&ab, &self.disch(&ba, &eq)?)
  }

  /// `d >= 0` for each bound the literal `t` states.
  fn literal_forms(&self, t: &Term, out: &mut Vec<Form>) {
    let (t, holds) = match t.dest_comb() {
      Some((n, inner)) if is_const(n, "not") => (inner, false),
      _ => (t, true),
    };
    // `b - a - k`.
    let mut bound = |a: &Term, b: &Term, k: u8| {
      let mut f = Form {
        terms: Vec::new(),
        c: -BigInt::from(k),
      };
      self.add_to_form(b, &BigInt::one(), &mut f);
      self.add_to_form(a, &-BigInt::one(), &mut f);
      out.push(f);
    };
    if let Some((a, b)) = bin(t, "num_le") {
      if holds { bound(a, b, 0) } else { bound(b, a, 1) }
    } else if let Some((a, b)) = bin(t, "num_lt") {
      if holds { bound(a, b, 1) } else { bound(b, a, 0) }
    } else if let Some((a, b)) = t.dest_eq()
      && holds
    {
      bound(a, b, 0);
      bound(b, a, 0);
    }
  }

  /// Add `k * t` to `f`.
  fn add_to_form(&self, t: &Term, k: &BigInt, f: &mut Form) {
    if let Some(v) = self.numeral_value_big(t) {
      f.c += k * BigInt::from(v);
      return;
    }
    if let Some((a, b)) = bin(t, "num_add") {
      self.add_to_form(a, k, f);
      return self.add_to_form(b, k, f);
    }
    if let Some((a, b)) = bin(t, "num_mul") {
      for (c, x) in [(a, b), (b, a)] {
        if let Some(v) = self.numeral_value_big(c) {
          return self.add_to_form(x, &(k * BigInt::from(v)), f);
        }
      }
    }
    if let Some((s, x)) = t.dest_comb()
      && is_const(s, "num_suc")
    {
      f.c += k;
      return self.add_to_form(x, k, f);
    }
    match f.terms.iter_mut().find(|(y, _)| y == t) {
      Some((_, j)) => *j += k,
      None => f.terms.push((t.clone(), k.clone())),
    }
  }

  /// Whether `t` compares two numbers.
  pub(crate) fn is_comparison(&self, t: &Term) -> bool {
    bin(t, "num_le").is_some()
      || bin(t, "num_lt").is_some()
      || t
        .dest_eq()
        .is_some_and(|(a, _)| Self::num_ty().is_ok_and(|n| a.ty() == &n))
  }

  /// `Γ ⊢ goal` for a comparison or a negated comparison, from facts, by refutation.
  pub(crate) fn lin_prove(&self, facts: &[Thm], goal: &Term) -> R<Option<Thm>> {
    let o = self.ops()?;
    if let Some((n, inner)) = goal.dest_comb()
      && is_const(n, "not")
      && self.is_comparison(inner)
    {
      let mut more = facts.to_vec();
      more.extend(self.assumed_facts(inner)?);
      return match self.lin_refute_whole(&more)? {
        Some(f) => Ok(Some(self.not_intro(&self.disch(inner, &f)?)?)),
        None => Ok(None),
      };
    }
    if let Some((a, b)) = goal.dest_eq().filter(|_| self.is_comparison(goal)) {
      let (Some(x), Some(y)) = (self.lin_prove(facts, &o.le(a, b)?)?, self.lin_prove(facts, &o.le(b, a)?)?) else {
        return Ok(None);
      };
      return Ok(Some(self.mp(&self.lemma_at("le_antisym", &[a, b])?, &self.conj(&x, &y)?)?));
    }
    if !self.is_comparison(goal) {
      return Ok(None);
    }
    let neg = Term::comb(&o.not, goal)?;
    let mut more = facts.to_vec();
    more.extend(self.assumed_facts(&neg)?);
    match self.lin_refute_whole(&more)? {
      Some(f) => Ok(Some(self.ccontr(goal, &f)?)),
      None => Ok(None),
    }
  }
}
