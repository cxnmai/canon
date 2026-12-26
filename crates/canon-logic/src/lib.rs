//! Canon core library (L1): the bool theory **defined** from equality, following
//! HOL Light's `bool.ml`, and derived inference rules. Untrusted: every rule
//! here only calls the kernel, so a bug can make a rule fail or return the
//! wrong theorem, never an unsound one.
//!
//! Definitions (no axioms, no postulates):
//! ```text
//! T    = (\p:bool. p) = (\p:bool. p)
//! and = \p q. (\f:bool -> bool -> bool. f p q) = (\f. f T T)
//! => = \p q. (p and q) = p
//! !    = \P:'a -> bool. P = (\x. T)
//! ?    = \P:'a -> bool. every q. (every x. P x => q) => q
//! or = \p q. every r. (p => r) => (q => r) => r
//! F    = every p:bool. p
//! ~    = \p. p => F
//! ```

mod arith;
mod auto;
pub mod budget;
mod chance;
mod classical;
mod count;
mod defs;
mod deontic;
mod distinct;
pub mod english;
mod finite;
mod intuit;
mod linear;
mod num;
mod over_numbers;
mod rewrite;
mod schema;
mod tableau;
use canon_kernel::{KernelError, Term, Theory, Thm, Type, TypeKind, View};
use canon_syntax::{Assoc, Notation, ParseError, parse_term, parse_term_with, print_term, print_term_plain};
pub use chance::{Chances, RANDOM};
pub use count::{MAX_COUNT, Side};
pub use deontic::Deontic;
pub use finite::EnumType;
pub use num::Nums;
pub use rewrite::{Rule, term_cmp};
use std::cell::RefCell;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LogicError {
  Kernel(KernelError),
  Parse(ParseError),
  /// A rule was applied to a theorem or term of the wrong shape.
  Shape(&'static str),
  /// A formula Canon cannot handle yet, said for the reader.
  Unsupported(String),
}

impl From<KernelError> for LogicError {
  fn from(e: KernelError) -> Self {
    LogicError::Kernel(e)
  }
}

impl From<ParseError> for LogicError {
  fn from(e: ParseError) -> Self {
    LogicError::Parse(e)
  }
}

type R<T> = Result<T, LogicError>;

/// The bool theory: a kernel theory plus core notation and the definitional theorems.
pub struct Logic {
  pub thy: Theory,
  pub nota: Notation,
  defs: BTreeMap<&'static str, Thm>,
  /// User definitions (`define`), by constant name.
  user_defs: BTreeMap<String, Thm>,
  truth: Option<Thm>,
  /// Enumerated types defined with `new_enum`, by type name.
  enums: BTreeMap<String, EnumType>,
  /// `⊢ every p. p or not p`, tracked as the postulate `EXCLUDED_MIDDLE`.
  lem: Option<Thm>,
  /// The natural numbers, once `add_numbers` has built them.
  nums: Option<Box<Nums>>,
  /// Situations, once a file uses `ought`, `may` or `always`.
  deontic: Option<Box<Deontic>>,
  /// Cells and their weights, once a file uses chances.
  chances: Option<Box<Chances>>,
  /// What `prove` found.
  proofs: schema::Memo<schema::Question, Option<Thm>>,
  /// What `prove_arith` found.
  number_proofs: schema::Memo<schema::Question, Option<Thm>>,
  numeric: RefCell<arith::Numeric>,
  /// Derived rules proved once, and constants built once.
  schemas: schema::Schemas,
  /// `⊢ t = v` for closed arithmetic `num_eval` has computed.
  sums: schema::Memo<Term, Thm>,
  /// `lin_facts` of an assumption, by the statement assumed.
  number_facts: schema::Memo<Term, Vec<Thm>>,
  /// `Γ ⊢ F` from the facts of a certificate and their multipliers, or
  /// `None` when its numbers are too large to write.
  refutations: schema::Memo<linear::Certificate, Option<Thm>>,
  /// Whether literals `clash`.
  clashes: schema::Memo<Vec<Term>, bool>,
  /// `⊢ t = v` for closed terms `eval` has computed.
  values: schema::Memo<Term, Thm>,
}

/// (constant, definiens, notation to register after defining it)
const DEFS: [(&str, &str, Op); 8] = [
  ("T", "(\\p : bool. p) = (\\p : bool. p)", Op::None),
  (
    "and",
    "\\p : bool. \\q : bool. (\\f : bool -> bool -> bool. f p q) = (\\f : bool -> bool -> bool. f T T)",
    Op::Infix("and", 20, Assoc::Right),
  ),
  ("imp", "\\p : bool. \\q : bool. (p and q) = p", Op::Infix("=>", 5, Assoc::Right)),
  ("forall", "\\P : 'a -> bool. P = (\\x : 'a. T)", Op::Binder("every")),
  (
    "exists",
    "\\P : 'a -> bool. every q : bool. (every x : 'a. P x => q) => q",
    Op::Binder("some"),
  ),
  (
    "or",
    "\\p : bool. \\q : bool. every r : bool. (p => r) => (q => r) => r",
    Op::Infix("or", 15, Assoc::Right),
  ),
  ("F", "every p : bool. p", Op::None),
  ("not", "\\p : bool. p => F", Op::Prefix("not", 30)),
];

#[derive(Clone, Copy)]
enum Op {
  None,
  Infix(&'static str, u8, Assoc),
  Prefix(&'static str, u8),
  Binder(&'static str),
}

/// How many binders open the right side of the definition `c = rhs`.
fn lambdas(definition: &Term) -> usize {
  let mut n = 0;
  let mut body = definition.dest_eq().map(|(_, r)| r.clone());
  while let Some(Ok((_, inner))) = body.as_ref().and_then(|b| b.dest_abs("l")) {
    n += 1;
    body = Some(inner);
  }
  n
}

fn shape<T>(msg: &'static str) -> R<T> {
  Err(LogicError::Shape(msg))
}

/// Extend `theta` so that `pat[theta] == ty`.
fn match_type(pat: &Type, ty: &Type, theta: &mut BTreeMap<String, Type>) -> bool {
  match (pat.kind(), ty.kind()) {
    (TypeKind::Var(v), _) => match theta.get(&**v) {
      Some(b) => b == ty,
      None => {
        theta.insert(v.to_string(), ty.clone());
        true
      },
    },
    (TypeKind::App(p, ps), TypeKind::App(q, qs)) => p == q && ps.len() == qs.len() && ps.iter().zip(qs).all(|(a, b)| match_type(a, b, theta)),
    _ => false,
  }
}

impl Logic {
  /// Build the bool theory. Every definition goes through the kernel's
  /// `new_basic_definition`; nothing is postulated.
  pub fn new() -> R<Logic> {
    let mut l = Logic {
      thy: Theory::new(),
      nota: Notation::default(),
      defs: BTreeMap::new(),
      user_defs: BTreeMap::new(),
      truth: None,
      lem: None,
      enums: BTreeMap::new(),
      nums: None,
      deontic: None,
      chances: None,
      proofs: schema::Memo::default(),
      number_proofs: schema::Memo::default(),
      numeric: RefCell::default(),
      schemas: schema::Schemas::default(),
      sums: schema::Memo::default(),
      number_facts: schema::Memo::default(),
      refutations: schema::Memo::default(),
      clashes: schema::Memo::default(),
      values: schema::Memo::default(),
    };
    for (name, rhs, op) in DEFS {
      let rhs = parse_term(rhs, &l.thy, &l.nota)?;
      let th = l.thy.new_basic_definition(name, &rhs)?;
      l.defs.insert(name, th);
      match op {
        Op::None => {},
        Op::Infix(s, p, a) => l.nota.infix.push((s.into(), name.into(), p, a)),
        Op::Prefix(s, p) => l.nota.prefix.push((s.into(), name.into(), p)),
        Op::Binder(s) => l.nota.binders.push((s.into(), name.into())),
      }
      if name == "T" {
        l.truth = Some(l.prove_truth()?);
      }
    }
    Ok(l)
  }

  pub fn parse(&self, src: &str) -> R<Term> {
    Ok(parse_term(src, &self.thy, &self.nota)?)
  }

  /// Parse with declared free variables (bare `name` means `(name : ty)`).
  pub fn parse_with(&self, src: &str, frees: &[(String, Type)]) -> R<Term> {
    Ok(parse_term_with(src, &self.thy, &self.nota, frees)?)
  }

  pub fn print(&self, t: &Term) -> String {
    print_term(t, &self.thy, &self.nota)
  }

  /// `t` for people: no type annotations (so it may not parse back), and
  /// situations hidden as the file wrote them (`ought X`).
  pub fn print_plain(&self, t: &Term) -> String {
    print_term_plain(&self.uncount(&self.unlift(t)), &self.thy, &self.nota)
  }

  /// The definitional theorem `⊢ c = rhs` of a bool-theory constant.
  pub fn definition(&self, name: &str) -> Option<&Thm> {
    self.defs.get(name)
  }

  /// A bool-theory constant (`T`, `and`, `not`, ...) at its declared type.
  pub fn konst(&self, name: &str) -> R<Term> {
    self.schemas.constant(name, || self.new_konst(name))
  }

  fn new_konst(&self, name: &str) -> R<Term> {
    let ty = self
      .thy
      .const_type(name)
      .ok_or(LogicError::Shape("undeclared constant"))?;
    Ok(Term::constant(name, ty.clone())?)
  }

  // ---- basic equational rules ----

  /// `⊢ l = r` to `⊢ r = l`.
  pub fn sym(&self, th: &Thm) -> R<Thm> {
    let Some((l, r)) = th.concl().dest_eq() else {
      return shape("sym: not an equation");
    };
    let flip = self.schema("sym", l.ty(), |ty| {
      let (x, y) = (Term::free("x", ty.clone())?, Term::free("y", ty.clone())?);
      let xy = self.derive_sym(&self.thy.assume(&Term::mk_eq(&x, &y)?)?)?; // {x = y} ⊢ y = x
      let yx = self.derive_sym(&self.thy.assume(&Term::mk_eq(&y, &x)?)?)?; // {y = x} ⊢ x = y
      Ok((vec![x, y], self.thy.deduct_antisym(&yx, &xy)?)) // ⊢ (x = y) = (y = x)
    })?;
    Ok(self.thy.eq_mp(&self.instantiate(&flip, &[l, r])?, th)?)
  }

  fn derive_sym(&self, th: &Thm) -> R<Thm> {
    let Some((l, _)) = th.concl().dest_eq() else {
      return shape("sym: not an equation");
    };
    let eq = Term::constant("=", Type::fun(l.ty().clone(), Type::fun(l.ty().clone(), Type::bool())?)?)?;
    let t = &self.thy;
    let step = t.mk_comb(&t.refl(&eq)?, th)?; // (= l) = (= r)
    let step = t.mk_comb(&step, &t.refl(l)?)?; // (l = l) = (r = l)
    Ok(t.eq_mp(&step, &t.refl(l)?)?)
  }

  /// `⊢ x = y` to `⊢ f x = f y`.
  pub fn ap_term(&self, f: &Term, th: &Thm) -> R<Thm> {
    Ok(self.thy.mk_comb(&self.thy.refl(f)?, th)?)
  }

  /// `⊢ f = g` to `⊢ f x = g x`.
  pub fn ap_thm(&self, th: &Thm, x: &Term) -> R<Thm> {
    Ok(self.thy.mk_comb(th, &self.thy.refl(x)?)?)
  }

  /// `⊢ t = t'` contracting the redexes on the application spine of `t`:
  /// `(\x1 … xk. b) a1 … an` becomes `b[a1 … ak] a(k+1) … an`. Redexes that the
  /// contraction creates inside `b` are left alone, so `spec`, `unfold` and
  /// friends produce exactly the instance they promise even when an argument
  /// is itself a redex.
  pub fn head_beta(&self, t: &Term) -> R<Thm> {
    let thy = &self.thy;
    let Some((f, a)) = t.dest_comb() else {
      return Ok(thy.refl(t)?);
    };
    if matches!(f.view(), View::Abs(..)) {
      return Ok(thy.beta(t)?);
    }
    let fth = self.head_beta(f)?;
    let (_, f2) = fth.concl().dest_eq().expect("equation");
    if !matches!(f2.view(), View::Abs(..)) {
      return if f2 == f { Ok(thy.refl(t)?) } else { self.ap_thm(&fth, a) };
    }
    let step = self.ap_thm(&fth, a)?; // ⊢ f a = (\x. b) a
    let r = step.concl().dest_eq().expect("equation").1.clone();
    Ok(thy.trans(&step, &thy.beta(&r)?)?)
  }

  /// From `⊢ l = r`, reduce head redexes on the right: `⊢ l = r'`.
  fn beta_rhs(&self, th: &Thm) -> R<Thm> {
    let (_, r) = th
      .concl()
      .dest_eq()
      .ok_or(LogicError::Shape("beta_rhs: not an equation"))?;
    Ok(self.thy.trans(th, &self.head_beta(&r.clone())?)?)
  }

  /// `⊢ c a1 … an = body[a1 … an]` for a defined constant instance `c`.
  pub fn unfold(&self, c: &Term, args: &[Term]) -> R<Thm> {
    let View::Const(name, _) = c.view() else {
      return shape("unfold: not a constant");
    };
    let binders = self.defs.get(&**name).map_or(0, |def| lambdas(def.concl()));
    // Past the definition's own binders an argument could become a head whose
    // instance is a new redex, which only the direct derivation contracts.
    if args.is_empty() || args.len() > binders {
      return self.derive_unfold(c, args);
    }
    let general = self.schemas.unfolding(c, args.len(), || {
      let mut vars = Vec::with_capacity(args.len());
      let mut ty = c.ty();
      while vars.len() < args.len() {
        let (dom, cod) = ty.dest_fun().ok_or(KernelError::NotAFunction)?;
        vars.push(Term::free(&format!("u{}", vars.len()), dom.clone())?);
        ty = cod;
      }
      let th = self.derive_unfold(c, &vars)?;
      Ok((vars, th))
    })?;
    let args: Vec<&Term> = args.iter().collect();
    self.instantiate(&general, &args)
  }

  fn derive_unfold(&self, c: &Term, args: &[Term]) -> R<Thm> {
    let View::Const(name, ty) = c.view() else {
      return shape("unfold: not a constant");
    };
    let def = self
      .defs
      .get(&**name)
      .ok_or(LogicError::Shape("unfold: not a bool-theory definition"))?;
    let generic = self.thy.const_type(name).expect("defined");
    let mut theta = BTreeMap::new();
    if !match_type(generic, ty, &mut theta) {
      return shape("unfold: not an instance");
    }
    let theta: Vec<(&str, Type)> = theta.iter().map(|(k, v)| (k.as_str(), v.clone())).collect();
    let mut th = self.thy.inst_type(&theta, def)?;
    for a in args {
      th = self.beta_rhs(&self.ap_thm(&th, a)?)?;
    }
    Ok(th)
  }

  /// Unfold the head constant of `t` applied to its arguments.
  fn unfold_head(&self, t: &Term) -> R<Thm> {
    let mut args = Vec::new();
    let mut head = t;
    while let Some((f, x)) = head.dest_comb() {
      args.push(x.clone());
      head = f;
    }
    args.reverse();
    self.unfold(head, &args)
  }

  // ---- truth ----

  fn prove_truth(&self) -> R<Thm> {
    let def = &self.defs["T"]; // ⊢ T = ((\p. p) = (\p. p))
    let (_, rhs) = def.concl().dest_eq().expect("definition");
    let (id, _) = rhs.dest_eq().expect("definiens is an equation");
    Ok(self.thy.eq_mp(&self.sym(def)?, &self.thy.refl(id)?)?)
  }

  /// `⊢ T`.
  pub fn truth(&self) -> &Thm {
    self.truth.as_ref().expect("built in new()")
  }

  /// `⊢ p = T` to `⊢ p`.
  pub fn eqt_elim(&self, th: &Thm) -> R<Thm> {
    let Some((p, t)) = th.concl().dest_eq().filter(|(p, _)| p.ty().is_bool()) else {
      return self.derive_eqt_elim(th);
    };
    if t != self.truth().concl() {
      return self.derive_eqt_elim(th);
    }
    let drop_t = self.schema("eqt_elim", &Type::bool(), |ty| {
      let p = Term::free("p", ty.clone())?;
      let pt = Term::mk_eq(&p, self.truth().concl())?;
      let to = self.derive_eqt_elim(&self.thy.assume(&pt)?)?; // {p = T} ⊢ p
      let from = self.derive_eqt_intro(&self.thy.assume(&p)?)?; // {p} ⊢ p = T
      Ok((vec![p], self.thy.deduct_antisym(&from, &to)?)) // ⊢ (p = T) = p
    })?;
    Ok(self.thy.eq_mp(&self.instantiate(&drop_t, &[p])?, th)?)
  }

  fn derive_eqt_elim(&self, th: &Thm) -> R<Thm> {
    Ok(self.thy.eq_mp(&self.sym(th)?, self.truth())?)
  }

  /// `Γ ⊢ p` to `Γ ⊢ p = T`.
  pub fn eqt_intro(&self, th: &Thm) -> R<Thm> {
    let add_t = self.schema("eqt_intro", &Type::bool(), |ty| {
      let p = Term::free("p", ty.clone())?;
      let pt = Term::mk_eq(&p, self.truth().concl())?;
      let to = self.derive_eqt_intro(&self.thy.assume(&p)?)?; // {p} ⊢ p = T
      let from = self.derive_eqt_elim(&self.thy.assume(&pt)?)?; // {p = T} ⊢ p
      Ok((vec![p], self.thy.deduct_antisym(&from, &to)?)) // ⊢ p = (p = T)
    })?;
    Ok(
      self
        .thy
        .eq_mp(&self.instantiate(&add_t, &[th.concl()])?, th)?,
    )
  }

  fn derive_eqt_intro(&self, th: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let p = th.concl().clone();
    let th1 = thy.deduct_antisym(&thy.assume(&p)?, self.truth())?; // {p} ⊢ p = T
    self.prove_hyp(th, &th1)
  }

  /// From `Γ ⊢ p` and `Δ ⊢ q`, get `Γ ∪ (Δ − {p}) ⊢ q`.
  pub fn prove_hyp(&self, th1: &Thm, th2: &Thm) -> R<Thm> {
    let thy = &self.thy;
    Ok(thy.eq_mp(&thy.deduct_antisym(th1, th2)?, th1)?)
  }

  // ---- conjunction ----

  /// `⊢ p` and `⊢ q` to `⊢ p and q`.
  pub fn conj(&self, th1: &Thm, th2: &Thm) -> R<Thm> {
    let both = self.schema("conj", &Type::bool(), |ty| {
      let (p, q) = (Term::free("p", ty.clone())?, Term::free("q", ty.clone())?);
      let to = self.derive_conj(&self.thy.assume(&p)?, &self.thy.assume(&q)?)?; // {p, q} ⊢ p and q
      let from = self.derive_conjunct(&self.thy.assume(to.concl())?, false)?; // {p and q} ⊢ q
      Ok((vec![p, q], self.thy.deduct_antisym(&from, &to)?)) // {p} ⊢ q = (p and q)
    })?;
    let step = self.instantiate(&both, &[th1.concl(), th2.concl()])?;
    Ok(self.thy.eq_mp(&self.prove_hyp(th1, &step)?, th2)?)
  }

  fn derive_conj(&self, th1: &Thm, th2: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let and = self.konst("and")?;
    let goal = Term::comb(&Term::comb(&and, th1.concl())?, th2.concl())?;
    let pth = self.unfold_head(&goal)?; // ⊢ p and q = ((\f. f p q) = (\f. f T T))
    let f = Term::free("f", self.thy.const_type("and").expect("defined").clone())?;
    let lhs = thy.mk_comb(&self.ap_term(&f, &self.eqt_intro(th1)?)?, &self.eqt_intro(th2)?)?; // f p q = f T T
    let lam = thy.abs(&f, &lhs)?;
    Ok(thy.eq_mp(&self.sym(&pth)?, &lam)?)
  }

  fn conjunct(&self, th: &Thm, first: bool) -> R<Thm> {
    let Some((p, q)) = Self::dest_op(th.concl(), "and") else {
      return self.derive_conjunct(th, first);
    };
    let pick = self.schema(if first { "conjunct1" } else { "conjunct2" }, &Type::bool(), |ty| {
      let (p, q) = (Term::free("p", ty.clone())?, Term::free("q", ty.clone())?);
      let both = self.thy.assume(&self.mk_binop("and", &p, &q)?)?;
      Ok((vec![p, q], self.derive_conjunct(&both, first)?)) // {p and q} ⊢ p (or q)
    })?;
    self.prove_hyp(th, &self.instantiate(&pick, &[p, q])?)
  }

  fn derive_conjunct(&self, th: &Thm, first: bool) -> R<Thm> {
    let thy = &self.thy;
    let pth = self.unfold_head(th.concl())?;
    let lam_eq = thy.eq_mp(&pth, th)?; // ⊢ (\f. f p q) = (\f. f T T)
    let selector = if first {
      self.parse("\\a : bool. \\b : bool. a")?
    } else {
      self.parse("\\a : bool. \\b : bool. b")?
    };
    let applied = self.ap_thm(&lam_eq, &selector)?;
    let (l, r) = applied.concl().dest_eq().expect("equation");
    let (l, r) = (l.clone(), r.clone());
    // (\f. f p q) sel  →  sel p q  →  p (or q), contracting exactly these redexes.
    let select = |t: &Term| -> R<Thm> {
      let step = thy.beta(t)?;
      let r = step.concl().dest_eq().expect("equation").1.clone();
      Ok(thy.trans(&step, &self.head_beta(&r)?)?)
    };
    let (left, right) = (select(&l)?, select(&r)?);
    let th = thy.trans(&thy.trans(&self.sym(&left)?, &applied)?, &right)?; // ⊢ p = T
    self.eqt_elim(&th)
  }

  /// `⊢ p and q` to `⊢ p`.
  pub fn conjunct1(&self, th: &Thm) -> R<Thm> {
    self.conjunct(th, true)
  }

  /// `⊢ p and q` to `⊢ q`.
  pub fn conjunct2(&self, th: &Thm) -> R<Thm> {
    self.conjunct(th, false)
  }

  // ---- implication ----

  /// `⊢ p => q` and `⊢ p` to `⊢ q` (modus ponens).
  pub fn mp(&self, imp: &Thm, th: &Thm) -> R<Thm> {
    let Some((p, q)) = Self::dest_imp(imp.concl()).filter(|(p, _)| *p == th.concl()) else {
      return self.derive_mp(imp, th);
    };
    let detach = self.schema("mp", &Type::bool(), |ty| {
      let thy = &self.thy;
      let (p, q) = (Term::free("p", ty.clone())?, Term::free("q", ty.clone())?);
      let pq = thy.assume(&self.mk_binop("imp", &p, &q)?)?;
      let to = self.derive_mp(&pq, &thy.assume(&p)?)?; // {p => q, p} ⊢ q
      let from = self.derive_disch(&p, &thy.assume(&q)?)?; // {q} ⊢ p => q
      Ok((vec![p, q], thy.deduct_antisym(&from, &to)?)) // {p} ⊢ (p => q) = q
    })?;
    let step = self.instantiate(&detach, &[p, q])?;
    Ok(self.thy.eq_mp(&self.prove_hyp(th, &step)?, imp)?)
  }

  fn derive_mp(&self, imp: &Thm, th: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let pth = self.unfold_head(imp.concl())?; // ⊢ (p => q) = ((p and q) = p)
    let eq = thy.eq_mp(&pth, imp)?; // ⊢ (p and q) = p
    let pq = thy.eq_mp(&self.sym(&eq)?, th)?; // ⊢ p and q
    self.conjunct2(&pq)
  }

  /// `Γ ⊢ q` to `Γ − {p} ⊢ p => q` (discharge an assumption).
  pub fn disch(&self, p: &Term, th: &Thm) -> R<Thm> {
    if !p.ty().is_bool() {
      return self.derive_disch(p, th);
    }
    let thy = &self.thy;
    let fold = self.schema("disch", &Type::bool(), |ty| {
      let (p, q) = (Term::free("p", ty.clone())?, Term::free("q", ty.clone())?);
      let def = self.unfold_head(&self.mk_binop("imp", &p, &q)?)?; // ⊢ (p => q) = ((p and q) = p)
      Ok((vec![p, q], self.sym(&def)?))
    })?;
    let both = self.conj(&thy.assume(p)?, th)?; // {p} ∪ Γ ⊢ p and q
    let left = self.conjunct1(&thy.assume(both.concl())?)?; // {p and q} ⊢ p
    let eq = thy.deduct_antisym(&both, &left)?; // Γ − {p} ⊢ (p and q) = p
    Ok(thy.eq_mp(&self.instantiate(&fold, &[p, th.concl()])?, &eq)?)
  }

  fn derive_disch(&self, p: &Term, th: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let imp = self.konst("imp")?;
    let goal = Term::comb(&Term::comb(&imp, p)?, th.concl())?;
    let pth = self.unfold_head(&goal)?; // ⊢ (p => q) = ((p and q) = p)
    let th1 = self.conj(&thy.assume(p)?, th)?; // {p} ∪ Γ ⊢ p and q
    let and_pq = th1.concl().clone();
    let th2 = self.conjunct1(&thy.assume(&and_pq)?)?; // {p and q} ⊢ p
    let eq = thy.deduct_antisym(&th1, &th2)?; // Γ − {p} ⊢ (p and q) = p
    Ok(thy.eq_mp(&self.sym(&pth)?, &eq)?)
  }

  // ---- universal quantifier ----

  /// `Γ ⊢ p` to `Γ ⊢ every x. p`, if `x` is not free in Γ.
  pub fn generalize(&self, x: &Term, th: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let eq = thy.abs(x, &self.eqt_intro(th)?)?; // Γ ⊢ (\x. p) = (\x. T)
    let (lam, _) = eq.concl().dest_eq().expect("equation");
    let forall = Term::constant("forall", Type::fun(lam.ty().clone(), Type::bool())?)?;
    let goal = Term::comb(&forall, lam)?;
    let pth = self.unfold_head(&goal)?; // ⊢ (every x. p) = ((\x. p) = (\x. T))
    Ok(thy.eq_mp(&self.sym(&pth)?, &eq)?)
  }

  /// `Γ ⊢ every x. p` to `Γ ⊢ p[t/x]`.
  pub fn spec(&self, t: &Term, th: &Thm) -> R<Thm> {
    let Some((q, p)) = th.concl().dest_comb() else {
      return self.derive_spec(t, th);
    };
    if !matches!(q.view(), View::Const(c, _) if &**c == "forall") {
      return self.derive_spec(t, th);
    }
    let thy = &self.thy;
    let at = self.schema("spec", t.ty(), |ty| {
      let p = Term::free("p", Type::fun(ty.clone(), Type::bool())?)?;
      let x = Term::free("x", ty.clone())?;
      let forall = Term::constant("forall", Type::fun(p.ty().clone(), Type::bool())?)?;
      let all = thy.assume(&Term::comb(&forall, &p)?)?;
      let at = self.derive_spec(&x, &all)?; // {every p} ⊢ p x
      Ok((vec![p, x], at))
    })?;
    let pt = self.prove_hyp(th, &self.instantiate(&at, &[p, t])?)?; // Γ ⊢ P t
    let red = self.head_beta(pt.concl())?; // ⊢ P t = p[t/x]
    Ok(thy.eq_mp(&red, &pt)?)
  }

  fn derive_spec(&self, t: &Term, th: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let pth = self.unfold_head(th.concl())?; // ⊢ (!P) = (P = \x. T)
    let eq = thy.eq_mp(&pth, th)?; // ⊢ P = (\x. T)
    let at = self.beta_rhs(&self.ap_thm(&eq, t)?)?; // ⊢ P t = T
    let pt = self.eqt_elim(&at)?; // ⊢ P t
    let red = self.head_beta(pt.concl())?; // ⊢ P t = p[t/x]
    Ok(thy.eq_mp(&red, &pt)?)
  }

  // ---- helpers ----

  /// A variable named like `base` (primed as needed) that is free in none of `avoid`.
  fn fresh(&self, base: &str, ty: &Type, avoid: &[&Term]) -> R<Term> {
    let mut used = std::collections::BTreeSet::new();
    for t in avoid {
      t.free_vars(&mut used);
    }
    let mut name = base.to_owned();
    while used.iter().any(|(n, _)| **n == *name) {
      name.push('\'');
    }
    Ok(Term::free(&name, ty.clone())?)
  }

  /// `c l r` for a binary bool-theory constant `c` (`and`, `or`, `imp`).
  pub fn mk_binop(&self, c: &str, l: &Term, r: &Term) -> R<Term> {
    Ok(Term::comb(&Term::comb(&self.konst(c)?, l)?, r)?)
  }

  /// Split `a => b`.
  fn dest_imp(t: &Term) -> Option<(&Term, &Term)> {
    Self::dest_op(t, "imp")
  }

  /// Split `a op b` for the binary constant `op`.
  fn dest_op<'t>(t: &'t Term, op: &str) -> Option<(&'t Term, &'t Term)> {
    let (f, b) = t.dest_comb()?;
    let (head, a) = f.dest_comb()?;
    matches!(head.view(), View::Const(n, _) if &**n == op).then_some((a, b))
  }

  /// Open the body of a quantified formula `c (\x. body)` with variable `v`.
  fn open_binder(t: &Term, v: &str) -> R<Term> {
    let (_, lam) = t
      .dest_comb()
      .ok_or(LogicError::Shape("not a quantified formula"))?;
    match lam.dest_abs(v) {
      Some(r) => Ok(r?.1),
      None => shape("not a quantified formula"),
    }
  }

  // ---- existential quantifier ----

  /// From `Γ ⊢ p[t/x]`, prove `Γ ⊢ some x. p`, where `ex` is the goal `some x. p`.
  pub fn exists(&self, ex: &Term, t: &Term, th: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let pth = self.unfold_head(ex)?; // ⊢ (?P) = (every q. (every x. P x => q) => q)
    let (_, rhs) = pth.concl().dest_eq().expect("equation");
    let mut avoid: Vec<&Term> = th.hyps().iter().collect();
    avoid.push(ex);
    let q = self.fresh("q", &Type::bool(), &avoid)?;
    let View::Free(qn, _) = q.view() else {
      unreachable!("fresh gives a variable")
    };
    let body = Self::open_binder(rhs, qn)?; // (every x. P x => q) => q
    let (a, _) = Self::dest_imp(&body).ok_or(LogicError::Shape("exists: definition shape"))?;
    let pt_imp_q = self.spec(t, &thy.assume(a)?)?; // {A} ⊢ P t => q, with P t a redex
    let (pt, _) = Self::dest_imp(pt_imp_q.concl()).ok_or(LogicError::Shape("exists: spec shape"))?;
    let pt_th = thy.eq_mp(&self.sym(&self.head_beta(pt)?)?, th)?; // Γ ⊢ P t
    let got_q = self.mp(&pt_imp_q, &pt_th)?; // Γ ∪ {A} ⊢ q
    let all = self.generalize(&q, &self.disch(a, &got_q)?)?;
    Ok(thy.eq_mp(&self.sym(&pth)?, &all)?)
  }

  /// From `Δ ⊢ some x. p` and `Γ ∪ {p[v/x]} ⊢ q`, where `v` is not free in Γ, `q`
  /// or the existential, prove `Γ ∪ Δ ⊢ q`.
  pub fn choose(&self, v: &Term, ex_th: &Thm, th: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let q = th.concl();
    let pth = self.unfold_head(ex_th.concl())?;
    let all = thy.eq_mp(&pth, ex_th)?; // ⊢ every q'. (every x. P x => q') => q'
    let inst = self.spec(q, &all)?; // ⊢ (every x. P x => q) => q
    let (a, _) = Self::dest_imp(inst.concl()).ok_or(LogicError::Shape("choose: shape"))?;
    // a = every x. P x => q; its instance at v has the redex P v as antecedent.
    let a_v = Self::open_binder(
      a,
      match v.view() {
        View::Free(n, _) => n,
        _ => return shape("choose: not a variable"),
      },
    )?;
    let (pv, _) = Self::dest_imp(&a_v).ok_or(LogicError::Shape("choose: shape"))?;
    let red = self.head_beta(pv)?; // ⊢ P v = p[v/x]
    let (_, p_v) = red.concl().dest_eq().expect("equation");
    let d = self.disch(p_v, th)?; // Γ ⊢ p[v/x] => q
    let imp = self.konst("imp")?;
    let conv = thy.mk_comb(&self.ap_term(&imp, &red)?, &thy.refl(q)?)?; // (P v => q) = (p[v] => q)
    let d = thy.eq_mp(&self.sym(&conv)?, &d)?; // Γ ⊢ P v => q
    let all_v = self.generalize(v, &d)?; // Γ ⊢ every v. P v => q
    self.mp(&inst, &all_v)
  }

  // ---- disjunction ----

  fn disj(&self, th: &Thm, other: &Term, left: bool) -> R<Thm> {
    let thy = &self.thy;
    let (p, q) = if left {
      (th.concl().clone(), other.clone())
    } else {
      (other.clone(), th.concl().clone())
    };
    let goal = self.mk_binop("or", &p, &q)?;
    let pth = self.unfold_head(&goal)?; // ⊢ (p or q) = (every r. (p => r) => (q => r) => r)
    let mut avoid: Vec<&Term> = th.hyps().iter().collect();
    avoid.push(&goal);
    let r = self.fresh("r", &Type::bool(), &avoid)?;
    let (pr, qr) = (self.mk_binop("imp", &p, &r)?, self.mk_binop("imp", &q, &r)?);
    let mine = if left { &pr } else { &qr };
    let got_r = self.mp(&thy.assume(mine)?, th)?; // {mine} ∪ Γ ⊢ r
    let body = self.disch(&pr, &self.disch(&qr, &got_r)?)?;
    let all = self.generalize(&r, &body)?;
    Ok(thy.eq_mp(&self.sym(&pth)?, &all)?)
  }

  /// `Γ ⊢ p` to `Γ ⊢ p or q`.
  pub fn disj1(&self, th: &Thm, q: &Term) -> R<Thm> {
    self.disj(th, q, true)
  }

  /// `Γ ⊢ q` to `Γ ⊢ p or q`.
  pub fn disj2(&self, p: &Term, th: &Thm) -> R<Thm> {
    self.disj(th, p, false)
  }

  /// From `Γ ⊢ p or q`, `Δ1 ∪ {p} ⊢ r` and `Δ2 ∪ {q} ⊢ r`, prove `Γ ∪ Δ1 ∪ Δ2 ⊢ r`.
  pub fn disj_cases(&self, or_th: &Thm, left: &Thm, right: &Thm) -> R<Thm> {
    let thy = &self.thy;
    let pth = self.unfold_head(or_th.concl())?;
    let all = thy.eq_mp(&pth, or_th)?;
    let r = left.concl();
    let inst = self.spec(r, &all)?; // (p => r) => (q => r) => r
    let (pr, rest) = Self::dest_imp(inst.concl()).ok_or(LogicError::Shape("disj_cases: shape"))?;
    let (qr, _) = Self::dest_imp(rest).ok_or(LogicError::Shape("disj_cases: shape"))?;
    let (p, _) = Self::dest_imp(pr).expect("implication");
    let (q, _) = Self::dest_imp(qr).expect("implication");
    let step = self.mp(&inst, &self.disch(p, left)?)?;
    self.mp(&step, &self.disch(q, right)?)
  }

  // ---- negation and falsity ----

  /// `Γ ⊢ not p` to `Γ ⊢ p => F`.
  pub fn not_elim(&self, th: &Thm) -> R<Thm> {
    Ok(self.thy.eq_mp(&self.unfold_head(th.concl())?, th)?)
  }

  /// `Γ ⊢ p => F` to `Γ ⊢ not p`.
  pub fn not_intro(&self, th: &Thm) -> R<Thm> {
    let (p, _) = Self::dest_imp(th.concl()).ok_or(LogicError::Shape("not_intro: not an implication"))?;
    let goal = Term::comb(&self.konst("not")?, p)?;
    Ok(self.thy.eq_mp(&self.sym(&self.unfold_head(&goal)?)?, th)?)
  }

  /// `Γ ⊢ F` to `Γ ⊢ t` (ex falso).
  pub fn contr(&self, t: &Term, th: &Thm) -> R<Thm> {
    let all = self.thy.eq_mp(&self.unfold_head(th.concl())?, th)?; // Γ ⊢ every p. p
    self.spec(t, &all)
  }
}
