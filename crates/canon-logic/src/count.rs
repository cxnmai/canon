//! Counting: `count x. (p x) <= 2`.
//!
//! `count` is a placeholder constant, as `chance` is: it only lets the parser
//! read the comparison. [`Logic::count`] turns each comparison with a numeral
//! into a definition applied to the property, `count·le·2 (\x. p x)`, whose
//! body says it with quantifiers and identity: at least `k` things have a
//! property when there are `k` things, no two the same, that have it. At most
//! `k` do when of any `k + 1` that do, two are the same; or, saying as much,
//! when some `k` things are all there are. So counting needs no arithmetic
//! and postulates nothing. [`Logic::uncount`] restores the comparison for
//! display.
//!
//! The two ways of saying "at most" differ a lot in how hard they are to work
//! with, and so do their denials, the ways of saying "at least". [`Side`]
//! picks the one that names things where the statement is assumed: in a
//! premise, or in the denial of a goal.

use crate::{Logic, LogicError, R};
use canon_kernel::{Term, Thm, Type, View};

const COUNT: &str = "count";

/// Charge generated clauses before allocating. A cover is linear while
/// naming mutually different witnesses requires every unordered pair.
pub(crate) fn check_expansion(kind: &str, n: u128, pairs: bool) -> R<()> {
  let mut work = n;
  if pairs {
    work = work.saturating_add(n.saturating_mul(n.saturating_sub(1)) / 2);
  }
  let budget = match std::env::var("CANON_EXPANSION_TERMS") {
    Ok(s) => s
      .parse::<usize>()
      .map_err(|_| LogicError::Unsupported("CANON_EXPANSION_TERMS must be a nonnegative integer".into()))?,
    Err(_) => 2048,
  };
  if work > budget as u128 || n >= u128::from(canon_kernel::MAX_DEPTH) {
    return Err(LogicError::Unsupported(format!(
      "{kind} expansion exceeds the generated term budget ({budget}, CANON_EXPANSION_TERMS) or kernel depth"
    )));
  }
  Ok(())
}

/// Keep generated conjunctions and disjunctions shallow.
pub(crate) fn join(xs: &[String], op: &str) -> String {
  if xs.len() <= 1 {
    return xs.join(op);
  }
  let (a, b) = xs.split_at(xs.len() / 2);
  format!("({}{}{})", join(a, op), op, join(b, op))
}

/// The most choices of things tried one by one to evaluate a count.
const MAX_TRIES: u128 = 300;

/// The comparisons: the name in a definition, and whether the count comes
/// second in the core term (`count > k` is `num_lt k count`).
const EQ: &str = "eq";
const LE: &str = "le";
const LT: &str = "lt";
const GE: &str = "ge";
const GT: &str = "gt";

/// The property counted by `count x. (…)`.
fn counted(t: &Term) -> Option<&Term> {
  let (f, p) = t.dest_comb()?;
  matches!(f.view(), View::Const(c, _) if &**c == COUNT).then_some(p)
}

/// `a op b` for the comparisons counting takes.
fn comparison(t: &Term) -> Option<(&str, &Term, &Term)> {
  let (f, b) = t.dest_comb()?;
  let (op, a) = f.dest_comb()?;
  let View::Const(c, _) = op.view() else { return None };
  matches!(&**c, "=" | "num_le" | "num_lt").then_some((c, a, b))
}

/// A counting comparison: its operator, the property and the number.
fn claim(t: &Term) -> Option<(&'static str, &Term, u128)> {
  let (op, a, b) = comparison(t)?;
  if let (Some(p), Some(k)) = (counted(a), canon_syntax::numeral_value(b)) {
    let op = match op {
      "=" => EQ,
      "num_le" => LE,
      _ => LT,
    };
    return Some((op, p, k));
  }
  let (Some(p), Some(k)) = (counted(b), canon_syntax::numeral_value(a)) else {
    return None;
  };
  let op = match op {
    "=" => EQ,
    "num_le" => GE,
    _ => GT,
  };
  Some((op, p, k))
}

/// Where a statement is: assumed (as a premise is), denied (as a goal is,
/// when the search for its proof starts), or both, as under `=`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Side {
  Assumed,
  Denied,
  Both,
}

impl Side {
  fn flip(self) -> Side {
    match self {
      Side::Assumed => Side::Denied,
      Side::Denied => Side::Assumed,
      Side::Both => Side::Both,
    }
  }

  fn tag(self) -> &'static str {
    match self {
      Side::Assumed => "a",
      Side::Denied => "d",
      Side::Both => "b",
    }
  }
}

/// The operator and number a definition's name records.
pub(crate) fn decode(name: &str) -> Option<(&str, u128)> {
  let mut parts = name.strip_prefix("count·")?.split('·');
  Some((parts.next()?, parts.next()?.parse().ok()?))
}

/// "At least `k` things have the property `p`", in core notation.
fn at_least(k: u128, side: Side) -> String {
  if k == 0 {
    return "T".into();
  }
  if side == Side::Denied {
    return format!("not {}", covered(k - 1));
  }
  let names: Vec<String> = (1..=k).map(|i| format!("x{i}")).collect();
  let mut parts: Vec<String> = names.iter().map(|x| format!("p {x}")).collect();
  for (i, x) in names.iter().enumerate() {
    for y in &names[i + 1..] {
      parts.push(format!("not ({x} = {y})"));
    }
  }
  format!("(some {} : 'a. {})", names.join(" "), join(&parts, " and "))
}

/// "Some `k` things are all that have the property `p`."
fn covered(k: u128) -> String {
  if k == 0 {
    return "(every x : 'a. not (p x))".into();
  }
  let names: Vec<String> = (1..=k).map(|i| format!("y{i}")).collect();
  let same: Vec<String> = names.iter().map(|y| format!("x = {y}")).collect();
  format!("(some {} : 'a. every x : 'a. p x => {})", names.join(" "), join(&same, " or "))
}

/// "At most `k` things have the property `p`": of any `k + 1` that do, two
/// are the same.
fn at_most(k: u128, side: Side) -> String {
  if side == Side::Assumed {
    return covered(k);
  }
  let names: Vec<String> = (1..=k + 1).map(|i| format!("x{i}")).collect();
  let have: Vec<String> = names.iter().map(|x| format!("p {x}")).collect();
  let mut same = Vec::new();
  for (i, x) in names.iter().enumerate() {
    for y in &names[i + 1..] {
      same.push(format!("{x} = {y}"));
    }
  }
  let rest = if same.is_empty() { "F".into() } else { join(&same, " or ") };
  format!("(every {} : 'a. {} => {rest})", names.join(" "), join(&have, " and "))
}

impl Logic {
  /// The placeholder `count` (its body always in parentheses). Builds
  /// numbers first.
  pub fn add_counts(&mut self) -> R<()> {
    self.forget();
    if self.thy.const_type(COUNT).is_some() {
      return Ok(());
    }
    self.add_numbers()?;
    let num = self.nums().expect("built").ty.clone();
    self
      .thy
      .new_constant(COUNT, &Type::fun(Type::fun(Type::var("a"), Type::bool())?, num)?)?;
    self.nota.binders.push((COUNT.into(), COUNT.into()));
    self.nota.wrapped.push(COUNT.into());
    Ok(())
  }

  /// A stand-alone goal repeating an assumed count can use its exact
  /// definition. Otherwise the prover has to establish the equivalence
  /// of two different quantified encodings just to use the assumption.
  pub fn repeats_count(&self, goal: &Term, premises: &[Term]) -> bool {
    let Some((op, p, k)) = claim(goal) else { return false };
    premises
      .iter()
      .any(|t| self.dest_count(t) == Some((op, k, p)))
  }

  /// `t` with each comparison of a count as its definition applied to the
  /// property. A count anywhere else is an error.
  pub fn count(&mut self, t: &Term, side: Side) -> R<Term> {
    self.forget();
    if self.thy.const_type(COUNT).is_none() {
      return Ok(t.clone());
    }
    if let Some((op, p, k)) = claim(t) {
      let p = self.count(p, Side::Both)?;
      let name = format!("count·{op}·{k}·{}", side.tag());
      if self.user_definition(&name).is_none() {
        let upper = matches!(op, EQ | LE | LT);
        let lower = matches!(op, EQ | GE | GT);
        let n = if matches!(op, EQ | LE | GT) { k.saturating_add(1) } else { k };
        let pairs = (upper && side != Side::Assumed) || (lower && side != Side::Denied);
        check_expansion("count", n, pairs)?;
        let body = match op {
          EQ => format!("{} and {}", at_least(k, side), at_most(k, side)),
          LE => at_most(k, side),
          LT if k == 0 => "F".into(),
          LT => at_most(k - 1, side),
          GE => at_least(k, side),
          _ => at_least(k + 1, side),
        };
        let rhs = self.parse(&format!("\\p : 'a -> bool. {body}"))?;
        self.define(&name, &rhs)?;
      }
      let c = Term::constant(&name, Type::fun(p.ty().clone(), Type::bool())?)?;
      return Ok(Term::comb(&c, &p)?);
    }
    match t.view() {
      View::Const(c, _) if &**c == COUNT => Err(LogicError::Unsupported(
        "a count is only compared with a number written out: `count x. (…) <= 2`, or `=`, `<`, `>`, `>=`".into(),
      )),
      View::Comb(f, x) => {
        let head = |t: &Term| match t.view() {
          View::Const(c, _) => c.to_string(),
          _ => String::new(),
        };
        // `a => b` is `(imp a) b`: `a` is on the other side.
        let of_function = f.dest_comb().map(|(g, _)| head(g));
        let (left, right) = match (head(f).as_str(), of_function.as_deref()) {
          ("imp", _) => (side, side.flip()),
          ("not", _) => (side, side.flip()),
          ("and" | "or" | "forall" | "exists" | "ought" | "may" | "always", _) => (side, side),
          (_, Some("and" | "or" | "imp")) => (side, side),
          _ => (Side::Both, Side::Both),
        };
        Ok(Term::comb(&self.count(f, left)?, &self.count(x, right)?)?)
      },
      View::Abs(hint, ty) => {
        let v = self.fresh(if hint.is_empty() { "x" } else { hint }, ty, &[t])?;
        let View::Free(name, _) = v.view() else {
          unreachable!("fresh gives a variable")
        };
        let (v, body) = t.dest_abs(name).expect("abstraction")?;
        Ok(Term::abs(&v, &self.count(&body, side)?)?)
      },
      _ => Ok(t.clone()),
    }
  }

  /// The most things a counting statement of the file speaks of: a situation
  /// that breaks it, or meets it, may need that many.
  pub fn counted_things(&self) -> usize {
    self
      .user_defs
      .keys()
      .filter_map(|n| decode(n))
      .map(|(_, k)| usize::try_from(k).unwrap_or(0) + 2)
      .max()
      .unwrap_or(0)
  }

  /// The operator and number of a counting statement's constant.
  pub fn counting(name: &str) -> Option<(&str, u128)> {
    decode(name)
  }

  /// `⊢ t = T` or `⊢ t = F` for a counting statement over a finite type;
  /// `None` when `t` is something else. The things that settle it are picked
  /// by counting first, so only those are looked at.
  pub(crate) fn eval_count(&self, t: &Term) -> R<Option<Thm>> {
    if self.dest_count(t).is_none() {
      return Ok(None);
    }
    let thy = &self.thy;
    let (f, p) = t.dest_comb().expect("a counting statement");
    let Some((ty, _)) = p.ty().dest_fun() else {
      return Ok(None);
    };
    let Some(all) = self.finite_values(ty) else {
      return Ok(None);
    };
    let mut have = Vec::new();
    for v in &all {
      let th = self.eval(&Term::comb(p, v)?)?;
      if matches!(th.concl().dest_eq().expect("equation").1.view(), View::Const(c, _) if &**c == "T") {
        have.push(v.clone());
      }
    }
    let View::Const(name, _) = f.view() else {
      unreachable!("a counting statement")
    };
    let def = thy.inst_type(&[("a", ty.clone())], self.user_definition(name).expect("defined"))?;
    let at = self.ap_thm(&def, p)?; // ⊢ C p = (\p. B) p
    let red = self.head_beta(&at.concl().dest_eq().expect("equation").1.clone())?;
    let th = thy.trans(&at, &red)?;
    let body = th.concl().dest_eq().expect("equation").1.clone();
    Ok(Some(thy.trans(&th, &self.eval_counted(&body, &have, &all)?)?))
  }

  /// `eval` for the body of a counting definition, given which things of
  /// `all` have the property.
  fn eval_counted(&self, t: &Term, have: &[Term], all: &[Term]) -> R<Thm> {
    let thy = &self.thy;
    if let Some((f, a)) = t.dest_comb() {
      if matches!(f.view(), View::Const(c, _) if &**c == "not") {
        let ta = self.eval_counted(a, have, all)?;
        let v = ta.concl().dest_eq().expect("equation").1.clone();
        let step = self.ap_term(f, &ta)?;
        return Ok(thy.trans(&step, &self.eval(&Term::comb(f, &v)?)?)?);
      }
      if let Some((op, a0)) = f.dest_comb()
        && matches!(op.view(), View::Const(c, _) if &**c == "and")
      {
        // Exactly: at least, and at most. The half that fails settles it.
        let left = self.eval_counted(a0, have, all);
        if let Ok(l) = &left
          && matches!(l.concl().dest_eq().expect("equation").1.view(), View::Const(c, _) if &**c == "F")
        {
          let h = self.conjunct1(&thy.assume(t)?)?;
          return self.eqf_intro(&self.not_intro(&self.disch(t, &thy.eq_mp(l, &h)?)?)?);
        }
        let r = self.eval_counted(a, have, all)?;
        if matches!(r.concl().dest_eq().expect("equation").1.view(), View::Const(c, _) if &**c == "F") {
          let h = self.conjunct2(&thy.assume(t)?)?;
          return self.eqf_intro(&self.not_intro(&self.disch(t, &thy.eq_mp(&r, &h)?)?)?);
        }
        return self.eqt_intro(&self.conj(&self.eqt_elim(&left?)?, &self.eqt_elim(&r)?)?);
      }
    }
    // The quantifiers it opens with, and what picks settle it.
    let universal = self.forall_type(t).is_some();
    if !universal && self.dest_exists(t).is_none() {
      return self.eval(t);
    }
    let mut chain = vec![t.clone()];
    let mut picks: Vec<Term> = Vec::new();
    loop {
      let cur = chain.last().expect("not empty");
      let next = if universal {
        self.forall_type(cur).is_some()
      } else {
        self.dest_exists(cur).is_some()
      };
      if !next {
        break;
      }
      let i = picks.len();
      let w = have.get(i).unwrap_or(&all[0]).clone();
      let (_, lam) = cur.dest_comb().expect("quantified");
      chain.push(self.instance(lam, &w)?);
      picks.push(w);
    }
    let body = chain.pop().expect("not empty");
    let at = self.eval(&body)?;
    let holds = matches!(at.concl().dest_eq().expect("equation").1.view(), View::Const(c, _) if &**c == "T");
    if holds == universal {
      // The picks do not settle it: every choice of things has to be tried.
      let tries = (all.len() as u128).saturating_pow(u32::try_from(picks.len()).unwrap_or(u32::MAX));
      if tries > MAX_TRIES {
        return Err(LogicError::Unsupported("too many things to count one by one".into()));
      }
      return self.eval(t);
    }
    if universal {
      let mut th = thy.assume(t)?;
      for w in &picks {
        th = self.spec(w, &th)?;
      }
      return self.eqf_intro(&self.not_intro(&self.disch(t, &thy.eq_mp(&at, &th)?)?)?);
    }
    let mut th = self.eqt_elim(&at)?;
    for (ex, w) in chain.iter().zip(&picks).rev() {
      th = self.exists(ex, w, &th)?;
    }
    self.eqt_intro(&th)
  }

  /// The operator (`eq`, `le`, `lt`, `ge` or `gt`), number and property of a
  /// counting statement made by [`Logic::count`].
  pub(crate) fn dest_count<'a>(&self, t: &'a Term) -> Option<(&'a str, u128, &'a Term)> {
    let (f, p) = t.dest_comb()?;
    let View::Const(c, _) = f.view() else { return None };
    let (op, k) = decode(c)?;
    Some((op, k, p))
  }

  /// `t` with counting statements as the comparisons the file wrote.
  pub(crate) fn uncount(&self, t: &Term) -> Term {
    self.uncounted(t).unwrap_or_else(|_| t.clone())
  }

  fn uncounted(&self, t: &Term) -> R<Term> {
    if self.thy.const_type(COUNT).is_none() {
      return Ok(t.clone());
    }
    if let Some((op, k, p)) = self.dest_count(t) {
      let p = self.uncounted(p)?;
      let num = self.nums().expect("built with counts").ty.clone();
      let c = Term::comb(&Term::constant(COUNT, Type::fun(p.ty().clone(), num)?)?, &p)?;
      let k = self.numeral(k)?;
      return match op {
        EQ => Ok(Term::mk_eq(&c, &k)?),
        LE => self.mk_binop("num_le", &c, &k),
        LT => self.mk_binop("num_lt", &c, &k),
        GE => self.mk_binop("num_le", &k, &c),
        _ => self.mk_binop("num_lt", &k, &c),
      };
    }
    match t.view() {
      View::Comb(f, x) => Ok(Term::comb(&self.uncounted(f)?, &self.uncounted(x)?)?),
      View::Abs(hint, ty) => {
        let v = self.fresh(if hint.is_empty() { "x" } else { hint }, ty, &[t])?;
        let View::Free(name, _) = v.view() else {
          unreachable!("fresh gives a variable")
        };
        let (v, body) = t.dest_abs(name).expect("abstraction")?;
        Ok(Term::abs(&v, &self.uncounted(&body)?)?)
      },
      _ => Ok(t.clone()),
    }
  }
}
