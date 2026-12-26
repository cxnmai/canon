//! User definitions and their expansion.
//!
//! A definition is a kernel definition (`new_basic_definition`): conservative,
//! never a premise. `expand` proves `⊢ t = t'`, where `t'` replaces every
//! user-defined constant by its definition and beta-reduces the redexes that
//! creates. Automation and the audit work on `t'` and carry results back to
//! `t` through that theorem, so reports talk about what the user wrote.

use crate::{Logic, LogicError, R, match_type};
use canon_kernel::{Term, Thm, Type, View};
use std::collections::{BTreeMap, BTreeSet};

impl Logic {
  /// Define `name` as the closed term `rhs`. Returns `⊢ name = rhs`.
  pub fn define(&mut self, name: &str, rhs: &Term) -> R<Thm> {
    self.forget();
    let th = self.thy.new_basic_definition(name, rhs)?;
    self.user_defs.insert(name.to_string(), th.clone());
    Ok(th)
  }

  /// The defining theorem of a user definition.
  pub fn user_definition(&self, name: &str) -> Option<&Thm> {
    self.user_defs.get(name)
  }

  /// User-defined constants occurring in `t`, including those reached
  /// through other definitions.
  pub fn definitions_in(&self, t: &Term, out: &mut BTreeSet<String>) {
    match t.view() {
      View::Const(n, _) => {
        if let Some(def) = self.user_defs.get(&**n)
          && out.insert(n.to_string())
        {
          let (_, rhs) = def.concl().dest_eq().expect("definition");
          self.definitions_in(rhs, out);
        }
      },
      View::Free(..) => {},
      View::Comb(f, x) => {
        self.definitions_in(f, out);
        self.definitions_in(x, out);
      },
      View::Abs(..) => {
        if let Some(Ok((_, body))) = t.dest_abs("#d") {
          self.definitions_in(&body, out);
        }
      },
    }
  }

  /// `⊢ t = t'` with every user definition unfolded and beta-reduced.
  pub fn expand(&self, t: &Term) -> R<Thm> {
    Ok(match self.expand_conv(t, true)? {
      Some(th) => th,
      None => self.thy.refl(t)?,
    })
  }

  /// `expand`, but counting statements stay as they are.
  pub fn expand_but_counts(&self, t: &Term) -> R<Thm> {
    Ok(match self.expand_conv(t, false)? {
      Some(th) => th,
      None => self.thy.refl(t)?,
    })
  }

  /// `None` when `t` is already expanded.
  fn expand_conv(&self, t: &Term, counts: bool) -> R<Option<Thm>> {
    if self.user_defs.is_empty() {
      return Ok(None);
    }
    let thy = &self.thy;
    let rhs = |th: &Thm| th.concl().dest_eq().expect("equation").1.clone();
    match t.view() {
      View::Free(..) => Ok(None),
      View::Const(n, _) if !counts && crate::count::decode(n).is_some() => Ok(None),
      View::Const(n, ty) => {
        let Some(def) = self.user_defs.get(&**n) else {
          return Ok(None);
        };
        let generic = thy.const_type(n).expect("defined");
        let mut theta = BTreeMap::new();
        if !match_type(generic, ty, &mut theta) {
          return Err(LogicError::Shape("expand: constant is not an instance of its definition"));
        }
        let theta: Vec<(&str, Type)> = theta.iter().map(|(k, v)| (k.as_str(), v.clone())).collect();
        let th = thy.inst_type(&theta, def)?; // ⊢ c = rhs
        Ok(Some(match self.expand_conv(&rhs(&th), counts)? {
          Some(more) => thy.trans(&th, &more)?,
          None => th,
        }))
      },
      View::Comb(f, x) => {
        let (cf, cx) = (self.expand_conv(f, counts)?, self.expand_conv(x, counts)?);
        let step = match (cf, cx) {
          (None, None) => None,
          (a, b) => Some(thy.mk_comb(&a.map_or_else(|| thy.refl(f), Ok)?, &b.map_or_else(|| thy.refl(x), Ok)?)?),
        };
        let cur = step.as_ref().map_or_else(|| t.clone(), rhs);
        let redex = cur
          .dest_comb()
          .is_some_and(|(g, _)| matches!(g.view(), View::Abs(..)));
        if !redex {
          return Ok(step);
        }
        let b = thy.beta(&cur)?;
        let mut th = match step {
          Some(s) => thy.trans(&s, &b)?,
          None => b,
        };
        if let Some(more) = self.expand_conv(&rhs(&th), counts)? {
          th = thy.trans(&th, &more)?;
        }
        Ok(Some(th))
      },
      View::Abs(name, ty) => {
        let v = self.fresh(name, ty, &[t])?;
        let View::Free(vname, _) = v.view() else { unreachable!() };
        let (v, body) = t.dest_abs(vname).expect("abstraction")?;
        Ok(match self.expand_conv(&body, counts)? {
          Some(th) => Some(thy.abs(&v, &th)?),
          None => None,
        })
      },
    }
  }
}
