//! Same-meaning presumptions (Walton 2000, rule 5: a term that occurs twice
//! is presumed to mean the same at both occurrences). A pivot is a word the
//! argument needs to mean the same in several statements: renaming it in one
//! of them alone, keeping the others, leaves a certified countermodel.
//! Equivocation is that presumption failing on a pivot.

use crate::max_domain;
use crate::load::Word;
use canon_audit::{Outcome, countermodel};
use canon_kernel::Term;
use canon_logic::Logic;
use canon_logic::english::Glosses;

/// A word and the statements (labels, or "the claim") it links.
pub type Pivot = (String, Vec<String>);

/// `t` with the free variable `var` replaced by `by` (kernel instantiation
/// of an assumed `t`; the result's conclusion is the renamed term).
fn rename(l: &Logic, t: &Term, var: &Term, by: &Term) -> Result<Term, canon_kernel::KernelError> {
  let assumed = l.thy.assume(t)?;
  Ok(
    l.thy
      .inst(&[(var.clone(), by.clone())], &assumed)?
      .concl()
      .clone(),
  )
}

/// The pivots of one proof or line of support: `sites` are its statements
/// with labels; the claim is a site too. Only the file's own `words` can be
/// pivots: the words Canon adds itself (situations, chance cells) cannot be
/// renamed by the author.
pub fn pivots(l: &mut Logic, words: &[Word], sites: &[(String, Term)], claim: &Term) -> Result<Vec<Pivot>, String> {
  let err = |e: canon_logic::LogicError| format!("{e:?}");
  let kerr = |e: canon_kernel::KernelError| format!("{e:?}");
  let mut all: Vec<(String, Term)> = sites.to_vec();
  all.push(("the claim".to_string(), claim.clone()));
  let mut symbols = std::collections::BTreeSet::new();
  for (_, t) in &all {
    t.free_vars(&mut symbols);
  }
  let mut found = Vec::new();
  for (name, ty) in symbols {
    if !words.iter().any(|w| *w.name == *name) {
      continue;
    }
    let var = Term::free(&name, ty.clone()).map_err(kerr)?;
    let holding: Vec<usize> = (0..all.len())
      .filter(|&i| all[i].1.has_free(&name, &ty))
      .collect();
    if holding.len() < 2 {
      continue;
    }
    let other = Term::free(&format!("{name}·other sense"), ty.clone()).map_err(kerr)?;
    let mut needed = Vec::new();
    for &i in &holding {
      let renamed = rename(l, &all[i].1, &var, &other).map_err(kerr)?;
      let mut premises: Vec<Term> = all[..all.len() - 1]
        .iter()
        .map(|(_, t)| t.clone())
        .collect();
      let mut goal = claim.clone();
      if i == all.len() - 1 {
        goal = renamed;
      } else {
        premises[i] = renamed;
      }
      if l.prove(&premises, &goal).map_err(err)?.is_some() {
        continue;
      }
      if let Outcome::Model(_) = countermodel(l, &premises, &goal, max_domain(l)).map_err(|e| format!("{e:?}"))? {
        needed.push(i);
      }
    }
    if needed.is_empty() {
      continue;
    }
    // The sites the presumption links: the ones that each need it, or,
    // if only one does, every site that uses the term.
    let linked = if needed.len() >= 2 { needed } else { holding };
    found.push((name.to_string(), linked.iter().map(|&i| all[i].0.clone()).collect()));
  }
  Ok(found)
}

/// Merge pivots of several lines of support (by word; sites unioned).
pub fn merge(into: &mut Vec<Pivot>, more: Vec<Pivot>) {
  for (name, sites) in more {
    match into.iter_mut().find(|(n, _)| *n == name) {
      Some((_, have)) => {
        for s in sites {
          if !have.contains(&s) {
            have.push(s);
          }
        }
      },
      None => into.push((name, sites)),
    }
  }
}

/// One question per pivot: is there one sense in which every statement that
/// uses it is true? (Walton 2000, pp. 264-265: equivocation is each premise
/// being plausible only under a different sense.)
pub fn questions(pivots: &[Pivot], g: &Glosses) -> Vec<String> {
  let mut out = Vec::new();
  for (k, (name, sites)) in pivots.iter().enumerate() {
    let word = match g.0.get(name) {
      Some(phrase) => format!("\"{phrase}\" (`{name}`)"),
      None => format!("`{name}`"),
    };
    let places = match sites.as_slice() {
      [a, b] => format!("{a} and {b} are both"),
      [init @ .., last] => format!("{} and {last} are all", init.join(", ")),
      [] => continue,
    };
    out.push(format!("[ ] M{}: is there one sense of {word} in which {places} true?", k + 1));
    out.push("      if not: the argument equivocates on it; give each sense its own word".into());
  }
  out
}
