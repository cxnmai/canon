//! Synthesize policies over the finite reading space. Each bit is one case.
use crate::MAX_DOMAIN;
use crate::load::{Expect, Kindof, Loaded, headed};
use canon_audit::{consistency, countermodel};
use std::fmt::Write;

pub fn audit(f: &mut Loaded) -> Result<String, String> {
  let start = f
    .entries
    .iter()
    .position(|e| matches!(e.kind, Kindof::Goal(_)))
    .ok_or("expected action questions")?;
  let mut actions = Vec::new();
  for e in &f.entries[start..] {
    match &e.kind {
      Kindof::Goal(g) if matches!(g.expect, Expect::Nothing) && !g.weighed && g.from.is_none() && g.readings.is_empty() => {
        actions.push(g);
      },
      _ => return Err(format!("line {}: end with unrestricted deductive qstn goals only", e.line)),
    }
  }
  let cases = f.choices(start, actions[0])?;
  let mut masks = vec![0usize; actions.len()];
  let mut out = String::new();
  for (i, c) in cases.iter().enumerate() {
    let name = headed(&format!("Case {}", i + 1), c);
    let premises = f
      .selected(start, actions[0], c)?
      .into_iter()
      .map(|p| p.statement)
      .collect::<Vec<_>>();
    if consistency(&mut f.l, &premises, MAX_DOMAIN)
      .map_err(|e| format!("{e:?}"))?
      .model()
      .is_none()
    {
      return Err(format!("{name}: no certified model of the premises within the search bound"));
    }
    let mut available = Vec::new();
    for (g, mask) in actions.iter().zip(&mut masks) {
      if f
        .l
        .prove(&premises, &g.claim)
        .map_err(|e| format!("{e:?}"))?
        .is_some()
      {
        *mask |= 1 << i;
        available.push(g.label.as_str());
      } else if countermodel(&mut f.l, &premises, &g.claim, MAX_DOMAIN)
        .map_err(|e| format!("{e:?}"))?
        .model()
        .is_none()
      {
        return Err(format!("{name}: unresolved action {}", g.label));
      }
    }
    if available.is_empty() {
      return Err(format!("{name}: no warranted action"));
    }
    writeln!(out, "{name} permits {}", available.join(", ")).unwrap();
  }
  let fixed = fixed(cases.len(), &masks);
  let lottery = lottery(cases.len(), &masks);
  let cap = reciprocal_cap(cases.len(), &lottery.1);
  let repeated = repeat_floor(cases.len(), &lottery.1);
  for (kind, (k, policy)) in [("Fixed", fixed), ("Lottery", lottery)] {
    writeln!(out, "{kind} guarantees at least {k} possible case(s) after one observation (optimal)").unwrap();
    for (g, mask) in actions.iter().zip(policy) {
      if mask != 0 {
        let ids = (0..cases.len())
          .filter(|i| mask & (1 << i) != 0)
          .map(|i| (i + 1).to_string())
          .collect::<Vec<_>>();
        writeln!(out, "  {} <- {}", g.label, ids.join(", ")).unwrap();
      }
    }
  }
  writeln!(
    out,
    "With linked independent redraws for the same case, this lottery guarantees {repeated} in the worst case."
  )
  .unwrap();
  if cap == 1 {
    writeln!(
      out,
      "Uniform prior: this lottery cannot guarantee a posterior of 1/2 or less for every case after one draw."
    )
    .unwrap();
  } else {
    writeln!(
      out,
      "Uniform prior, one draw or replay of that draw: maximum posterior at most 1/{cap} for this lottery."
    )
    .unwrap();
  }
  Ok(out)
}

// For the displayed lottery P(a|i)=1/degree(i) when i uses action a.
// Clear denominators once, then compare the posterior cap exactly.
fn reciprocal_cap(n: usize, policy: &[usize]) -> u32 {
  use num_bigint::BigUint;
  let degrees: Vec<_> = (0..n)
    .map(|i| policy.iter().filter(|m| **m & (1 << i) != 0).count())
    .collect();
  let product = degrees.iter().fold(BigUint::from(1u32), |p, d| p * *d);
  let weights: Vec<_> = degrees.iter().map(|d| &product / *d).collect();
  let mut k = n as u32;
  for &mask in policy.iter().filter(|&&m| m != 0) {
    let active = weights
      .iter()
      .enumerate()
      .filter_map(|(i, w)| (mask & (1 << i) != 0).then_some(w));
    let peak = active.clone().max().unwrap();
    let sum: BigUint = active.sum();
    while peak * k > sum {
      k -= 1;
    }
  }
  k
}

// A finite history can show every action possible in the actual case.
// Exactly the cases allowing all those actions survive that history.
fn repeat_floor(n: usize, policy: &[usize]) -> u32 {
  (0..n)
    .map(|i| {
      policy
        .iter()
        .filter(|m| **m & (1 << i) != 0)
        .fold((1usize << n) - 1, |s, m| s & m)
        .count_ones()
    })
    .min()
    .unwrap_or(0)
}

// Each case needs at least one incident action of degree >= k. Keeping
// every such action realizes all of those degrees simultaneously.
fn lottery(n: usize, masks: &[usize]) -> (u32, Vec<usize>) {
  let k = (0..n)
    .map(|i| {
      masks
        .iter()
        .filter(|m| **m & (1 << i) != 0)
        .map(|m| m.count_ones())
        .max()
        .unwrap_or(0)
    })
    .min()
    .unwrap_or(0);
  (
    k,
    masks
      .iter()
      .map(|&m| if m.count_ones() >= k { m } else { 0 })
      .collect(),
  )
}

// Partition cases into blocks with a common action. Repeated actions
// can be merged without decreasing the smallest block. O(3^n), n <= 16.
fn fixed(n: usize, masks: &[usize]) -> (u32, Vec<usize>) {
  let full = (1usize << n) - 1;
  let mut action = vec![None; full + 1];
  for (a, &m) in masks.iter().enumerate() {
    action[m] = Some(a);
  }
  for s in (1..=full).rev() {
    if action[s].is_some() {
      for bit in 0..n {
        let sub = s & !(1 << bit);
        action[sub] = action[s];
      }
    }
  }
  let mut best = vec![0; full + 1];
  let mut first = vec![0; full + 1];
  best[0] = u32::MAX;
  for s in 1..=full {
    let anchor = s.isolate_lowest_one();
    let mut b = s;
    while b != 0 {
      if b & anchor != 0 && action[b].is_some() {
        let score = b.count_ones().min(best[s ^ b]);
        if score > best[s] {
          best[s] = score;
          first[s] = b;
        }
        if b == s {
          break;
        }
      }
      b = (b - 1) & s;
    }
  }
  let mut policy = vec![0; masks.len()];
  let mut s = full;
  while s != 0 && first[s] != 0 {
    let b = first[s];
    policy[action[b].unwrap()] |= b;
    s ^= b;
  }
  (best[full], policy)
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::load::load;

  #[test]
  fn shared_flexible_cases_protect_multiple_singletons() {
    // Three forced choices and two cases able to use all three actions.
    let masks = [0b11001, 0b11010, 0b11100];
    assert_eq!(fixed(5, &masks).0, 1);
    assert_eq!(lottery(5, &masks).0, 3);
    assert_eq!(repeat_floor(5, &masks), 2);
  }

  #[test]
  fn posterior_differs_from_support() {
    assert_eq!(reciprocal_cap(5, &[25, 26, 28]), 1);
    assert_eq!(reciprocal_cap(3, &[3, 5, 6, 0]), 2);
    assert_eq!(reciprocal_cap(4, &[15]), 4);
    assert_eq!(reciprocal_cap(1, &[1]), 1);
  }

  #[test]
  fn triangle() {
    let mut f = load(include_str!("../../../examples/privacy.cn")).unwrap();
    let result = audit(&mut f).unwrap();
    assert!(result.contains("Fixed guarantees at least 1 "));
    assert!(result.contains("Lottery guarantees at least 2 "));
    assert!(result.contains("maximum posterior at most 1/2"));
    assert!(result.contains("Hall <- 2, 3"));
    assert!(result.contains("this lottery guarantees 1 "));
  }

  #[test]
  fn rejects_vacuity_and_mismatched_contexts() {
    for (body, reason) in [
      ("prem A: p and not p\nqstn Q: p", "no certified model"),
      ("prem A: not p\nqstn Q: p", "no warranted action"),
      ("prem A [One]: p\nqstn Q [One]: p", "unrestricted"),
      ("qstn Q: p\nprem A: p", "unrestricted"),
      ("rule A: p => p\nqstn Q: p", "unrestricted"),
    ] {
      let mut f = load(&format!("p: it rains\n{body}\n")).unwrap();
      assert!(audit(&mut f).unwrap_err().contains(reason), "{body}");
    }
  }

  #[test]
  fn compare_every_three_by_three_table_with_all_subpolicies() {
    // Nine bits describe three action supports of three cases each.
    let unpack = |v: usize| [v & 7, (v >> 3) & 7, v >> 6];
    for table in 0usize..512 {
      let masks = unpack(table);
      if masks.iter().fold(0, |u, m| u | m) != 7 {
        continue;
      }
      let optimum = fixed(3, &masks).0;
      assert!(repeat_floor(3, &masks) <= lottery(3, &masks).0);
      assert_eq!(repeat_floor(3, &fixed(3, &masks).1), optimum);
      for deterministic in [true, false] {
        let score = |p: &[usize]| {
          if p.iter().fold(0, |u, m| u | m) != 7 || deterministic && p.iter().map(|m| m.count_ones()).sum::<u32>() != 3 {
            return 0;
          }
          p.iter()
            .filter(|&&m| m != 0)
            .map(|m| m.count_ones())
            .min()
            .unwrap()
        };
        let brute = (0..=table)
          .filter(|s| s & !table == 0)
          .map(|s| score(&unpack(s)))
          .max()
          .unwrap();
        let (k, p) = if deterministic { fixed(3, &masks) } else { lottery(3, &masks) };
        assert!(p.iter().zip(masks).all(|(m, a)| m & !a == 0));
        assert_eq!((k, score(&p)), (brute, brute), "{table}");
      }
    }
  }
}
