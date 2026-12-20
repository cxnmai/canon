//! How far brute-force countermodel search plus kernel certification scale.
//!
//! Run: `cargo run --release -p canon-audit --example scaling`.
//!
//! Timing split, without touching the audit crate:
//! * `total`: one `countermodel` call (search + certification + setup).
//! * `lower`: `countermodel` with `max_domain = k-1`, i.e. the pure exhaustive
//!   search of the sizes below the minimal countermodel, no certificate.
//! * `cert`: re-running `Logic::eval` on the certificate's closed formulas,
//!   which is the kernel work of `certify` (minus instantiation).
//! * `rest = total - cert`: upper bound on the search at the final size plus
//!   the cheap setup (type instantiation, truth-table terms).

use canon_audit::{MAX_GROUND_VARS, Outcome, countermodel};
use canon_logic::Logic;
use std::time::Instant;

const MAX_DOMAIN: usize = 4;

struct Rng(u64);
impl Rng {
  fn next(&mut self) -> u64 {
    self.0 ^= self.0 << 13;
    self.0 ^= self.0 >> 7;
    self.0 ^= self.0 << 17;
    self.0
  }
  fn below(&mut self, n: usize) -> usize {
    (self.next() % n as u64) as usize
  }
}

#[derive(Clone)]
struct Case {
  family: &'static str,
  /// Designed minimal countermodel size (0 = not designed).
  design_k: usize,
  nu: usize,
  nr: usize,
  nc: usize,
  qd: usize,
  premises: Vec<String>,
  conclusion: String,
}

fn u(i: usize, x: &str) -> String {
  format!("(u{i} : 'w -> bool) {x}")
}
fn r(j: usize, x: &str, y: &str) -> String {
  format!("(r{j} : 'w -> 'w -> bool) {x} {y}")
}
fn c(i: usize) -> String {
  format!("(c{i} : 'w)")
}

/// Designed family: `k` distinct constants force a countermodel of exactly `k`
/// elements; `nu` unary predicates and `nr` relations are constrained to be
/// non-empty (`some x. u x`, `some x. r x x`) under `qd-1` dummy universal quantifiers.
fn designed(k: usize, nu: usize, nr: usize, qd: usize) -> Case {
  let wrap = |body: String| {
    let mut s = String::new();
    for d in 1..qd {
      s += &format!("! y{d} : 'w. ");
    }
    s + &body
  };
  let mut premises = Vec::new();
  let (nc, conclusion);
  if k == 1 {
    nc = 1;
    premises.push(u(0, &c(0)));
    conclusion = format!("not ({})", u(0, &c(0)));
  } else {
    nc = k;
    let mut parts = Vec::new();
    for i in 0..k {
      for j in i + 1..k {
        parts.push(format!("not ({} = {})", c(i), c(j)));
      }
    }
    premises.push(parts.join(" and "));
    let alts: Vec<String> = (0..k - 1).map(|i| format!("x = {}", c(i))).collect();
    conclusion = format!("every x : 'w. {}", alts.join(" or "));
  }
  for i in 0..nu {
    premises.push(wrap(format!("some x : 'w. {}", u(i, "x"))));
  }
  for j in 0..nr {
    premises.push(wrap(format!("some x : 'w. {}", r(j, "x", "x"))));
  }
  Case {
    family: "designed",
    design_k: k,
    nu,
    nr,
    nc,
    qd,
    premises,
    conclusion,
  }
}

struct Gen<'a> {
  rng: &'a mut Rng,
  nu: usize,
  nr: usize,
  nc: usize,
  counter: usize,
}

impl Gen<'_> {
  fn term(&mut self, scope: &[String]) -> String {
    let n = scope.len() + self.nc;
    let i = self.rng.below(n);
    if i < scope.len() { scope[i].clone() } else { c(i - scope.len()) }
  }
  fn atom(&mut self, scope: &[String]) -> String {
    let kinds = 1 + usize::from(self.nr > 0) + 1;
    match self.rng.below(kinds) {
      0 => {
        let (i, t) = (self.rng.below(self.nu), self.term(scope));
        u(i, &t)
      },
      1 if self.nr > 0 => {
        let j = self.rng.below(self.nr);
        let (a, b) = (self.term(scope), self.term(scope));
        r(j, &a, &b)
      },
      _ => {
        let (a, b) = (self.term(scope), self.term(scope));
        format!("{a} = {b}")
      },
    }
  }
  fn form(&mut self, qd: usize, scope: &[String], fuel: usize) -> String {
    if scope.is_empty() && self.nc == 0 && qd == 0 {
      panic!("no terms available");
    }
    if qd > 0 && (scope.is_empty() && self.nc == 0 || self.rng.below(3) > 0) {
      self.counter += 1;
      let v = format!("x{}", self.counter);
      let q = if self.rng.below(2) == 0 { "every" } else { "some" };
      let mut inner = scope.to_vec();
      inner.push(v.clone());
      let body = self.form(qd - 1, &inner, fuel);
      return format!("{q} {v} : 'w. {body}");
    }
    if fuel == 0 || self.rng.below(3) == 0 {
      let a = self.atom(scope);
      return if self.rng.below(3) == 0 { format!("not ({a})") } else { a };
    }
    let a = self.form(qd, scope, fuel - 1);
    let b = self.form(qd, scope, fuel - 1);
    let op = [" and ", " or ", " => "][self.rng.below(3)];
    format!("({a}) {op} ({b})")
  }
}

fn random_case(rng: &mut Rng) -> Case {
  let nu = 1 + rng.below(3);
  let nr = rng.below(3).min(4 - nu);
  let nc = rng.below(3);
  let qd = 1 + rng.below(3);
  let np = 2 + rng.below(4); // 2..=5 premises
  let mut g = Gen { rng, nu, nr, nc, counter: 0 };
  let premises = (0..np).map(|_| g.form(qd, &[], 2)).collect();
  let conclusion = g.form(qd, &[], 2);
  Case {
    family: "random",
    design_k: 0,
    nu,
    nr,
    nc,
    qd,
    premises,
    conclusion,
  }
}

fn ms(d: std::time::Duration) -> f64 {
  d.as_secs_f64() * 1e3
}

/// Parameters actually mentioned, to estimate the assignment space at size `d`.
fn log2_assignments(case: &Case, d: usize) -> f64 {
  let text = case.premises.join(" ") + &case.conclusion;
  let has = |p: &str| text.contains(p);
  let mut bits = 0.0;
  for i in 0..case.nc {
    if has(&format!("(c{i} :")) {
      bits += (d as f64).log2();
    }
  }
  for i in 0..case.nu {
    if has(&format!("(u{i} :")) {
      bits += d as f64;
    }
  }
  for j in 0..case.nr {
    if has(&format!("(r{j} :")) {
      bits += (d * d) as f64;
    }
  }
  bits
}

struct Row {
  case: Case,
  found: Option<usize>,
  searched: usize,
  capped: Option<usize>,
  total: f64,
  lower: f64,
  cert: f64,
}

fn run(l: &mut Logic, case: Case) -> Row {
  let premises: Vec<_> = case
    .premises
    .iter()
    .map(|s| l.parse(s).unwrap_or_else(|e| panic!("parse {s}: {e:?}")))
    .collect();
  let conclusion = l.parse(&case.conclusion).expect("conclusion parses");
  let time_total = |l: &mut Logic| {
    let t = Instant::now();
    let o = countermodel(l, &premises, &conclusion, MAX_DOMAIN).expect("audit");
    (o, ms(t.elapsed()))
  };
  let (outcome, mut total) = time_total(l);
  if total < 200.0 {
    for _ in 0..2 {
      total = total.min(time_total(l).1);
    }
  }
  let (found, searched, capped, cert) = match &outcome {
    Outcome::Model(c) => {
      let mut best = f64::MAX;
      for _ in 0..3 {
        let t = Instant::now();
        for th in c.premises.iter().chain(c.negated_conclusion.iter()) {
          l.eval(th.concl()).expect("re-eval");
        }
        best = best.min(ms(t.elapsed()));
      }
      (Some(c.domain_size()), c.domain_size(), None, best)
    },
    Outcome::NoModel(s) => (None, s.up_to, s.capped_at, 0.0),
  };
  let lower = match found {
    Some(k) if k > 1 => {
      let t = Instant::now();
      let o = countermodel(l, &premises, &conclusion, k - 1).expect("audit");
      assert!(matches!(o, Outcome::NoModel(_)));
      ms(t.elapsed())
    },
    _ => 0.0,
  };
  Row {
    case,
    found,
    searched,
    capped,
    total,
    lower,
    cert,
  }
}

fn print_header() {
  println!(
    "{:<8} {:>2} {:>2} {:>2} {:>2} {:>2} {:>2} | {:<9} {:>7} | {:>10} {:>9} {:>9} {:>9}",
    "family", "k*", "u", "r", "c", "qd", "np", "outcome", "log2asg", "total_ms", "lower_ms", "cert_ms", "rest_ms"
  );
}

fn print_row(row: &Row) {
  let cs = &row.case;
  let (outcome, d) = match row.found {
    Some(k) => (format!("model@{k}"), k),
    None => match row.capped {
      Some(d) => (format!("capped@{d}"), d),
      None => (format!("none<={}", row.searched), MAX_DOMAIN),
    },
  };
  let rest = if row.found.is_some() {
    format!("{:9.3}", row.total - row.cert)
  } else {
    "        -".into()
  };
  println!(
    "{:<8} {:>2} {:>2} {:>2} {:>2} {:>2} {:>2} | {:<9} {:>7.1} | {:>10.3} {:>9.3} {:>9.3} {}",
    cs.family,
    cs.design_k,
    cs.nu,
    cs.nr,
    cs.nc,
    cs.qd,
    cs.premises.len(),
    outcome,
    log2_assignments(cs, d),
    row.total,
    row.lower,
    row.cert,
    rest
  );
}

fn main() {
  let mut l = Logic::new_classical().expect("logic");
  // Warm-up: define dom1..dom4 and touch every code path once.
  let _ = run(&mut l, designed(4, 1, 0, 1));
  println!(
    "MAX_GROUND_VARS (ground variables) = 2^{} ; max_domain = {MAX_DOMAIN}",
    MAX_GROUND_VARS.trailing_zeros()
  );
  println!(
    "(k* = designed minimal size; u/r/c = unary preds/relations/constants; qd = quantifier depth; np = premises; times best-of-3 when <200ms)"
  );
  print_header();

  let mut rows = Vec::new();
  let start = Instant::now();
  for k in 1..=4 {
    for nr in 0..=3usize {
      for nu in 0..=5usize {
        if nu + nr > 5 || (k == 1 && nu == 0) {
          continue;
        }
        for qd in [1, 3] {
          if qd == 3 && nu + nr == 0 {
            continue;
          }
          let row = run(&mut l, designed(k, nu, nr, qd));
          print_row(&row);
          rows.push(row);
        }
      }
    }
  }
  let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
  for _ in 0..80 {
    let case = random_case(&mut rng);
    let row = run(&mut l, case);
    print_row(&row);
    rows.push(row);
  }
  // Hypothesis population: invalid, minimal size <= 3, <= 4 pred/relation params, <= 5 premises.
  let pop: Vec<&Row> = rows
    .iter()
    .filter(|r| r.found.is_some_and(|k| k <= 3) && r.case.nu + r.case.nr <= 4 && r.case.premises.len() <= 5)
    .collect();
  let under = pop.iter().filter(|r| r.total < 1000.0).count();
  let cert_dom = pop.iter().filter(|r| r.cert > r.total - r.cert).count();
  let cert_dom_slow = pop
    .iter()
    .filter(|r| r.total >= 10.0)
    .filter(|r| r.cert > r.total - r.cert)
    .count();
  let slow = pop.iter().filter(|r| r.total >= 10.0).count();
  let max = pop.iter().map(|r| r.total).fold(0.0, f64::max);
  println!("\n== hypothesis population (invalid, min size<=3, u+r<=4, np<=5) ==");
  println!("cases: {}", pop.len());
  println!("total < 1 s: {under}/{}; max total = {max:.3} ms", pop.len());
  println!("cert > rest (cert dominates): {cert_dom}/{}", pop.len());
  println!("  among cases with total >= 10 ms: {cert_dom_slow}/{slow}");
  let over: Vec<&&Row> = pop.iter().filter(|r| r.total >= 1000.0).collect();
  for r in over {
    print!("  OVER 1s: ");
    print_row(r);
  }
  // Designed arguments are known invalid with a countermodel of k <= 3 elements;
  // count those the audit fails to certify at all (assignment cap hit).
  let known: Vec<&Row> = rows
    .iter()
    .filter(|r| r.case.family == "designed" && r.case.design_k <= 3 && r.case.nu + r.case.nr <= 4 && r.case.premises.len() <= 5)
    .collect();
  let missed = known.iter().filter(|r| r.found.is_none()).count();
  println!(
    "known-invalid designed cases in the population: {}; no certified countermodel returned (cap): {missed}",
    known.len()
  );
  let capped = rows.iter().filter(|r| r.capped.is_some()).count();
  let slowest = rows
    .iter()
    .filter(|r| r.found.is_some())
    .map(|r| r.total)
    .fold(0.0, f64::max);
  println!(
    "cases hitting MAX_GROUND_VARS (capped): {capped}/{}; slowest model-found case: {slowest:.1} ms",
    rows.len()
  );
  println!("wall time: {:.1} s", start.elapsed().as_secs_f64());
}
