//! Untyped binders, big numerals and names that cannot be typed.

use canon_kernel::{Term, Theory, Type};
use canon_syntax::{Assoc, Notation, numeral_big, numeral_value_big, parse_term, parse_term_with, print_term};
use num_bigint::BigUint;
use std::time::Instant;

fn fun(a: Type, b: Type) -> Type {
  Type::fun(a, b).unwrap()
}

/// Four sorts, a predicate over each (`p0 … p3`), `every`, `and`, and the
/// binary numerals.
fn setup() -> (Theory, Notation) {
  let mut thy = Theory::new();
  let b = Type::bool();
  thy
    .new_constant("and", &fun(b.clone(), fun(b.clone(), b.clone())))
    .unwrap();
  let a = Type::var("a");
  thy
    .new_constant("forall", &fun(fun(a, b.clone()), b.clone()))
    .unwrap();
  thy.new_type("num", 0).unwrap();
  let num = Type::app("num", vec![]).unwrap();
  thy.new_constant("num_zero", &num).unwrap();
  for c in ["num_bit0", "num_bit1"] {
    thy.new_constant(c, &fun(num.clone(), num.clone())).unwrap();
  }
  for i in 0..4 {
    let sort = format!("s{i}");
    thy.new_type(&sort, 0).unwrap();
    let ty = Type::app(&sort, vec![]).unwrap();
    thy
      .new_constant(&format!("p{i}"), &fun(ty, b.clone()))
      .unwrap();
  }
  let mut nota = Notation::default();
  nota
    .infix
    .push(("&".into(), "and".into(), 20, Assoc::Right));
  nota.binders.push(("every".into(), "forall".into()));
  (thy, nota)
}

/// One declared word per sort: the candidates for an untyped binder.
fn words() -> Vec<(String, Type)> {
  (0..4)
    .map(|i| (format!("w{i}"), Type::app(&format!("s{i}"), vec![]).unwrap()))
    .collect()
}

#[test]
fn nested_untyped_binders_parse_in_time_linear_in_depth() {
  let (thy, nota) = setup();
  // Variable i is used (at sort i mod 4) only after every binder: a wrong
  // guess for the outermost one shows at the very end.
  let depth = 14;
  let mut src = String::new();
  for i in 0..depth {
    src.push_str(&format!("every x{i}. "));
  }
  let uses: Vec<String> = (0..depth)
    .rev()
    .map(|i| format!("p{} x{i}", i % 4))
    .collect();
  src.push_str(&uses.join(" & "));
  let start = Instant::now();
  let t = parse_term_with(&src, &thy, &nota, &words()).unwrap();
  assert!(start.elapsed().as_secs() < 5, "took {:?}", start.elapsed());
  assert_eq!(parse_term_with(&print_term(&t, &thy, &nota), &thy, &nota, &words()).unwrap(), t);
}

#[test]
fn an_unused_inner_variable_is_reported_as_unfixed() {
  let (thy, nota) = setup();
  let e = parse_term_with("every x. every y. p0 x", &thy, &nota, &words()).unwrap_err();
  assert!(e.msg.contains("does not fix the type of `y`"), "{}", e.msg);
  let e = parse_term_with("every x. every y. every z. p1 y & p0 z", &thy, &nota, &words()).unwrap_err();
  assert!(e.msg.contains("does not fix the type of `x`"), "{}", e.msg);
}

#[test]
fn a_mistake_after_a_fitting_binder_is_still_reported() {
  let (thy, nota) = setup();
  let e = parse_term_with("every x. p2 x & nothing", &thy, &nota, &words()).unwrap_err();
  assert!(e.msg.contains("unknown name nothing"), "{}", e.msg);
}

#[test]
fn numerals_have_no_upper_limit_below_the_depth_bound() {
  let (thy, nota) = setup();
  let v = BigUint::from(3u8).pow(300);
  let t = numeral_big(&thy, &v).unwrap();
  assert_eq!(numeral_value_big(&t), Some(v.clone()));
  let text = print_term(&t, &thy, &nota);
  assert_eq!(text, v.to_string());
  assert_eq!(parse_term(&text, &thy, &nota).unwrap(), t);
  // Not canonical: a leading zero bit.
  let bad = Term::comb(
    &Term::constant("num_bit0", fun(t.ty().clone(), t.ty().clone())).unwrap(),
    &Term::constant("num_zero", t.ty().clone()).unwrap(),
  )
  .unwrap();
  assert_eq!(numeral_value_big(&bad), None);
}

#[test]
fn internal_binder_names_do_not_print_as_names() {
  let (thy, nota) = setup();
  let s0 = Type::app("s0", vec![]).unwrap();
  let v = Term::free("rule·0", s0.clone()).unwrap();
  let p0 = Term::constant("p0", fun(s0.clone(), Type::bool())).unwrap();
  let body = Term::comb(&p0, &v).unwrap();
  let forall = Term::constant("forall", fun(fun(s0, Type::bool()), Type::bool())).unwrap();
  let t = Term::comb(&forall, &Term::abs(&v, &body).unwrap()).unwrap();
  let text = print_term(&t, &thy, &nota);
  assert!(!text.contains('·'), "{text}");
  assert_eq!(parse_term(&text, &thy, &nota).unwrap(), t);
}
