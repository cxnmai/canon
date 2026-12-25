//! `parse(print(t)) == t` on random terms built to provoke every hard case:
//! binder names that clash with free variables and with each other, the same
//! name at different types, polymorphic constants, and infix/prefix/binder notation.

use canon_kernel::{Term, Theory, Type};
use canon_syntax::{Assoc, Notation, parse_term, parse_type, print_term, print_type};

struct Rng(u64);
impl Rng {
  fn next(&mut self) -> u64 {
    let mut x = self.0;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    self.0 = x;
    x.wrapping_mul(0x2545_F491_4F6C_DD1D)
  }
  fn below(&mut self, n: u64) -> u64 {
    self.next() % n
  }
}

fn b() -> Type {
  Type::bool()
}
fn bb() -> Type {
  fun(b(), b())
}
fn a() -> Type {
  Type::var("a")
}

/// A theory with constants `and`, `not`, `all` (polymorphic binder), `T`, `I` (polymorphic).
fn setup() -> (Theory, Notation) {
  let mut thy = Theory::new();
  thy.new_constant("and", &fun(b(), bb())).unwrap();
  thy.new_constant("not", &bb()).unwrap();
  thy.new_constant("all", &fun(fun(a(), b()), b())).unwrap();
  thy.new_constant("T", &b()).unwrap();
  thy.new_constant("I", &fun(a(), a())).unwrap();
  let mut nota = Notation::default();
  nota
    .infix
    .push(("/\\".into(), "and".into(), 20, Assoc::Right));
  nota.prefix.push(("~".into(), "not".into(), 30));
  nota.binders.push(("!".into(), "all".into()));
  (thy, nota)
}

fn konst(n: &str, ty: Type) -> Term {
  Term::constant(n, ty).unwrap()
}

fn rand_term(rng: &mut Rng, ty: &Type, depth: u32) -> Term {
  // Deliberately tiny name pool, used at several types, so clashes are frequent.
  let names = ["x", "y", "T", "I"];
  let var = |rng: &mut Rng, ty: &Type| Term::free(names[rng.below(4) as usize], ty.clone()).unwrap();
  let app = |f: &Term, x: &Term| Term::comb(f, x).unwrap();
  if depth == 0 || rng.below(5) == 0 {
    return if *ty == b() && rng.below(3) == 0 {
      konst("T", b())
    } else {
      var(rng, ty)
    };
  }
  let d = depth - 1;
  if *ty == b() {
    match rng.below(7) {
      0 => app(&rand_term(rng, &bb(), d), &rand_term(rng, &b(), d)),
      1 => {
        let s = if rng.below(2) == 0 { b() } else { bb() };
        Term::mk_eq(&rand_term(rng, &s, d), &rand_term(rng, &s, d)).unwrap()
      },
      2 => app(&app(&konst("and", fun(b(), bb())), &rand_term(rng, &b(), d)), &rand_term(rng, &b(), d)),
      3 => app(&konst("not", bb()), &rand_term(rng, &b(), d)),
      4 => {
        let s = if rng.below(2) == 0 { b() } else { bb() };
        let v = var(rng, &s);
        let body = rand_term(rng, &b(), d);
        let lam = Term::abs(&v, &body).unwrap();
        app(&konst("all", fun(fun(s, b()), b())), &lam)
      },
      5 => app(&konst("I", bb()), &rand_term(rng, &b(), d)),
      _ => app(&rand_term(rng, &bb(), d), &rand_term(rng, &b(), d)),
    }
  } else {
    match rng.below(3) {
      0 => {
        let v = var(rng, &b());
        Term::abs(&v, &rand_term(rng, &b(), d)).unwrap()
      },
      1 => konst("not", bb()),
      _ => app(&konst("I", fun(bb(), bb())), &rand_term(rng, &bb(), d)),
    }
  }
}

#[test]
fn parse_print_round_trip_on_random_terms() {
  let (thy, nota) = setup();
  let mut rng = Rng(0xC0DE_0001);
  let (mut renamed, mut polymorphic_notation) = (0, 0);
  for i in 0..3000 {
    let ty = if rng.below(4) == 0 { bb() } else { b() };
    let t = rand_term(&mut rng, &ty, 5);
    thy.refl(&t).expect("generator produces well-formed terms");
    let s = print_term(&t, &thy, &nota);
    // Binder renaming (a clash was avoided) and inferred polymorphic notation must occur often.
    renamed += usize::from(s.contains("' :"));
    polymorphic_notation += usize::from(s.contains("! ") || s.contains(" = "));
    let back = parse_term(&s, &thy, &nota).unwrap_or_else(|e| panic!("#{i}: {e}\n  printed: {s}"));
    assert_eq!(back, t, "#{i}: round trip changed the term\n  printed: {s}");
    assert_eq!(print_term(&back, &thy, &nota), s, "#{i}: printing is not stable");
  }
  assert!(renamed > 100, "too few binder clashes exercised: {renamed}");
  assert!(polymorphic_notation > 500, "too few polymorphic notation uses: {polymorphic_notation}");
}

#[test]
fn types_round_trip() {
  let mut thy = Theory::new();
  thy.new_type("list", 1).unwrap();
  thy.new_type("pair", 2).unwrap();
  let list = |t: Type| tapp("list", vec![t]);
  let cases = [
    b(),
    a(),
    fun(fun(b(), a()), list(list(b()))),
    tapp("pair", vec![fun(b(), b()), list(a())]),
  ];
  for ty in cases {
    let s = print_type(&ty);
    assert_eq!(parse_type(&s, &thy).unwrap(), ty, "{s}");
  }
  assert!(parse_type("list list bool", &thy).is_err());
}

#[test]
fn readable_output_and_errors() {
  let (thy, nota) = setup();
  let p = |s: &str| parse_term(s, &thy, &nota);
  // Notation, precedence and inferred polymorphic instances.
  let t = p("! x : bool. ~ x /\\ T = (y : bool)").unwrap();
  assert_eq!(print_term(&t, &thy, &nota), "! x : bool. ~ x /\\ T = (y : bool)");
  // A free variable that an enclosing binder would capture is rejected.
  assert!(
    p("\\x : bool. (x : bool)")
      .unwrap_err()
      .msg
      .contains("captured")
  );
  // ...but the same name at another type is a different variable.
  assert!(p("\\x : bool. (x : 'a) = (x : 'a)").is_ok());
  assert!(p("z").unwrap_err().msg.contains("unknown name z"));
  assert!(p("I").unwrap_err().msg.contains("needs its type"));
  assert!(
    p("(x : bool) = (y : bool) = (z : bool)")
      .unwrap_err()
      .msg
      .contains("non-associative")
  );
  assert!(
    p("(x : bool) = (f : 'a)")
      .unwrap_err()
      .msg
      .contains("`=` joins two of the same kind, but `x` is a statement and `f` is a 'a")
  );
}

fn fun(a: Type, b: Type) -> Type {
  Type::fun(a, b).unwrap()
}
fn tapp(op: &str, args: Vec<Type>) -> Type {
  Type::app(op, args).unwrap()
}

#[test]
fn several_names_abbreviate_nested_binders() {
  let (thy, nota) = setup();
  let p = |s: &str| parse_term(s, &thy, &nota).unwrap();
  assert_eq!(p("! x y : bool. x = y"), p("! x : bool. ! y : bool. x = y"));
  assert_eq!(p("\\x y : bool. x = y"), p("\\x : bool. \\y : bool. x = y"));
  // Inner names shadow outer ones in order: in `\x x : bool. x` the body is the inner x.
  assert_eq!(p("\\x x : bool. x"), p("\\y : bool. \\x : bool. x"));
}
