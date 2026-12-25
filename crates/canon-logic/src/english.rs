//! Verbalizer: core-notation terms to English, so audit output and premise
//! confirmations are readable by non-logicians. Untrusted presentation only;
//! it never touches the kernel's trust boundary.
//!
//! # Glosses
//! A [`Glosses`] map says how to speak a vocabulary word:
//! - unary predicate `p`: `x <phrase>` (`"is a detainee"`, `"deserves POW status"`);
//! - relation `r`: `x <phrase> y` (`"shaves"`);
//! - bool atom: the whole sentence (`"the theory is true"`);
//! - individual: its name (`"Dana"`).
//! - a constant with shape `m r p w` (a modal such as `must`): the verb, read
//!   `it <gloss> be that <p at w>`.
//!
//! # Defaults (no gloss)
//! - bool atom `some_flag`: `some flag holds` (`_` becomes a space);
//! - predicate / relation / function `f` applied to `a, b`: `f(a, b)`, verbatim;
//! - individuals: their name; bound variables: the binder's name, primed when
//!   it would clash with a free name or an enclosing binder;
//! - a lambda `\x. x = c or x = d` is the set `{c, d}`; `\x. F` is `nobody`,
//!   `\x. T` is `everybody`; any other bool lambda is `{x | sentence}`.
//!
//! # Quantifiers
//! A predicate-guarded `every x. P x => Q` with glossed `P`, `Q` reads
//! `every detainee is a lawful combatant` (when `P`'s gloss is `is a(n) N`) or
//! `everything that deserves POW status is a lawful combatant`; with a negated
//! `Q`, `no detainee is a lawful combatant` (never the scope-ambiguous
//! "every ... is not"). Existentials read `some detainee is a lawful
//! combatant`. Anything else is `for every x, ...` / `for every N x, ...` /
//! `for every x such that G, ...` / `there is some x such that ...`.
//! The domain noun is the type variable's name when it is a word (`'person`),
//! else `thing`.
//!
//! # Grouping
//! Connectives are always explicit: `both A and B`, `either A or B`,
//! `A, B, and C` (antecedents), `all of these hold: A, B, and C`, `at least
//! one of these holds: ...`,
//! `if A, then B`, `A exactly when B`. A group whose operands are themselves
//! groups is delimited with a comma on the left operand
//! (`both either A or B, and C`); anything deeper, and every `if`/`exactly
//! when`/quantifier/modal sentence used as an operand, goes in parentheses.
//! Negation of a glossed predicate is spoken on its verb phrase ([`negate_vp`]:
//! `is not a detainee`, `does not deserve POW status`); bool-atom sentences are
//! negated at their first `is`/`are`/`was`/`were`/`has`/`can`/`will`, unless
//! they are about `all`, `some` or the like; anything else is
//! `it is not the case that ...`.
//!
//! The first word of a bool sentence is capitalized when it is a lowercase
//! word of two or more letters, or the article `a` (not a symbol named `a`), and the sentence ends
//! with a period.

use crate::Logic;
use canon_kernel::{Term, Type, TypeKind, View};
use std::collections::{BTreeMap, BTreeSet};

/// How to say a vocabulary word. Unary predicate `p`: `x <phrase>` ("is a
/// detainee", "deserves POW status"). Relation `r`: `x <phrase> y` ("shaves").
/// Bool atom: the whole sentence ("the theory is true"). Individual: its name
/// ("Dana").
#[derive(Clone, Debug, Default)]
pub struct Glosses(
  pub BTreeMap<String, String>,
  /// A second form of a meaning, by the meaning: how it is denied (`votes`:
  /// `does not vote`), or `they` for a name of several things.
  pub BTreeMap<String, String>,
);

impl Glosses {
  /// The verb phrase `vp` denied: as the file says it, else worked out.
  fn negate_vp(&self, vp: &str) -> Option<String> {
    self.1.get(vp).cloned().or_else(|| negate_vp(vp))
  }

  /// The sentence `s` denied, likewise.
  fn negate_sentence(&self, s: &str) -> Option<String> {
    self.1.get(s).cloned().or_else(|| negate_sentence(s))
  }

  /// Whether `subj` names several things ("the deaths", "the parents of Ann").
  fn several(&self, subj: &str) -> bool {
    self.1.iter().any(|(name, form)| {
      form == "they"
        && subj
          .strip_prefix(name.as_str())
          .is_some_and(|rest| rest.is_empty() || rest.starts_with(' '))
    })
  }

  /// `vp` as it is said of `subj`.
  fn agree(&self, subj: &str, vp: &str) -> String {
    agree(if self.several(subj) { "they" } else { subj }, vp)
  }
}

/// Verbalize `t`: a bool term becomes a capitalized sentence ending in a
/// period; any other term becomes a noun phrase.
pub fn english(l: &Logic, t: &Term, g: &Glosses) -> String {
  let t = &l.unlift(t);
  let mut fv = BTreeSet::new();
  t.free_vars(&mut fv);
  let mut cx = Cx {
    l,
    g,
    frees: fv.into_iter().map(|(n, _)| n.to_string()).collect(),
    scope: Vec::new(),
  };
  if t.ty().is_bool() {
    let symbol_a = cx.frees.iter().any(|f| f == "a");
    finish(&cx.sent(t).s, symbol_a)
  } else {
    cx.text(t)
  }
}

/// `symbol_a`: the formula has a symbol named `a`, so a leading `a` may be
/// that symbol (kept as written) rather than the article.
fn finish(s: &str, symbol_a: bool) -> String {
  let first: String = s.chars().take_while(|c| !c.is_whitespace()).collect();
  let cap = first == "a" && !symbol_a || first.chars().count() >= 2 && first.chars().all(|c| c.is_alphabetic() && c.is_lowercase());
  let mut out = String::with_capacity(s.len() + 1);
  let mut cs = s.chars();
  if let (true, Some(c)) = (cap, cs.next()) {
    out.extend(c.to_uppercase());
    out.push_str(cs.as_str());
  } else {
    out.push_str(s);
  }
  // A meaning may end in an abbreviation ("works for Acme Inc.").
  if !out.ends_with('.') {
    out.push('.');
  }
  out
}

/// How many places for arguments a meaning marks: `gives _ to _`.
fn blanks(gloss: &str) -> usize {
  gloss.split(' ').filter(|w| *w == "_").count()
}

/// The meaning with its blanks filled in order.
fn fill(gloss: &str, args: &[String]) -> String {
  let mut next = args.iter();
  let words: Vec<&str> = gloss
    .split(' ')
    .map(|w| if w == "_" { next.next().map_or(w, String::as_str) } else { w })
    .collect();
  words.join(" ")
}

/// Whether a meaning ends where a statement goes: "Smith believes that".
fn takes_clause(gloss: &str) -> bool {
  [" that", " whether", " if"]
    .iter()
    .any(|w| gloss.ends_with(w))
}

/// A rendered sentence. `lv`: 0 = self-delimiting atom; 1 = a group of atoms;
/// 2 = anything else (parenthesized when used as an operand). `open`: the text
/// runs to the end of the sentence (`if ..., then ...`, quantifiers, modals).
#[derive(Clone)]
struct Frag {
  s: String,
  lv: u8,
  open: bool,
}

fn atomf(s: String) -> Frag {
  Frag { s, lv: 0, open: false }
}

/// An atomic sentence and, when it has one, its negation spoken on the verb.
struct Atom {
  f: Frag,
  neg: Option<String>,
}

enum K<'a> {
  And(&'a Term, &'a Term),
  Or(&'a Term, &'a Term),
  Imp(&'a Term, &'a Term),
  Iff(&'a Term, &'a Term),
  Not(&'a Term),
  All(&'a Term),
  Ex(&'a Term),
  /// `ought`, `may` or `always` and its body.
  Modal(&'static str, &'a Term),
  True,
  False,
  Other,
}

/// How a quantified body speaks about the bound variable.
struct Guard {
  noun: Option<String>,
  vp: Option<String>,
}

enum Qf {
  Pos(String),
  /// The verb phrase and its negation.
  Neg(String, String),
  Gen,
}

struct Cx<'a> {
  l: &'a Logic,
  g: &'a Glosses,
  frees: BTreeSet<String>,
  scope: Vec<String>,
}

fn spine(t: &Term) -> (&Term, Vec<&Term>) {
  let mut args = Vec::new();
  let mut h = t;
  while let Some((f, x)) = h.dest_comb() {
    args.push(x);
    h = f;
  }
  args.reverse();
  (h, args)
}

/// `a + b` or `a * b`: the operator's word and the operands.
fn arith(t: &Term) -> Option<(&'static str, &Term, &Term)> {
  let (h, args) = spine(t);
  let View::Const(c, _) = h.view() else { return None };
  let op = match &**c {
    "num_add" => "plus",
    "num_mul" => "times",
    _ => return None,
  };
  match args.as_slice() {
    [a, b] => Some((op, a, b)),
    _ => None,
  }
}

fn is_var(t: &Term, name: &str) -> bool {
  matches!(t.view(), View::Free(n, _) if &**n == name)
}

fn mentions(t: &Term, v: &Term) -> bool {
  match v.view() {
    View::Free(n, ty) => t.has_free(n, ty),
    _ => false,
  }
}

fn paren(s: &str) -> String {
  format!("({s})")
}

fn wrap(f: &Frag) -> String {
  if f.lv == 2 { paren(&f.s) } else { f.s.clone() }
}

/// No connective words that would make a textual negation insertion unsafe.
fn simple_phrase(s: &str) -> bool {
  const CLAUSE: [&str; 21] = [
    "who", "whom", "whose", "which", "what", "whatever", "where", "when", "whether", "how", "why", "because", "since", "while", "although",
    "unless", "until", "once", "after", "before", "whoever",
  ];
  [" and ", " or ", " if ", " that ", " then ", ","]
    .iter()
    .all(|w| !s.contains(w))
    && s.split_whitespace().all(|w| !CLAUSE.contains(&w))
}

/// Whether `rest` after `has` starts with a past participle (`has been`,
/// `has consented`, `has always gone`): then `has` is an auxiliary and takes
/// `not` directly.
fn perfect(rest: &str) -> bool {
  const IRREGULAR: [&str; 58] = [
    "become",
    "begun",
    "borne",
    "bought",
    "broken",
    "brought",
    "built",
    "caught",
    "chosen",
    "come",
    "done",
    "drawn",
    "driven",
    "eaten",
    "fallen",
    "felt",
    "forgiven",
    "forgotten",
    "fought",
    "found",
    "given",
    "gone",
    "got",
    "gotten",
    "grown",
    "had",
    "heard",
    "held",
    "hidden",
    "kept",
    "known",
    "learnt",
    "led",
    "left",
    "lent",
    "lost",
    "made",
    "meant",
    "met",
    "paid",
    "proven",
    "risen",
    "said",
    "seen",
    "sent",
    "shown",
    "sold",
    "spent",
    "spoken",
    "stolen",
    "stood",
    "sworn",
    "taken",
    "taught",
    "thought",
    "told",
    "won",
    "written",
  ];
  let next = rest.split(' ').find(|w| !is_adverb(w)).unwrap_or("");
  next == "been" || IRREGULAR.contains(&next) || (next.len() >= 4 && next.ends_with("ed") && !(next.ends_with("eed") && next.len() <= 5))
}

/// An adverb that may stand before a verb (`always votes`).
fn is_adverb(w: &str) -> bool {
  const ADVERBS: [&str; 13] = [
    "always",
    "already",
    "also",
    "ever",
    "just",
    "never",
    "now",
    "often",
    "only",
    "seldom",
    "sometimes",
    "still",
    "then",
  ];
  ADVERBS.contains(&w) || w.len() > 4 && w.ends_with("ly")
}

/// A verb phrase as its leading adverbs, its verb and the rest.
fn split_vp(vp: &str) -> (&str, &str, &str) {
  let mut at = 0;
  while let Some((w, rest)) = vp[at..].split_once(' ')
    && is_adverb(w)
    && !rest.is_empty()
  {
    at = vp.len() - rest.len();
  }
  let (verb, rest) = vp[at..]
    .split_once(' ')
    .map_or((&vp[at..], ""), |(v, r)| (v, r));
  (vp[..at].trim_end(), verb, rest)
}

/// The words, those there are, with a space between them.
fn join(words: &[&str]) -> String {
  let kept: Vec<&str> = words.iter().copied().filter(|w| !w.is_empty()).collect();
  kept.join(" ")
}

/// The pronoun subjects whose verb is not the third-person singular one,
/// with the form of `be` they take.
fn pronoun_be(subj: &str) -> Option<&'static str> {
  match subj {
    "I" => Some("am"),
    "we" | "you" | "they" | "We" | "You" | "They" => Some("are"),
    _ => None,
  }
}

/// A verb phrase glossed for a third-person singular subject, said of
/// `subj`: `I prevent`, `we are`, `you have`.
fn agree(subj: &str, vp: &str) -> String {
  let Some(be) = pronoun_be(subj) else {
    return vp.to_string();
  };
  let (adverbs, verb, rest) = split_vp(vp);
  let verb = match verb {
    "is" | "are" => be.to_string(),
    "was" | "were" if subj != "I" => "were".to_string(),
    "has" => "have".to_string(),
    "does" => "do".to_string(),
    "goes" => "go".to_string(),
    "can" | "cannot" | "will" | "would" | "should" | "must" | "may" | "might" | "was" => verb.to_string(),
    _ => base_form(verb),
  };
  join(&[adverbs, &verb, rest])
}

/// A verb phrase in the base form a modal takes: "is credited" to "be
/// credited", "votes" to "vote". `None` when the words alone do not give
/// one: a past form (`lost the case`), another modal (`must leave`), or a
/// phrase that is already negated (`does not eat meat`).
fn base_vp(vp: &str) -> Option<String> {
  let (adverbs, verb, rest) = split_vp(vp);
  if rest == "not" || rest.starts_with("not ") {
    return None;
  }
  let base = match verb {
    "is" | "are" => "be".to_string(),
    "has" => "have".to_string(),
    "can" => "be able to".to_string(),
    _ if verb.ends_with('s') && verb != "was" => base_form(verb),
    _ => return None,
  };
  Some(join(&[adverbs, &base, rest]))
}

/// A third-person verb's base form ("carries" to "carry", "votes" to "vote").
fn base_form(verb: &str) -> String {
  const SPECIAL: [(&str, &str); 8] = [
    ("aches", "ache"),
    ("caches", "cache"),
    ("belies", "belie"),
    ("underlies", "underlie"),
    ("unties", "untie"),
    ("quizzes", "quiz"),
    ("focuses", "focus"),
    ("biases", "bias"),
  ];
  if let Some((_, base)) = SPECIAL.iter().find(|(v, _)| *v == verb) {
    return base.to_string();
  }
  if let Some(stem) = verb.strip_suffix("ies") {
    // `lies`, `dies`, `ties`: one letter before `ies`; `tries`, `carries`: `y`.
    if stem.chars().count() == 1 {
      format!("{stem}ie")
    } else {
      format!("{stem}y")
    }
  } else if ["sses", "shes", "ches", "xes", "zzes", "tzes", "oes"]
    .iter()
    .any(|e| verb.ends_with(e))
  {
    verb[..verb.len() - 2].to_string()
  } else if let Some(stem) = verb.strip_suffix('s') {
    stem.to_string()
  } else {
    verb.to_string()
  }
}

/// Negate a third-person singular verb phrase that follows its subject:
/// `is X` gives `is not X`, `has X` gives `does not have X`, `can X` gives
/// `cannot X`, `will X` gives `will not X`, and any other `Vs X` gives
/// `does not V X` (`deserves POW status` gives `does not deserve POW status`).
/// `is not X` gives `is X` back.
///
/// `None` when the words alone do not give the negation: the verb is not a
/// present-tense third-person form (`lost the case`), it is `must`, `may` or
/// the like (`must not` is no denial of `must`), the phrase has `never` or
/// another adverb that `not` cannot simply go before, or it is `does not V`.
pub fn negate_vp(vp: &str) -> Option<String> {
  let (adverbs, verb, rest) = split_vp(vp);
  if !adverbs.is_empty() {
    // "always votes": "does not always vote".
    if !matches!(adverbs, "always" | "often" | "usually" | "normally" | "regularly")
      || !verb.ends_with('s')
      || matches!(verb, "is" | "was" | "has")
    {
      return None;
    }
    return Some(join(&["does not", adverbs, &base_form(verb), rest]));
  }
  if rest.split(' ').any(|w| w == "never") {
    return None;
  }
  let affirmed = rest.strip_prefix("not ");
  let negated = |verb: &str, not: &str| Some(affirmed.map_or_else(|| join(&[not, rest]), |r| join(&[verb, r])));
  match verb {
    "is" | "are" | "was" | "were" => negated(verb, &format!("{verb} not")),
    "has" if affirmed.is_some() || perfect(rest) => negated(verb, "has not"),
    "has" => Some(join(&["does not have", rest])),
    "can" => negated(verb, "cannot"),
    "cannot" => Some(join(&["can", rest])),
    "will" | "would" => negated(verb, &format!("{verb} not")),
    "does" if affirmed.is_some() => None,
    _ => verb
      .ends_with('s')
      .then(|| join(&["does not", &base_form(verb), &under_not(rest)])),
  }
}

/// The rest of a verb phrase after "does not": "sacrifices something" is
/// denied by "does not sacrifice anything".
fn under_not(rest: &str) -> String {
  let mut words: Vec<&str> = rest.split(' ').collect();
  // Only the verb's own object: what comes later may be inside a clause.
  for w in words.iter_mut().take(3) {
    match *w {
      "something" => *w = "anything",
      "somebody" => *w = "anybody",
      "someone" => *w = "anyone",
      "that" | "who" | "which" | "whether" | "when" | "if" => break,
      _ => continue,
    }
    break;
  }
  words.join(" ")
}

/// Negate a whole sentence by its first auxiliary verb.
fn negate_sentence(s: &str) -> Option<String> {
  // "All birds cannot fly" would not deny "all birds can fly".
  const QUANTIFIED: [&str; 24] = [
    "all",
    "any",
    "anybody",
    "anyone",
    "anything",
    "both",
    "each",
    "either",
    "every",
    "everybody",
    "everyone",
    "everything",
    "few",
    "many",
    "most",
    "neither",
    "no",
    "nobody",
    "none",
    "nothing",
    "only",
    "some",
    "somebody",
    "someone",
  ];
  let first = s.split(' ').next().unwrap_or("").to_lowercase();
  if !simple_phrase(s) || QUANTIFIED.contains(&first.as_str()) || first == "something" || s.split(' ').any(|w| w == "never") {
    return None;
  }
  // "it rains": "it does not rain".
  if let Some(vp) = s.strip_prefix("it ")
    && let (adverbs, verb, _) = split_vp(vp)
    && adverbs.is_empty()
    && verb.ends_with('s')
  {
    return negate_vp(vp).map(|vp| format!("it {vp}"));
  }
  let at = [" is ", " are ", " was ", " were ", " has ", " can ", " cannot ", " will "]
    .into_iter()
    .filter_map(|v| s.find(v))
    .min()?;
  let vp = negate_vp(&s[at + 1..])?;
  Some(format!("{} {vp}", &s[..at]))
}

fn noun_of(vp: &str) -> Option<&str> {
  vp.strip_prefix("is a ")
    .or_else(|| vp.strip_prefix("is an "))
}

/// Verb phrases in a row: `votes and drives`, `votes, drives, and sings`.
fn join_vps(mut vps: Vec<String>, word: &str) -> String {
  let last = vps.pop().unwrap_or_default();
  match vps.as_slice() {
    [] => last,
    [one] => format!("{one} {word} {last}"),
    _ => format!("{}, {word} {last}", vps.join(", ")),
  }
}

/// A noun phrase about several: "teachers", "members of the party".
fn plural(noun: &str) -> String {
  const SPECIAL: [(&str, &str); 14] = [
    ("person", "people"),
    ("man", "men"),
    ("woman", "women"),
    ("child", "children"),
    ("foot", "feet"),
    ("tooth", "teeth"),
    ("mouse", "mice"),
    ("life", "lives"),
    ("wife", "wives"),
    ("thief", "thieves"),
    ("hypothesis", "hypotheses"),
    ("crisis", "crises"),
    ("criterion", "criteria"),
    ("phenomenon", "phenomena"),
  ];
  const AFTER: [&str; 12] = ["of", "in", "on", "at", "to", "for", "from", "with", "by", "who", "that", "which"];
  let words: Vec<&str> = noun.split(' ').collect();
  let head = words
    .iter()
    .position(|w| AFTER.contains(w))
    .unwrap_or(words.len())
    .saturating_sub(1);
  let w = words[head];
  let vowel = |c: char| "aeiou".contains(c);
  let many = if let Some((_, p)) = SPECIAL.iter().find(|(s, _)| *s == w) {
    (*p).to_string()
  } else if let Some(stem) = w
    .strip_suffix("man")
    .filter(|s| s.len() > 2 && *s != "hu" && *s != "Ger")
  {
    format!("{stem}men")
  } else if let Some(stem) = w
    .strip_suffix('y')
    .filter(|s| !s.ends_with(vowel) && !s.is_empty())
  {
    format!("{stem}ies")
  } else if ["s", "x", "z", "ch", "sh"].iter().any(|e| w.ends_with(e)) {
    format!("{w}es")
  } else {
    format!("{w}s")
  };
  let mut out: Vec<&str> = words.clone();
  out[head] = &many;
  out.join(" ")
}

/// A verb phrase said of several: "are teachers", "vote".
fn plural_vp(vp: &str) -> String {
  match noun_of(vp) {
    Some(n) => format!("are {}", plural(n)),
    None => {
      let vp = agree("they", vp);
      vp.strip_suffix(" itself")
        .map_or(vp.clone(), |v| format!("{v} themselves"))
    },
  }
}

fn type_word(ty: &Type) -> String {
  match ty.kind() {
    TypeKind::Var(n) => {
      let n = n.trim_end_matches('·');
      let n = n.trim_start_matches('\'');
      if n.chars().count() >= 2 && n.chars().all(char::is_alphabetic) {
        return n.to_string();
      }
    },
    TypeKind::App(op, args) if args.is_empty() && &**op != "bool" && op.chars().count() >= 2 => {
      return op.to_string();
    },
    TypeKind::App(..) => {},
  }
  "thing".to_string()
}

fn article(w: &str) -> &'static str {
  if w.starts_with(['a', 'e', 'i', 'o', 'u']) { "an" } else { "a" }
}

/// `who` after a noun for people, `that` after any other.
fn relative(noun: &str) -> &'static str {
  const PEOPLE: [&str; 24] = [
    "person",
    "people",
    "man",
    "men",
    "woman",
    "women",
    "child",
    "human",
    "individual",
    "citizen",
    "patient",
    "student",
    "voter",
    "worker",
    "employee",
    "applicant",
    "doctor",
    "teacher",
    "driver",
    "defendant",
    "victim",
    "player",
    "member",
    "agent",
  ];
  if PEOPLE.contains(&noun) { "who" } else { "that" }
}

/// ("every ...", "no ...", "some ...") for a domain word.
fn dets(word: &str) -> (String, String, String) {
  if word == "thing" {
    ("everything".into(), "nothing".into(), "something".into())
  } else {
    (format!("every {word}"), format!("no {word}"), format!("some {word}"))
  }
}

impl<'a> Cx<'a> {
  fn kind<'t>(&self, t: &'t Term) -> K<'t> {
    if let Some((l, r)) = t.dest_eq() {
      return if l.ty().is_bool() { K::Iff(l, r) } else { K::Other };
    }
    let (h, args) = spine(t);
    let View::Const(n, _) = h.view() else {
      return K::Other;
    };
    if self.l.user_definition(n).is_some() {
      return K::Other;
    }
    match (&**n, args.as_slice()) {
      ("and", [a, b]) => K::And(a, b),
      ("or", [a, b]) => K::Or(a, b),
      ("imp", [a, b]) => K::Imp(a, b),
      ("not", [a]) => K::Not(a),
      ("forall", [f]) => K::All(f),
      ("ought", [a]) => K::Modal("ought", a),
      ("may", [a]) => K::Modal("may", a),
      ("always", [a]) => K::Modal("always", a),
      ("exists", [f]) => K::Ex(f),
      ("T", []) => K::True,
      ("F", []) => K::False,
      _ => K::Other,
    }
  }

  fn gloss(&self, name: &str) -> Option<&'a str> {
    if self.scope.iter().any(|s| s == name) {
      return None;
    }
    self.g.0.get(name).map(String::as_str)
  }

  /// Open a binder with a fresh name: `(name, body)`. Pushes the scope; the
  /// caller pops it.
  fn open(&mut self, abs: &Term) -> Option<(String, Term, Term)> {
    let View::Abs(h, _) = abs.view() else {
      return None;
    };
    let mut name = if h.is_empty() { "x".to_string() } else { h.to_string() };
    while self.frees.contains(&name) || self.scope.contains(&name) {
      name.push('\'');
    }
    let (v, body) = abs.dest_abs(&name)?.ok()?;
    self.scope.push(name.clone());
    Some((name, v, body))
  }

  fn fallback(&self, t: &Term) -> Frag {
    atomf(self.l.print(t))
  }

  fn flatten<'t>(&self, t: &'t Term, and: bool, out: &mut Vec<&'t Term>) {
    match (self.kind(t), and) {
      (K::And(a, b), true) | (K::Or(a, b), false) => {
        self.flatten(a, and, out);
        self.flatten(b, and, out);
      },
      _ => out.push(t),
    }
  }

  fn sent(&mut self, t: &Term) -> Frag {
    if let Some((op, k, p)) = self.l.dest_count(t) {
      return self.count(op, k, p);
    }
    if let Some(things) = self.l.dest_distinct(t) {
      let mut named: Vec<String> = things.into_iter().map(|x| self.text(x)).collect();
      let last = named.pop().unwrap_or_default();
      let all = if named.len() > 1 { "all " } else { "" };
      return Frag {
        s: format!("{} and {last} are {all}different", named.join(", ")),
        lv: 1,
        open: false,
      };
    }
    match self.kind(t) {
      K::And(..) => self.group(t, true),
      K::Or(..) => self.group(t, false),
      K::Imp(a, b) => self.imp(a, b),
      K::Iff(a, b) => {
        let l = self.sent(a);
        let r = self.sent(b);
        let ls = if l.lv >= 1 { paren(&l.s) } else { l.s };
        Frag {
          s: format!("{ls} exactly when {}", wrap(&r)),
          lv: 2,
          open: false,
        }
      },
      K::Not(a) => self.not(a),
      K::All(f) => self.quant(f, true),
      K::Ex(f) => self.quant(f, false),
      K::Modal(m, a) => self.modal(m, a, false),
      K::True => atomf("the trivial truth holds".into()),
      K::False => atomf("the absurdity holds".into()),
      K::Other => self.atom(t).f,
    }
  }

  fn group(&mut self, t: &Term, and: bool) -> Frag {
    let mut items = Vec::new();
    self.flatten(t, and, &mut items);
    let fr: Vec<Frag> = items.iter().map(|i| self.sent(i)).collect();
    let (first, word, list) = if and {
      ("both", "and", "all of these hold:")
    } else {
      ("either", "or", "at least one of these holds:")
    };
    // A list ends where the sentence does: as an operand it is delimited.
    let lv = if fr.len() == 2 && fr.iter().all(|f| f.lv == 0) { 1 } else { 2 };
    let s = if let [l, r] = fr.as_slice() {
      let comma = if l.lv == 1 { "," } else { "" };
      format!("{first} {}{comma} {word} {}", wrap(l), wrap(r))
    } else {
      let (last, init) = fr.split_last().expect("a group has operands");
      let p = |f: &Frag| if f.lv >= 1 { paren(&f.s) } else { f.s.clone() };
      let init: Vec<String> = init.iter().map(p).collect();
      format!("{list} {}, {word} {}", init.join(", "), p(last))
    };
    Frag { s, lv, open: false }
  }

  fn imp(&mut self, a: &Term, b: &Term) -> Frag {
    let ante = self.antecedent(a);
    let cons = self.sent(b);
    let cons_s = if matches!(self.kind(b), K::Iff(..)) { paren(&cons.s) } else { cons.s };
    Frag {
      s: format!("if {ante}, then {cons_s}"),
      lv: 2,
      open: true,
    }
  }

  /// Conjunctions of atoms read as a bare list after `if`.
  fn antecedent(&mut self, a: &Term) -> String {
    if matches!(self.kind(a), K::And(..)) {
      let mut items = Vec::new();
      self.flatten(a, true, &mut items);
      let fr: Vec<Frag> = items.iter().map(|i| self.sent(i)).collect();
      if fr.iter().all(|f| f.lv == 0) {
        let mut ss: Vec<String> = fr.into_iter().map(|f| f.s).collect();
        return match ss.len() {
          2 => format!("{} and {}", ss[0], ss[1]),
          _ => {
            let last = ss.pop().expect("a conjunction has operands");
            format!("{}, and {last}", ss.join(", "))
          },
        };
      }
    }
    wrap(&self.sent(a))
  }

  fn not(&mut self, a: &Term) -> Frag {
    if let K::Modal(m, b) = self.kind(a) {
      return self.modal(m, b, true);
    }
    if matches!(self.kind(a), K::Other) && self.l.dest_count(a).is_none() && self.l.dest_distinct(a).is_none() {
      let at = self.atom(a);
      if let Some(neg) = at.neg {
        return atomf(neg);
      }
      let inner = if at.f.lv == 2 && !at.f.open { paren(&at.f.s) } else { at.f.s.clone() };
      return Frag {
        s: format!("it is not the case that {inner}"),
        lv: if at.f.lv == 0 { 1 } else { 2 },
        open: at.f.open,
      };
    }
    let f = self.sent(a);
    let inner = if f.lv == 2 && !f.open { paren(&f.s) } else { f.s.clone() };
    Frag {
      s: format!("it is not the case that {inner}"),
      lv: if f.lv == 0 { 1 } else { 2 },
      open: f.open,
    }
  }

  /// `ought X`, `may X`, `always X` (negated when `neg`). On a glossed
  /// atom the modal goes on the verb ("the payment ought to be credited");
  /// otherwise it opens the sentence. Duality fixes the wording: `not (may
  /// X)` says "ought not to", `may not X` says "need not".
  fn modal(&mut self, m: &str, a: &Term, neg: bool) -> Frag {
    let open = |s: String| Frag { s, lv: 2, open: true };
    if m == "always" {
      let body = self.sent(a).s;
      return open(if neg {
        format!("not in every situation is it so that {body}")
      } else {
        format!("in every situation, {body}")
      });
    }
    let (inner, inner_neg) = match self.kind(a) {
      K::Not(b) => (b, true),
      _ => (a, false),
    };
    // After duality: is it an obligation (else a permission), and of what polarity?
    let (oblige, pos) = match (m == "ought", neg) {
      (true, false) => (true, !inner_neg),
      (true, true) => (false, inner_neg),
      (false, false) => (false, !inner_neg),
      (false, true) => (true, inner_neg),
    };
    if let Some((subj, vp)) = self.subject_vp(inner)
      && let Some(base) = base_vp(&vp)
    {
      return atomf(match (oblige, pos) {
        (true, true) => format!("{subj} ought to {base}"),
        (true, false) => format!("{subj} ought not to {base}"),
        (false, true) => format!("{subj} may {base}"),
        (false, false) => format!("{subj} need not {base}"),
      });
    }
    // `pos` already carries the negation written inside the modal: `inner`
    // is the body without it.
    let body = self.sent(inner).s;
    open(match (oblige, pos) {
      (true, true) => format!("it is required that {body}"),
      (true, false) => format!("it is required that {}", self.not(inner).s),
      (false, true) => format!("it is permitted that {body}"),
      (false, false) => format!("it is not required that {body}"),
    })
  }

  /// Subject and verb phrase of a glossed atom about something (`credited x`).
  fn subject_vp(&mut self, t: &Term) -> Option<(String, String)> {
    let (h, args) = spine(t);
    let (View::Free(n, _) | View::Const(n, _)) = h.view() else {
      return None;
    };
    let g = self.gloss(n)?.to_string();
    match args.as_slice() {
      [a] => Some((self.text(a), g)),
      [a, rest @ ..] if blanks(&g) == rest.len() => {
        let rest: Vec<String> = rest.iter().map(|x| self.text(x)).collect();
        Some((self.text(a), fill(&g, &rest)))
      },
      [a, b] => {
        let (a, b) = (self.text(a), self.text(b));
        Some((a, format!("{g} {b}")))
      },
      _ => None,
    }
  }

  /// The verb phrase a unary glossed predicate or a reflexive glossed
  /// relation (`R x x`: `<gloss> itself`) says about the variable `x`.
  fn unary_vp(&self, t: &Term, x: &str) -> Option<String> {
    let (f, a) = t.dest_comb()?;
    if !is_var(a, x) {
      return None;
    }
    match f.view() {
      View::Free(n, _) | View::Const(n, _) => self.gloss(n).map(str::to_string),
      View::Comb(r, a0) if is_var(a0, x) => match r.view() {
        View::Free(n, _) | View::Const(n, _) => self.gloss(n).map(|g| {
          if blanks(g) == 1 {
            fill(g, &["itself".to_string()])
          } else {
            format!("{g} itself")
          }
        }),
        _ => None,
      },
      _ => None,
    }
  }

  fn qform(&self, q: &Term, x: &str) -> Qf {
    if let Some(vp) = self.unary_vp(q, x) {
      return Qf::Pos(vp);
    }
    if let K::Not(a) = self.kind(q)
      && let Some(vp) = self.unary_vp(a, x)
      && let Some(neg) = self.g.negate_vp(&vp)
    {
      return Qf::Neg(vp, neg);
    }
    // A joined conclusion must not start with a negation: "every N is
    // not A and B" has two scope readings.
    if let Some(vp) = self.vp_list(q, x)
      && let K::And(first, _) | K::Or(first, _) = self.kind(q)
      && self.unary_vp(first, x).is_some()
    {
      return Qf::Pos(vp);
    }
    Qf::Gen
  }

  /// A glossed unary verb phrase about `x`, or its negation.
  fn simple_vp(&self, t: &Term, x: &str) -> Option<String> {
    if let Some(vp) = self.unary_vp(t, x) {
      return Some(vp);
    }
    if let K::Not(a) = self.kind(t) {
      return self.unary_vp(a, x).and_then(|vp| self.g.negate_vp(&vp));
    }
    None
  }

  /// A verb phrase about `x`: a simple one, or a flat conjunction or
  /// disjunction of simple ones (`has the right of abode and is not
  /// excluded`, `becomes a citizen or is excluded`). Mixed groups are not
  /// joined, so the phrase never hides a grouping.
  fn vp_list(&self, t: &Term, x: &str) -> Option<String> {
    if let Some(vp) = self.simple_vp(t, x) {
      return Some(vp);
    }
    let (vps, word) = self.vp_items(t, x)?;
    Some(join_vps(vps, word))
  }

  /// The verb phrases about `x` that `t` joins, and the word joining them.
  fn vp_items(&self, t: &Term, x: &str) -> Option<(Vec<String>, &'static str)> {
    let (and, word) = match self.kind(t) {
      K::And(..) => (true, "and"),
      K::Or(..) => (false, "or"),
      _ => return None,
    };
    let mut items = Vec::new();
    self.flatten(t, and, &mut items);
    let vps = items
      .iter()
      .map(|i| self.simple_vp(i, x))
      .collect::<Option<Vec<String>>>()?;
    Some((vps, word))
  }

  /// A restriction on `x` that reads as `N`, `that VP`, or `N that VP`.
  fn guard(&self, g: &Term, x: &str) -> Option<Guard> {
    let vp_of = |t: &Term| self.vp_list(t, x);
    if let K::And(a, b) = self.kind(g)
      && let Some(n) = self
        .unary_vp(a, x)
        .as_deref()
        .and_then(noun_of)
        .map(str::to_string)
      && let Some(vp) = vp_of(b)
    {
      return Some(Guard { noun: Some(n), vp: Some(vp) });
    }
    let vp = vp_of(g)?;
    Some(match noun_of(&vp) {
      Some(n) if self.unary_vp(g, x).is_some() => Guard {
        noun: Some(n.to_string()),
        vp: None,
      },
      _ => Guard { noun: None, vp: Some(vp) },
    })
  }

  /// `every N that VP` / `no thing that VP` / ... for a restriction.
  fn np(det: &str, word: &str, gd: &Guard) -> String {
    let (every, no, some) = dets(word);
    let d = match det {
      "every" => every,
      "no" => no,
      _ => some,
    };
    match gd {
      Guard { noun: Some(n), vp: None } => format!("{} {n}", det),
      Guard { noun: Some(n), vp: Some(vp) } => format!("{} {n} that {vp}", det),
      Guard { noun: None, vp: Some(vp) } => format!("{d} that {vp}"),
      Guard { noun: None, vp: None } => d,
    }
  }

  fn quant(&mut self, abs: &Term, all: bool) -> Frag {
    let Some((x, v, body)) = self.open(abs) else {
      return self.fallback(abs);
    };
    let word = type_word(v.ty());
    let s = if all {
      self.forall_text(&x, &word, &body)
    } else {
      self.exists_text(&x, &word, &body)
    };
    self.scope.pop();
    Frag { s, lv: 2, open: true }
  }

  fn forall_text(&mut self, x: &str, word: &str, body: &Term) -> String {
    let (every, no, _) = dets(word);
    if let K::Iff(a, b) = self.kind(body)
      && let (Some(ga), Some(gb)) = (self.guard(a, x), self.guard(b, x))
      && let (Some(qa), Some(qb)) = (self.guard_vp(&ga), self.guard_vp(&gb))
    {
      let one = |gd: &Guard, vp: &str| format!("{} {vp}", Self::np("every", word, gd));
      return format!("{}, and {}", one(&ga, &qb), one(&gb, &qa));
    }
    if let K::Imp(g, q) = self.kind(body) {
      let qf = self.qform(q, x);
      if let Some(gd) = self.guard(g, x) {
        match qf {
          Qf::Pos(vp) => return format!("{} {vp}", Self::np("every", word, &gd)),
          Qf::Neg(vp, _) => return format!("{} {vp}", Self::np("no", word, &gd)),
          Qf::Gen => {
            if let Guard { noun: Some(n), vp: None } = &gd {
              return format!("for every {n} {x}, {}", self.sent(q).s);
            }
          },
        }
      }
      let gs = self.sent(g).s;
      return format!("for every {x} such that {gs}, {}", self.sent(q).s);
    }
    match self.qform(body, x) {
      Qf::Pos(vp) => format!("{every} {vp}"),
      Qf::Neg(vp, _) => format!("{no} {vp}"),
      Qf::Gen => format!("for every {x}, {}", self.sent(body).s),
    }
  }

  /// The verb phrase a restriction stands for when it is the right side of a
  /// biconditional (`N` alone is `is a N`).
  fn guard_vp(&self, gd: &Guard) -> Option<String> {
    match gd {
      Guard { noun: Some(n), vp: None } => Some(format!("is {} {n}", article(n))),
      Guard { noun: None, vp: Some(vp) } => Some(vp.clone()),
      _ => None,
    }
  }

  /// `count x. (…) <= 2`: "at most 2 teachers vote".
  fn count(&mut self, op: &str, k: u128, p: &Term) -> Frag {
    let Some((x, v, body)) = self.open(p) else {
      return self.fallback(p);
    };
    let one = k == 1;
    let word = type_word(v.ty());
    let (det, one) = match op {
      "eq" | "le" if k == 0 => ("no".to_string(), true),
      "eq" => (format!("exactly {k}"), one),
      "le" => (format!("at most {k}"), one),
      "lt" => (format!("fewer than {k}"), one),
      "ge" => (format!("at least {k}"), one),
      _ => (format!("more than {k}"), one),
    };
    let be = if one { "is" } else { "are" };
    let num = |n: &str| if one { n.to_string() } else { plural(n) };
    // "teachers", "people that vote" and what the rest says of them.
    let split = match self.kind(&body) {
      K::And(g, q) => self
        .unary_vp(g, &x)
        .as_deref()
        .and_then(noun_of)
        .map(|n| (n.to_string(), q)),
      _ => None,
    };
    let (noun, rest) = match &split {
      Some((n, q)) => (n.clone(), *q),
      None => (word, &body),
    };
    let s = match self.qform(rest, &x) {
      Qf::Pos(vp) if split.is_none() && noun_of(&vp).is_some() => {
        format!("there {be} {det} {}", num(noun_of(&vp).expect("a noun")))
      },
      Qf::Pos(_) if self.unary_vp(rest, &x).is_some() => {
        let vp = self.unary_vp(rest, &x).expect("a verb phrase");
        format!("{det} {} {}", num(&noun), if one { vp } else { plural_vp(&vp) })
      },
      Qf::Neg(_, neg) => format!("there {be} {det} {} that {}", num(&noun), if one { neg } else { plural_vp(&neg) }),
      _ => match self.vp_items(rest, &x) {
        Some((vps, word)) => {
          let vps: Vec<String> = vps
            .into_iter()
            .map(|v| if one { v } else { plural_vp(&v) })
            .collect();
          format!("there {be} {det} {} that {}", num(&noun), join_vps(vps, word))
        },
        None => {
          let all = self.sent(&body).s;
          format!("there {be} {det} {} {x} such that {all}", num(&type_word(v.ty())))
        },
      },
    };
    self.scope.pop();
    Frag { s, lv: 2, open: true }
  }

  fn exists_text(&mut self, x: &str, word: &str, body: &Term) -> String {
    let (_, _, some) = dets(word);
    let thing = if word == "thing" {
      "something".to_string()
    } else {
      format!("{} {word}", article(word))
    };
    if let K::And(g, q) = self.kind(body)
      && let Some(gd) = self.guard(g, x)
    {
      match self.qform(q, x) {
        Qf::Pos(vp) => return format!("{} {vp}", Self::np("some", word, &gd)),
        Qf::Neg(_, neg) => {
          return match &gd {
            Guard { noun: Some(n), vp: None } => {
              format!("there is {} {n} that {neg}", article(n))
            },
            Guard { noun: Some(n), vp: Some(g) } => {
              format!("there is {} {n} that {g} and {neg}", article(n))
            },
            Guard { noun: None, vp: Some(g) } => {
              format!("there is {thing} that {g} and {neg}")
            },
            Guard { noun: None, vp: None } => unreachable!("a guard says something"),
          };
        },
        Qf::Gen => {
          if let Guard { noun: Some(n), vp: None } = &gd {
            return format!("there is some {n} {x} such that {}", self.sent(q).s);
          }
        },
      }
    } else {
      match self.qform(body, x) {
        Qf::Pos(vp) => return format!("{some} {vp}"),
        Qf::Neg(_, neg) => return format!("there is {thing} that {neg}"),
        Qf::Gen => {},
      }
    }
    format!("there is some {x} such that {}", self.sent(body).s)
  }

  /// A comparison of numbers. When one side is a number or percentage and
  /// the other is not, the other is the subject (`Dana's age is at least
  /// 18`).
  fn compare(&mut self, rel: &str, a: &Term, b: &Term) -> Atom {
    let literal = |t: &Term| canon_syntax::numeral_value_big(t).is_some() || canon_syntax::percent_value(t).is_some();
    let swap = literal(a) && !literal(b);
    let (yes, no) = match (rel, swap) {
      ("num_lt", false) => ("is less than", "is not less than"),
      ("num_lt", true) => ("is more than", "is at most"),
      ("num_le", false) => ("is at most", "is more than"),
      ("num_le", true) => ("is at least", "is less than"),
      _ => ("is", "is not"),
    };
    let (subj, obj) = if swap { (b, a) } else { (a, b) };
    let (s, o) = (self.text(subj), self.text(obj));
    let (yes, no) = (self.g.agree(&s, yes), self.g.agree(&s, no));
    Atom {
      f: atomf(format!("{s} {yes} {o}")),
      neg: Some(format!("{s} {no} {o}")),
    }
  }

  fn atom(&mut self, t: &Term) -> Atom {
    let plain = |s: String| Atom { f: atomf(s), neg: None };
    if let Some((l, r)) = t.dest_eq()
      && self.l.nums().is_some_and(|n| *l.ty() == n.ty)
    {
      return self.compare("=", l, r);
    }
    if let Some((l, r)) = t.dest_eq() {
      let (a, b) = (self.text(l), self.text(r));
      return Atom {
        f: atomf(format!("{a} {} {b}", self.g.agree(&a, "is"))),
        neg: Some(format!("{a} {} {b}", self.g.agree(&a, "is not"))),
      };
    }
    let (h, args) = spine(t);
    if let (View::Const(c, _), [a, b]) = (h.view(), args.as_slice())
      && matches!(&**c, "num_lt" | "num_le")
    {
      let c = c.to_string();
      return self.compare(&c, a, b);
    }
    let (View::Free(n, _) | View::Const(n, _)) = h.view() else {
      if let (1, true) = (args.len(), matches!(h.view(), View::Abs(..))) {
        let (a, set) = (self.text(args[0]), self.text(h));
        return Atom {
          f: atomf(format!("{a} is in {set}")),
          neg: Some(format!("{a} is not in {set}")),
        };
      }
      return plain(self.l.print(t));
    };
    let n: &str = n;
    let gloss = self.gloss(n);
    match (args.as_slice(), gloss) {
      ([], _) => {
        let s = gloss.map_or_else(|| format!("{} holds", n.replace('_', " ")), str::to_string);
        let neg = self.g.negate_sentence(&s);
        Atom { f: atomf(s), neg }
      },
      // "Smith believes that" with a statement, "Ann believes that" with a
      // person and a statement: the statement comes last.
      ([first @ .., p], Some(g)) if first.len() < 2 && p.ty().is_bool() && (takes_clause(g) || !first.is_empty()) => {
        let inner = if matches!(p.view(), View::Free(n, _) if self.scope.iter().any(|v| **v == **n)) {
          atomf(self.text(p))
        } else {
          self.sent(p)
        };
        let that = if takes_clause(g) { "" } else { " that" };
        let body = if inner.lv == 2 && !inner.open { paren(&inner.s) } else { inner.s };
        let (yes, no) = match first {
          [a] => {
            let a = self.text(a);
            (
              format!("{a} {}", self.g.agree(&a, g)),
              self
                .g
                .negate_vp(g)
                .map(|n| format!("{a} {}", self.g.agree(&a, &n))),
            )
          },
          _ => (g.to_string(), None),
        };
        let sentence = |s: String| format!("{s}{that} {body}");
        Atom {
          f: Frag {
            s: sentence(yes),
            lv: 2,
            open: true,
          },
          neg: no.map(sentence),
        }
      },
      // `gives _ to _`: the first argument is the subject, the others fill
      // the blanks in order.
      ([a, rest @ ..], Some(g)) if blanks(g) > 0 && blanks(g) == rest.len() => {
        let a = self.text(a);
        let rest: Vec<String> = rest.iter().map(|x| self.text(x)).collect();
        Atom {
          f: atomf(format!("{a} {}", self.g.agree(&a, &fill(g, &rest)))),
          neg: self
            .g
            .negate_vp(g)
            .map(|n| format!("{a} {}", self.g.agree(&a, &fill(&n, &rest)))),
        }
      },
      ([a], Some(g)) => {
        let a = self.text(a);
        Atom {
          f: atomf(format!("{a} {}", self.g.agree(&a, g))),
          neg: self
            .g
            .negate_vp(g)
            .map(|n| format!("{a} {}", self.g.agree(&a, &n))),
        }
      },
      ([a, b], Some(g)) => {
        let (a, b) = (self.text(a), self.text(b));
        Atom {
          f: atomf(format!("{a} {} {b}", self.g.agree(&a, g))),
          neg: self
            .g
            .negate_vp(g)
            .map(|n| format!("{a} {} {b}", self.g.agree(&a, &n))),
        }
      },
      ([_, p, w], Some(g)) if p.ty().dest_fun().is_some() => {
        let inner = self.apply(p, w);
        let body = if inner.lv == 2 && !inner.open { paren(&inner.s) } else { inner.s };
        Atom {
          f: Frag {
            s: format!("it {g} be that {body}"),
            lv: 2,
            open: true,
          },
          neg: (g == "must").then(|| format!("it need not be that {body}")),
        }
      },
      _ => {
        let name = gloss.unwrap_or(n);
        let args: Vec<String> = args.iter().map(|a| self.text(a)).collect();
        let gap = if name.contains(' ') { " " } else { "" };
        plain(format!("{name}{gap}({})", args.join(", ")))
      },
    }
  }

  /// The sentence `p w`, opening a lambda `p` over `w` itself when `w` is a variable.
  fn apply(&mut self, p: &Term, w: &Term) -> Frag {
    if let (View::Abs(..), View::Free(wn, _)) = (p.view(), w.view())
      && let Some(Ok((_, body))) = p.dest_abs(wn)
    {
      return self.sent(&body);
    }
    match Term::comb(p, w) {
      Ok(t) => self.sent(&t),
      Err(_) => self.fallback(p),
    }
  }

  /// A term as a noun phrase.
  fn text(&mut self, t: &Term) -> String {
    if let Some(v) = self.l.numeral_value_big(t) {
      return v.to_string();
    }
    if let Some(v) = canon_syntax::percent_value(t) {
      return v.text();
    }
    // `chance x. (B x given A x)`: "the chance that a person who A B".
    if let Some((f, lam)) = t.dest_comb()
      && matches!(f.view(), View::Const(c, _) if &**c == "chance_of")
      && let View::Abs(_, ty) = lam.view()
    {
      let word = type_word(ty);
      let a = article(&word);
      if let Some((x, _, body)) = self.open(lam) {
        let (h, args) = spine(&body);
        let said = match (h.view(), args.as_slice()) {
          (View::Const(g, _), [b, c]) if &**g == "given" => match (self.vp_list(c, &x), self.vp_list(b, &x)) {
            (Some(vc), Some(vb)) => format!("the chance that {a} {word} {} {vc} {vb}", relative(&word)),
            _ => format!("the chance that {}, for a random {x}", self.sent(&body).s),
          },
          _ => match self.vp_list(&body, &x) {
            Some(vb) => format!("the chance that {a} {word} {vb}"),
            None => format!("the chance that {}, for a random {x}", self.sent(&body).s),
          },
        };
        self.scope.pop();
        return said;
      }
    }
    if let Some((f, e)) = t.dest_comb()
      && matches!(f.view(), View::Const(c, _) if &**c == "chance")
    {
      let (h, args) = spine(e);
      if let (View::Const(g, _), [a, b]) = (h.view(), args.as_slice())
        && &**g == "given"
      {
        let (a, b) = (self.sent(a), self.sent(b));
        return format!("the chance that {} given that {}", wrap(&a), wrap(&b));
      }
      return format!("the chance that {}", wrap(&self.sent(e)));
    }
    if let Some((op, a, b)) = arith(t) {
      // `(a plus b) times c`; a right operand of the same kind is grouped too.
      let side = |cx: &mut Self, x: &Term, right: bool| {
        let s = cx.text(x);
        match arith(x) {
          Some((inner, ..)) if (inner == "plus" && op == "times") || right => paren(&s),
          _ => s,
        }
      };
      let (l, r) = (side(self, a, false), side(self, b, true));
      return format!("{l} {op} {r}");
    }
    match t.view() {
      View::Free(n, ty) | View::Const(n, ty) => {
        if ty.dest_fun().is_some() {
          n.to_string()
        } else {
          self.gloss(n).map_or_else(|| n.to_string(), str::to_string)
        }
      },
      View::Abs(..) => self.lambda(t),
      View::Comb(..) if t.ty().is_bool() => paren(&self.sent(t).s),
      View::Comb(..) => {
        let (h, args) = spine(t);
        match h.view() {
          View::Free(n, _) | View::Const(n, _) => {
            let name = self.gloss(n).unwrap_or(n);
            let one = args.len() == 1 && arith(args[0]).is_none();
            let args: Vec<String> = args.iter().map(|a| self.text(a)).collect();
            // "the father of Ann", "the father of the father of Ann".
            let leads = [
              " of", " to", " from", " for", " in", " at", " on", " by", " with", " against", " about", " over", " under", " between",
              " toward", " before", " after", " behind", " near", " than",
            ]
            .iter()
            .any(|p| name.ends_with(p));
            match (name.contains(' '), one && leads) {
              (true, true) => format!("{name} {}", args[0]),
              (true, false) => format!("{name} ({})", args.join(", ")),
              (false, _) => format!("{name}({})", args.join(", ")),
            }
          },
          _ => self.l.print(t),
        }
      },
    }
  }

  /// A lambda as a set (bool body) or a described function.
  fn lambda(&mut self, t: &Term) -> String {
    let mut vars: Vec<(String, Term)> = Vec::new();
    let mut body = t.clone();
    while matches!(body.view(), View::Abs(..)) {
      let Some((name, v, b)) = self.open(&body) else {
        break;
      };
      vars.push((name, v));
      body = b;
    }
    let out = self.lambda_body(&vars, &body);
    self.scope.truncate(self.scope.len() - vars.len());
    out
  }

  fn lambda_body(&mut self, vars: &[(String, Term)], body: &Term) -> String {
    let names: Vec<&str> = vars.iter().map(|(n, _)| n.as_str()).collect();
    if !body.ty().is_bool() {
      return format!("the function taking {} to {}", names.join(", "), self.text(body));
    }
    match self.kind(body) {
      K::False => {
        return if names.len() == 1 { "nobody".into() } else { "{}".into() };
      },
      K::True if names.len() == 1 => return "everybody".into(),
      _ => {},
    }
    if let [(x, v)] = vars {
      let mut items = Vec::new();
      self.flatten(body, false, &mut items);
      let elems: Option<Vec<&Term>> = items
        .iter()
        .map(|i| {
          let (l, r) = i.dest_eq()?;
          if !matches!(self.kind(i), K::Other) {
            return None;
          }
          if is_var(l, x) && !mentions(r, v) {
            Some(r)
          } else if is_var(r, x) && !mentions(l, v) {
            Some(l)
          } else {
            None
          }
        })
        .collect();
      if let Some(es) = elems {
        let es: Vec<String> = es.into_iter().map(|e| self.text(e)).collect();
        return format!("{{{}}}", es.join(", "));
      }
    }
    let binder = if let [n] = names.as_slice() {
      n.to_string()
    } else {
      format!("({})", names.join(", "))
    };
    format!("{{{binder} | {}}}", self.sent(body).s)
  }
}
