//! Regressions: how statements are split, what error messages say, what
//! `lint` flags in quotes, and how situations are shown.

use crate::style::Style;
use crate::{Command, Flags, run};

fn go(cmd: Command, src: &str) -> String {
  let r = run(cmd, "t.cn", src, Style::PLAIN);
  format!("{}{}", r.stdout, r.stderr)
}

fn why() -> Command {
  Command::Check(Flags {
    why: true,
    ..Flags::default()
  })
}

const WORDS: &str = "'person ann: Ann\n'person -> bool tall: is tall.\n'person -> 'person -> bool likes: likes\n\
  'person -> num age: the age of\nrain: it rains.\n";

/// The error for `prem P: <formula>` after `WORDS`.
fn error(formula: &str) -> String {
  go(Command::Read, &format!("{WORDS}prem P: {formula}\n"))
}

#[test]
fn a_mistyped_formula_gets_a_plain_explanation() {
  for (formula, want) in [
    ("tall rain", "`tall` takes a 'person, but `rain` is a statement"),
    ("likes ann rain", "`likes` takes a 'person as argument 2, but `rain` is a statement"),
    ("tall ann ann", "`tall` takes 1 argument, and here has more"),
    ("ann rain", "`ann` is a 'person, so it takes no argument"),
    ("ann and rain", "`and` is for statements, but `ann` is a 'person"),
    ("ann = rain", "`=` joins two of the same kind"),
    ("rain < 3", "`<` is for two numbers or two times, but `rain` is a statement"),
    ("tall", "it still needs an argument"),
    ("tal ann", "did you mean tall?"),
    ("rain iff rain", "write `a = b`"),
    ("rain -> rain", "write `=>`"),
    ("forall x. tall x", "write `every x. …`"),
    ("age ann - 3 < 4", "takes away more than there may be"),
  ] {
    let out = error(formula);
    assert!(out.contains("line 6: ") && out.contains(want), "{formula}: {out}");
    assert!(!out.contains("ill-formed") && !out.contains("(b : ty)"), "{out}");
  }
}

#[test]
fn a_word_may_have_the_name_of_a_hint() {
  let out = go(Command::Read, "'p -> bool all: is everything\n'p a: A\nprem P: all a\n");
  assert!(out.contains("A is everything."), "{out}");
}

#[test]
fn an_indented_statement_is_not_swallowed() {
  let out = go(Command::Read, "rain: it rains\n  prem P: rain\n");
  assert!(out.contains("line 2: this `prem` line is indented"), "{out}");
  // A meaning may go on with a word that is also a keyword.
  let out = go(Command::Read, "rain: it rains under the\n  rule of the king\nprem P: rain\n");
  assert!(out.contains("It rains under the rule of the king."), "{out}");
}

#[test]
fn a_quote_over_several_lines_may_contain_dashes() {
  let out = go(
    Command::Read,
    "rain: it rains\nprem P: rain\n  \"It rains --\n  and prem Q: pours -- today.\" -- a comment\n",
  );
  assert!(out.contains("It rains -- and prem Q: pours -- today.\""), "{out}");
  assert!(!out.contains("a comment"), "{out}");
}

#[test]
fn a_meaning_loses_its_final_period_but_not_an_abbreviation() {
  let out = go(Command::Read, "a: it rains.\nb: the seller is Acme Inc.\nprem P: a and b\n");
  assert!(
    out.contains("Both it rains and the seller is Acme Inc.") && !out.contains("Inc.."),
    "{out}"
  );
}

#[test]
fn nothing_is_preferred_to_itself() {
  let out = go(why(), "a: it rains\nrule R: a\npref R over R\nqstn Q: a\n");
  assert!(out.contains("line 3: `pref`: `R` cannot be stronger than itself"), "{out}");
}

#[test]
fn lint_does_not_ask_for_what_the_words_say() {
  // "exist" is in the meaning of the word.
  let src = "'t -> bool begins: begins to exist\n't -> bool caused: has a cause\n\
    prem P: every x. begins x => caused x \"Whatever begins to exist has a cause.\"\n't u: the universe\nprem B: begins u\nclm C: caused u\n";
  let out = go(Command::Lint, src);
  assert!(!out.contains("`some`"), "{out}");
  // A missing `not` is still found.
  let src = "'t -> bool tall: is tall\n't a: Ann\nprem P: tall a \"Ann is not tall.\"\nclm C: tall a\n";
  assert!(go(Command::Lint, src).contains("no `not`"));
}

#[test]
fn lint_accepts_a_hedge_with_a_confidence() {
  let src = |head: &str| format!("rain: it rains\nprem P{head}: rain \"It probably rains.\"\nclm C: rain\n");
  assert!(go(Command::Lint, &src("")).contains("hedges"));
  assert!(!go(Command::Lint, &src(" (80%)")).contains("hedges"));
}

#[test]
fn a_situation_shows_relations_and_functions() {
  let src = "'person ann: Ann\n'person bo: Bo\n'person -> 'person -> bool likes: likes\n'person -> 'person boss: the boss of\n\
    prem P: likes ann bo\nqstn C: likes bo ann\nqstn D: boss ann = bo\n";
  let out = go(why(), src);
  assert!(out.contains("C  does not follow") && out.contains("D  does not follow"), "{out}");
  assert!(out.contains("Ann likes Bo.") && out.contains("The boss of Ann is"), "{out}");
}

#[test]
fn a_binder_over_nothing_does_not_crash() {
  let src = "'t -> bool f: is odd\nrain: it rains\nprem P: every x : 't. rain\nprem Q: some x. f x\nqstn C: rain\nqstn D: every x. f x\n";
  let out = go(why(), src);
  assert!(out.contains("C  proved") && out.contains("D  does not follow"), "{out}");
}

#[test]
fn different_values_make_different_things() {
  let src = format!(
    "{WORDS}'person bo: Bo\nprem P: age bo < age ann\nprem Q: age bo <= age ann\nclm C: not (ann = bo)\nrfte D from Q: not (ann = bo)\n"
  );
  let out = go(why(), &src);
  assert!(out.contains("all expectations met"), "{out}");
}

#[test]
fn chances_that_come_to_the_same_are_read_as_written() {
  let src = "a: the first coin lands heads\nb: the second coin lands heads\nprem A: chance (a) = 50%\nprem B: chance (b) = 50%\n\
    prem I: chance (a and b) = chance (a) * chance (b)\nclm Q: chance (a and b) = 25%\nclm H: chance (a) * 2 = 1\nrfte N: chance (a and b) * 4 = 2\n";
  let out = go(Command::Read, src);
  let line = |label: &str| {
    out
      .lines()
      .find(|l| l.contains(label))
      .unwrap_or_default()
      .to_string()
  };
  assert!(line("clm Q").ends_with("the second coin lands heads is 25%."), "{out}");
  assert!(line("clm H").ends_with("times 2 is 1."), "{out}");
  assert!(line("prem A").ends_with("is 50%."), "{out}");
  let out = go(why(), src);
  assert!(out.contains("all expectations met"), "{out}");
}

#[test]
fn only_needed_premises_are_listed() {
  let src = "a: it rains\nb: the ground is wet\nc: the sprinkler is on\nprem A: chance (a) = 30%\nprem B: chance (b given a) = 90%\n\
    clm W: chance (a and c) <= 30%\n";
  let out = go(why(), src);
  assert!(out.contains("Follows from A.\n") && out.contains("Not used: B."), "{out}");
}

#[test]
fn sentences_about_it_are_denied_in_english() {
  let out = go(Command::Read, "rain: it rains\nprem P: not rain\n");
  assert!(out.contains("It does not rain."), "{out}");
}

const BIRDS: &str = "'a tweety: Tweety\n'a opus: Opus\n'a -> bool bird: is a bird\n'a -> bool flies: can fly\n\
  rule Birds: every x. bird x => flies x\nprem A: bird tweety and bird opus\n";

#[test]
fn a_counterexample_defeats_a_rule_only_for_that_thing() {
  let src = format!("{BIRDS}prem B: not flies opus\nclm T: flies tweety\nrfte O: flies opus\n");
  let out = go(why(), &src);
  assert!(out.contains("T  accepted") && out.contains("O  rejected"), "{out}");
}

#[test]
fn a_stronger_rule_defeats_a_weaker_one_only_where_it_applies() {
  let src = format!(
    "'a -> bool penguin: is a penguin\n{BIRDS}rule Pen: every x. penguin x => not flies x\npref Pen over Birds\nprem P: penguin opus\n\
      clm T: flies tweety\nclm O: not flies opus\nclm All: every x. penguin x => not flies x\n"
  );
  let out = go(Command::Check(Flags::all()), &src);
  assert!(out.contains("all expectations met"), "{out}");
}

#[test]
fn a_suggested_preference_names_rules_as_the_file_does() {
  let src =
    format!("'a -> bool penguin: is a penguin\n{BIRDS}rule Pen: every x. penguin x => not flies x\nprem P: penguin opus\nqstn O: flies opus\n");
  let out = go(Command::Check(Flags::all()), &src);
  assert!(out.contains("O  undecided") && out.contains("pref Pen over Birds"), "{out}");
  assert!(
    !out
      .lines()
      .any(|l| l.trim().starts_with("pref ") && l.contains(", for ")),
    "{out}"
  );
}

#[test]
fn words_about_statements() {
  let src = "'p smith: Smith\n'p -> bool job: will get the job\n'p -> bool -> bool believes: believes that\nbool -> bool knows: Smith knows that\n\
    prem K: every q. knows q = (q and believes smith q)\nprem B: believes smith (some x. job x)\nprem J: job smith\nclm C: knows (some x. job x)\n";
  let out = go(why(), src);
  assert!(out.contains("C  proved  Smith knows that something will get the job."), "{out}");
  assert!(
    go(Command::Read, src).contains("Smith believes that something will get the job."),
    "{out}"
  );
}

#[test]
fn a_meaning_marks_where_its_arguments_go() {
  let src = "'p ann: Ann\n'p bo: Bo\n'o book: the book\n'p -> 'o -> 'p -> bool gives: gives _ to _\n'p -> 'p -> bool calls: calls _ back\n\
    prem A: gives ann book bo\nprem B: not gives bo book ann\nprem C: not calls bo ann\nprem D: ought (gives ann book bo)\n";
  let out = go(Command::Read, src);
  for said in [
    "Ann gives the book to Bo.",
    "Bo does not give the book to Ann.",
    "Bo does not call Ann back.",
    "Ann ought to give the book to Bo.",
  ] {
    assert!(out.contains(said), "{said}: {out}");
  }
}
