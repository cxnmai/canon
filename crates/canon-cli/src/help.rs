//! The command-line docs: `canon --help`, `canon help COMMAND`,
//! `canon COMMAND --help`. The language itself is documented by `canon docs`.

use crate::style::{Paint, Style};
use std::process::ExitCode;

/// Printed on misuse, to standard error.
pub const USAGE: &str = "usage: canon read FILE
       canon lint FILE
       canon check [--why] [--fix] [--questions] [--proof] [--all] [--json] FILE
       canon model [--from A,B] [--json] FILE
       canon diff OLD NEW
       canon docs [TOPIC]
       canon help [COMMAND]
";

const OVERVIEW: &str = "canon: write arguments down and check them

Usage: canon COMMAND [OPTIONS] [FILE]

Commands:
  read FILE      what Canon understood: every statement in English
  lint FILE      problems visible without checking any goal
  check FILE     one line per goal with its verdict
  model FILE     check whether the premises can all be true
  diff OLD NEW   what changed between two versions of an argument
  docs [TOPIC]   the Canon language: a guide and reference
  help [COMMAND] this text, or a command's options

`canon COMMAND --help` describes a command. To learn the language, start
with `canon docs start`.
";

const READ: &str = "canon read: what Canon understood

Usage: canon read FILE

Prints every statement of FILE in plain English, one per line with its line
number and label, beside the source's own words when the file quotes them.
Premises Canon adds itself (for duties and chances) are listed last. Read
this first: if a line does not say what you meant, the formula is wrong,
whatever `check` says about it.

Exit status: 0 when the file loads, 2 when it cannot be read or has an error.
";

const LINT: &str = "canon lint: problems visible without checking

Usage: canon lint FILE

Reports problems in FILE that need no goal to be checked, among them:
  - premises that contradict each other (anything would follow from them)
  - duties that cannot all be met together
  - rules that can never apply, and exceptions that can never hold
  - source quotes the formula does not match (a `not` or an `if` missing)
  - claims hedged in the source but stated as plain premises
  - words a goal mentions that nothing before it does
  - group rates applied on uncertain membership, or pointing different ways

Exit status: 0 with no warnings, 1 with warnings, 2 when the file cannot be
read or has an error. `canon check` also says how many warnings there are.
";

const CHECK: &str = "canon check: one line per goal with its verdict

Usage: canon check [--why] [--fix] [--questions] [--proof] [--all] [--json] FILE

Every goal in FILE (`clm`, `rfte`, `qstn`) gets one row: its label, its
verdict, and the goal in English. A goal with no `rule` or `obj` above it is
a deduction: proved, refuted, does not follow, or unknown. Otherwise it is
weighed: accepted, rejected, unsupported, or undecided. `canon docs verdicts`
says what each verdict guarantees.

Options:
  --why        why each verdict: what a proof rests on, the counterexample,
               which objections decide
  --fix        what would change it: missing premises, other readings,
               preferences
  --questions  what you still have to decide: open critical questions,
               words that may mean the same
  --proof      the certificates: proof audit, raw models, argument tree
  --all        all four
  --json       for programs: the verdicts, what they rest on and the
               counterexamples as JSON (the format may still change)
               With --all, includes the plain text report in `report`.

Exit status: 0 when every goal meets its expectation (a `clm` holds, an
`rfte` does not, a `qstn` always does), 1 when some goal does not, 2 when the
file cannot be read or has an error.
";

const MODEL: &str = "canon model: look for a model of the premises

Usage: canon model [--from A,B] [--json] FILE

Check each reading of the selected premises, including built-in assumptions.
Ignore goals, rules and objections. Confidence does not weaken a premise.
A certified model establishes consistency and a proof of falsehood establishes
inconsistency. Otherwise the result is unknown. Use --json for programs.

Exit status: 0 if all readings have models, 1 for inconsistency or unknown,
2 for input errors.
";

const DIFF: &str = "canon diff: what changed between two versions of an argument

Usage: canon diff OLD NEW

Prints the lines that say something else in NEW than in OLD (`+` added, `-`
removed, `~` changed), matched by label, whatever their order, layout and
comments. Then the goals whose verdict moved, each with the changed line
behind it: the one that, put back as it was, brings the old verdict back.

Exit status: 0 when no verdict moved, 1 when one did, 2 when a file cannot
be read or has an error.
";

const DOCS: &str = "canon docs: the Canon language

Usage: canon docs [TOPIC] [--md]
       canon docs TOPIC --example [NAME]
       canon docs TOPIC --run [NAME]
       canon docs --all [--md]
       canon docs --search WORD [--md]

With no topic, lists the topics. With one, prints its page.

Options:
  --md             print markdown instead of formatted text, for agents
                   and files
  --example [NAME] print the topic's example file, ready to save:
                   canon docs chances --example > chances.cn
  --run [NAME]     print the example and what `canon check --why` says
                   about it
  --all            every topic, in order
  --search WORD    the lines of every topic that mention WORD

NAME picks one example when a topic has several.
";

/// The help for `command`, or the overview.
pub fn text(command: Option<&str>) -> Option<&'static str> {
  match command {
    None => Some(OVERVIEW),
    Some("read") => Some(READ),
    Some("lint") => Some(LINT),
    Some("check") => Some(CHECK),
    Some("model") => Some(MODEL),
    Some("diff") => Some(DIFF),
    Some("docs") => Some(DOCS),
    Some("help") => Some(OVERVIEW),
    Some(_) => None,
  }
}

/// Print the help for `command` (or the overview) to standard output.
pub fn show(command: Option<&str>) -> ExitCode {
  match text(command) {
    Some(t) => {
      print!("{}", colored(t, Style::detect()));
      ExitCode::SUCCESS
    },
    None => {
      eprint!("canon: there is no command `{}`.\n\n{USAGE}", command.unwrap_or_default());
      ExitCode::from(2)
    },
  }
}

/// A command used wrongly: what was wrong, then its usage line.
pub fn misuse(command: &str, what: &str) -> ExitCode {
  let usage = text(Some(command))
    .and_then(|t| t.lines().find(|l| l.starts_with("Usage:")))
    .unwrap_or_default();
  let style = Style::detect();
  let usage = match usage.strip_prefix("Usage:") {
    Some(rest) => format!("{}{rest}", style.paint("Usage:", Paint::Heading)),
    None => usage.to_string(),
  };
  let more = style.paint(&format!("canon {command} --help"), Paint::Code);
  eprintln!("canon {command}: {what}.\n{usage}\nRun `{more}` for more.");
  ExitCode::from(2)
}

/// `t` with its titles, list items and `canon …` commands painted; `t` itself
/// when there is no colour.
fn colored(t: &str, style: Style) -> String {
  if !style.color {
    return t.to_string();
  }
  let mut out = String::with_capacity(t.len() * 2);
  let mut list = false;
  for (n, line) in t.split_inclusive('\n').enumerate() {
    let (body, nl) = match line.strip_suffix('\n') {
      Some(b) => (b, "\n"),
      None => (line, ""),
    };
    if body.is_empty() {
      list = false;
    }
    if n == 0 {
      // `canon NAME: what it does`
      let name_end = body.find(':').unwrap_or(0);
      out.push_str(&style.paint(&body[..name_end], Paint::Label));
      out.push_str(&prose(&body[name_end..], style));
    } else if let Some((title, rest)) = ["Usage:", "Commands:", "Options:", "Exit status:"]
      .iter()
      .find_map(|h| body.strip_prefix(h).map(|r| (*h, r)))
    {
      list = title == "Commands:" || title == "Options:";
      out.push_str(&style.paint(title, Paint::Heading));
      out.push_str(&prose(rest, style));
    } else if list && body.starts_with("  ") && !body[2..].starts_with(' ') {
      let (item, desc) = list_item(&body[2..]);
      out.push_str("  ");
      out.push_str(&style.paint(item, Paint::Code));
      out.push_str(&prose(desc, style));
    } else {
      out.push_str(&prose(body, style));
    }
    out.push_str(nl);
  }
  out
}

/// The name of a list item (`read`, `--example [NAME]`) and the rest of its line.
fn list_item(s: &str) -> (&str, &str) {
  let mut end = s.find(' ').unwrap_or(s.len());
  // A flag's argument belongs to it: `--example [NAME]`.
  if s.starts_with('-') && s[end..].starts_with(" [") {
    end += 1 + s[end + 1..].find(' ').unwrap_or(s.len() - end - 1);
  }
  s.split_at(end)
}

/// `line` with each `` `code` `` span painted as code (the backticks stay).
fn prose(line: &str, style: Style) -> String {
  let mut out = String::new();
  let mut rest = line;
  while let Some(i) = rest.find('`') {
    let body = &rest[i + 1..];
    let Some(end) = body.find('`') else { break };
    out.push_str(&rest[..=i]);
    out.push_str(&style.paint(&body[..end], Paint::Code));
    out.push('`');
    rest = &body[end + 1..];
  }
  out.push_str(rest);
  out
}
