//! `canon docs`: the language guide and reference, compiled into the binary.
//!
//! Each topic is a markdown page under `docs/`. `--md` prints it as written;
//! otherwise it is drawn for the terminal: wrapped to the window, headings in
//! bold, `.cn` code coloured (by the shared scheme of `style`). Examples are
//! the files in `examples/`, each owned by one topic.
//!
//! Page conventions, checked by `tests_docs`:
//! - the first line is `# Title`;
//! - a fence ```` ```cn ```` holds a whole file that loads and meets every
//!   expectation; ```` ```cn fragment ```` is syntax shown only, never run;
//!   ```` ```cn inconsistent ```` must fail the consistency check;
//!   ```` ```cn error ```` must fail to load;
//! - a fence ```` ```output ARGS ```` is exactly what `canon ARGS example.cn`
//!   prints for the last `cn` fence above it (ARGS defaults to `check`; a
//!   last argument ending in `.cn` names the file instead).

use crate::help;
use crate::style::{Paint, Style as Color};
use crate::{Command, Flags, run};
use std::process::ExitCode;

/// One page of the language docs.
pub struct Topic {
  pub slug: &'static str,
  pub group: &'static str,
  pub summary: &'static str,
  pub text: &'static str,
  /// The examples this topic owns, by file stem.
  pub examples: &'static [&'static str],
}

macro_rules! page {
  ($slug:literal) => {
    include_str!(concat!("../docs/", $slug, ".md"))
  };
}

macro_rules! example {
  ($stem:literal) => {
    ($stem, include_str!(concat!("../../../examples/", $stem, ".cn")))
  };
}

const START: &str = "Start";
const WRITING: &str = "Writing arguments";
const WORKS: &str = "How Canon works";

pub const TOPICS: &[Topic] = &[
  Topic {
    slug: "start",
    group: START,
    summary: "your first argument: write it, check it, read the verdict",
    text: page!("start"),
    examples: &["follows", "gap"],
  },
  Topic {
    slug: "verdicts",
    group: START,
    summary: "what each verdict means, and what it guarantees",
    text: page!("verdicts"),
    examples: &[],
  },
  Topic {
    slug: "words",
    group: WRITING,
    summary: "words, things and types, and their English meanings",
    text: page!("words"),
    examples: &[],
  },
  Topic {
    slug: "formulas",
    group: WRITING,
    summary: "not, and, or, =>, every, some, = and how they group",
    text: page!("formulas"),
    examples: &[],
  },
  Topic {
    slug: "goals",
    group: WRITING,
    summary: "premises and goals: prem, clm, rfte, qstn, from, source quotes",
    text: page!("goals"),
    examples: &[],
  },
  Topic {
    slug: "define",
    group: WRITING,
    summary: "a word defined from others",
    text: page!("define"),
    examples: &["define"],
  },
  Topic {
    slug: "readings",
    group: WRITING,
    summary: "a premise that can be read more than one way",
    text: page!("readings"),
    examples: &["readings"],
  },
  Topic {
    slug: "rules",
    group: WRITING,
    summary: "presumptions, exceptions, objections and preferences",
    text: page!("rules"),
    examples: &["presumably", "debate", "design", "schemes"],
  },
  Topic {
    slug: "numbers",
    group: WRITING,
    summary: "number words, arithmetic and comparisons",
    text: page!("numbers"),
    examples: &["numbers"],
  },
  Topic {
    slug: "duties",
    group: WRITING,
    summary: "ought, may and always",
    text: page!("duties"),
    examples: &["duties"],
  },
  Topic {
    slug: "confidence",
    group: WRITING,
    summary: "how sure a premise is, and how sure the conclusion can be",
    text: page!("confidence"),
    examples: &["confidence"],
  },
  Topic {
    slug: "chances",
    group: WRITING,
    summary: "how often things happen: chance and given",
    text: page!("chances"),
    examples: &["chances", "rates", "triage"],
  },
  Topic {
    slug: "groups",
    group: WRITING,
    summary: "rates in a group, applied to its members",
    text: page!("groups"),
    examples: &["groups"],
  },
  Topic {
    slug: "trust",
    group: WORKS,
    summary: "the kernel, the postulates, and what is trusted",
    text: page!("trust"),
    examples: &[],
  },
  Topic {
    slug: "mistakes",
    group: WORKS,
    summary: "the reasoning mistakes Canon names",
    text: page!("mistakes"),
    examples: &[],
  },
  Topic {
    slug: "limits",
    group: WORKS,
    summary: "what Canon cannot say or decide yet",
    text: page!("limits"),
    examples: &[],
  },
];

pub const EXAMPLES: &[(&str, &str)] = &[
  example!("chances"),
  example!("confidence"),
  example!("debate"),
  example!("define"),
  example!("design"),
  example!("duties"),
  example!("follows"),
  example!("gap"),
  example!("groups"),
  example!("numbers"),
  example!("presumably"),
  example!("rates"),
  example!("readings"),
  example!("schemes"),
  example!("triage"),
];

pub fn topic(slug: &str) -> Option<&'static Topic> {
  TOPICS.iter().find(|t| t.slug == slug)
}

pub fn example(stem: &str) -> Option<&'static str> {
  EXAMPLES
    .iter()
    .find(|(s, _)| *s == stem)
    .map(|(_, src)| *src)
}

/// What `canon docs` was asked for.
#[derive(Default)]
struct Ask<'a> {
  topic: Option<&'a str>,
  md: bool,
  all: bool,
  search: Option<&'a str>,
  /// `--example` (false) or `--run` (true), with the example's name if given.
  example: Option<(bool, Option<&'a str>)>,
}

fn parse(args: &[String]) -> Result<Ask<'_>, String> {
  let mut ask = Ask::default();
  let mut it = args.iter().map(String::as_str).peekable();
  while let Some(a) = it.next() {
    match a {
      "--md" => ask.md = true,
      "--all" => ask.all = true,
      "--search" => ask.search = Some(it.next().ok_or("`--search` needs a word")?),
      "--example" | "--run" => {
        let name = it.next_if(|n| !n.starts_with('-'));
        ask.example = Some((a == "--run", name));
      },
      s if s.starts_with('-') => return Err(format!("there is no option `{s}`")),
      s if ask.topic.is_none() => ask.topic = Some(s),
      _ => return Err("give one topic".into()),
    }
  }
  let several = [ask.all, ask.search.is_some(), ask.example.is_some()]
    .iter()
    .filter(|b| **b)
    .count();
  if several > 1 {
    return Err("use one of `--all`, `--search`, `--example`, `--run`".into());
  }
  if (ask.all || ask.search.is_some()) && ask.topic.is_some() {
    return Err("`--all` and `--search` take no topic".into());
  }
  if ask.example.is_some() && ask.topic.is_none() {
    return Err("`--example` and `--run` need a topic".into());
  }
  Ok(ask)
}

/// `canon docs …`.
pub fn main(args: &[String]) -> ExitCode {
  if args.iter().any(|a| a == "-h" || a == "--help") {
    return help::show(Some("docs"));
  }
  let ask = match parse(args) {
    Ok(a) => a,
    Err(e) => return help::misuse("docs", &e),
  };
  let style = Style::for_stdout(ask.md);
  if let Some(word) = ask.search {
    let found = search(word, &style);
    if found.is_empty() {
      eprintln!("canon docs: no topic mentions `{word}`.");
      return ExitCode::FAILURE;
    }
    print!("{found}");
    return ExitCode::SUCCESS;
  }
  if ask.all {
    let pages: Vec<String> = TOPICS.iter().map(|t| render(t.text, &style)).collect();
    print!("{}", pages.join("\n"));
    return ExitCode::SUCCESS;
  }
  let Some(slug) = ask.topic else {
    print!("{}", index(&style));
    return ExitCode::SUCCESS;
  };
  let Some(t) = topic(slug) else {
    eprintln!("canon docs: there is no topic `{slug}`. `canon docs` lists them.");
    return ExitCode::from(2);
  };
  let Some((runs, name)) = ask.example else {
    print!("{}", render(t.text, &style));
    return ExitCode::SUCCESS;
  };
  let stem = match (name, t.examples) {
    (Some(n), owned) if owned.contains(&n) => n,
    (None, [only]) => only,
    (_, []) => {
      eprintln!("canon docs: `{slug}` has no example file; its page shows small ones.");
      return ExitCode::from(2);
    },
    (_, owned) => {
      eprintln!("canon docs: `{slug}` has these examples: {}. Pick one: --example NAME.", owned.join(", "));
      return ExitCode::from(2);
    },
  };
  let src = example(stem).expect("every owned example is embedded");
  if !runs {
    print!("{src}");
    return ExitCode::SUCCESS;
  }
  let path = format!("{stem}.cn");
  let check = Command::Check(Flags {
    why: true,
    ..Flags::default()
  });
  if style.color() && !ask.md {
    // On a terminal: the example, then the real coloured output.
    let r = run(check, &path, src, style.base);
    let mut page = render(&format!("```cn\n{src}```\n"), &style);
    page.push_str(&format!("\n    {}\n", style.paint(&format!("$ canon check --why {path}"), Paint::Dim)));
    for l in r.stdout.lines().chain(r.stderr.lines()) {
      page.push_str(format!("    {l}").trim_end());
      page.push('\n');
    }
    page.push('\n');
    print!("{page}");
    return ExitCode::SUCCESS;
  }
  let r = run(check, &path, src, Color::PLAIN);
  let mut page = format!("```cn\n{src}```\n\n```output check --why {path}\n{}{}```\n", r.stdout, r.stderr);
  if !ask.md {
    page = render(&page, &style);
  }
  print!("{page}");
  ExitCode::SUCCESS
}

/// The list of topics.
fn index(style: &Style) -> String {
  let mut md = String::from(
    "# Canon language docs\n\nRead a topic with `canon docs TOPIC`. Add `--md` for markdown, `--example` for its example file, `--run` to see it checked.\n",
  );
  let mut group = "";
  for t in TOPICS {
    if t.group != group {
      group = t.group;
      md.push_str(&format!("\n## {group}\n\n"));
    }
    let ex = if t.examples.is_empty() {
      String::new()
    } else {
      format!(" (examples: {})", t.examples.join(", "))
    };
    md.push_str(&format!("- `{}`: {}{ex}\n", t.slug, t.summary));
  }
  md.push_str("\nThe commands are described by `canon --help`.\n");
  if style.md { md } else { render(&md, style) }
}

/// Every line of every topic that mentions `word`, case-insensitively.
fn search(word: &str, style: &Style) -> String {
  let needle = word.to_lowercase();
  let mut out = String::new();
  for t in TOPICS {
    let lines: Vec<&str> = t
      .text
      .lines()
      .filter(|l| l.to_lowercase().contains(&needle))
      .collect();
    if lines.is_empty() {
      continue;
    }
    out.push_str(&format!("{}\n", style.paint(t.slug, Paint::Heading)));
    for l in lines {
      out.push_str(&format!("  {}\n", l.trim()));
    }
  }
  out
}

/// How output is drawn: the page settings, and the shared colour scheme.
pub struct Style {
  /// Print markdown as written.
  pub md: bool,
  pub width: usize,
  pub base: Color,
}

impl Style {
  fn for_stdout(md: bool) -> Style {
    let width = std::env::var("COLUMNS")
      .ok()
      .and_then(|c| c.parse().ok())
      .unwrap_or(80);
    Style {
      md,
      width: width.clamp(40, 100),
      base: Color::detect(),
    }
  }

  fn color(&self) -> bool {
    self.base.color
  }

  fn paint(&self, s: &str, p: Paint) -> String {
    self.base.paint(s, p)
  }

  /// `s` in `p`, or as it is when `p` is `None`.
  fn paint_opt(&self, s: &str, p: Option<Paint>) -> String {
    match p {
      Some(p) => self.paint(s, p),
      None => s.to_string(),
    }
  }
}

/// A markdown page drawn for the terminal (or as written, with `--md`).
pub fn render(md: &str, style: &Style) -> String {
  if style.md {
    return md.to_string();
  }
  let mut out = String::new();
  let mut lines = md.lines().peekable();
  let mut para: Vec<&str> = Vec::new();
  let flush = |para: &mut Vec<&str>, out: &mut String| {
    if !para.is_empty() {
      out.push_str(&wrap(&para.join(" "), "", "", style));
      out.push('\n');
      para.clear();
    }
  };
  while let Some(line) = lines.next() {
    let t = line.trim_end();
    if let Some(info) = t.strip_prefix("```") {
      flush(&mut para, &mut out);
      let mut code = Vec::new();
      for l in lines.by_ref() {
        if l.trim_end() == "```" {
          break;
        }
        code.push(l);
      }
      out.push_str(&code_block(info.trim(), &code, style));
      out.push('\n');
    } else if t.is_empty() {
      flush(&mut para, &mut out);
    } else if let Some((level, text)) = heading(t) {
      flush(&mut para, &mut out);
      let text = strip_inline(text);
      out.push_str(&style.paint(&text, Paint::Heading));
      out.push('\n');
      if !style.color() && level < 3 {
        out.push_str(&(if level == 1 { "=" } else { "-" }).repeat(text.chars().count()));
        out.push('\n');
      }
      out.push('\n');
    } else if t.starts_with('|') {
      flush(&mut para, &mut out);
      let mut rows = vec![t];
      while let Some(l) = lines.next_if(|l| l.trim_start().starts_with('|')) {
        rows.push(l.trim_end());
      }
      out.push_str(&table(&rows, style));
      out.push('\n');
    } else if let Some((marker, text)) = list_item(t) {
      flush(&mut para, &mut out);
      let indent = " ".repeat(t.len() - t.trim_start().len());
      let mut item = vec![text];
      while let Some(l) = lines.next_if(|l| {
        let s = l.trim();
        !s.is_empty() && l.starts_with("  ") && list_item(l.trim_end()).is_none() && !s.starts_with("```")
      }) {
        item.push(l.trim());
      }
      let first = format!("{indent}{marker} ");
      let rest = " ".repeat(first.chars().count());
      out.push_str(&wrap(&item.join(" "), &first, &rest, style));
      if lines
        .peek()
        .is_none_or(|l| list_item(l.trim_end()).is_none())
      {
        out.push('\n');
      }
    } else {
      para.push(t.trim());
    }
  }
  flush(&mut para, &mut out);
  while out.ends_with("\n\n") {
    out.pop();
  }
  out
}

fn heading(t: &str) -> Option<(usize, &str)> {
  let level = t.chars().take_while(|c| *c == '#').count();
  (1..=3)
    .contains(&level)
    .then(|| t[level..].strip_prefix(' '))
    .flatten()
    .map(|s| (level, s))
}

fn list_item(t: &str) -> Option<(String, &str)> {
  let s = t.trim_start();
  if let Some(rest) = s.strip_prefix("- ") {
    return Some(("•".into(), rest));
  }
  let digits = s.chars().take_while(char::is_ascii_digit).count();
  (digits > 0)
    .then(|| s[digits..].strip_prefix(". "))
    .flatten()
    .map(|rest| (format!("{}.", &s[..digits]), rest))
}

/// Inline markup removed: `code`, **bold**, [text](url).
fn strip_inline(s: &str) -> String {
  spans(s).into_iter().map(|(t, _)| t).collect()
}

/// A line split into styled spans: `code`, **bold**, [text](url) as text.
fn spans(s: &str) -> Vec<(String, Option<Paint>)> {
  let mut out = Vec::new();
  let mut rest = s;
  while !rest.is_empty() {
    let next = [rest.find('`'), rest.find("**"), rest.find('[')]
      .into_iter()
      .flatten()
      .min();
    let Some(i) = next else {
      out.push((rest.to_string(), None));
      break;
    };
    out.push((rest[..i].to_string(), None));
    let tail = &rest[i..];
    if let Some(body) = tail.strip_prefix('`')
      && let Some(end) = body.find('`')
    {
      out.push((body[..end].to_string(), Some(Paint::Code)));
      rest = &body[end + 1..];
    } else if let Some(body) = tail.strip_prefix("**")
      && let Some(end) = body.find("**")
    {
      out.push((body[..end].to_string(), Some(Paint::Label)));
      rest = &body[end + 2..];
    } else if let Some(body) = tail.strip_prefix('[')
      && let Some(close) = body.find("](")
      && let Some(end) = body[close..].find(')')
    {
      out.push((body[..close].to_string(), None));
      rest = &body[close + end + 1..];
    } else {
      out.push((tail[..1].to_string(), None));
      rest = &tail[1..];
    }
  }
  out
}

/// Text with inline markup, wrapped to the width: `first` starts the first
/// line, `rest` the others.
fn wrap(text: &str, first: &str, rest: &str, style: &Style) -> String {
  // Words, each a run of styled pieces.
  let mut words: Vec<Vec<(String, Option<Paint>)>> = vec![Vec::new()];
  for (s, p) in spans(text) {
    if p == Some(Paint::Code) {
      // Code never breaks across lines; without colour it keeps its backticks.
      let code = if style.color() { s } else { format!("`{s}`") };
      words.last_mut().expect("never empty").push((code, p));
      continue;
    }
    let mut pieces = s.split(' ').peekable();
    while let Some(piece) = pieces.next() {
      if !piece.is_empty() {
        words
          .last_mut()
          .expect("never empty")
          .push((piece.to_string(), p));
      }
      if pieces.peek().is_some() && !words.last().expect("never empty").is_empty() {
        words.push(Vec::new());
      }
    }
  }
  let mut out = String::new();
  let mut line = first.to_string();
  let mut len = first.chars().count();
  let start = len;
  for w in words.iter().filter(|w| !w.is_empty()) {
    let wlen: usize = w.iter().map(|(s, _)| s.chars().count()).sum();
    if len > start && len + 1 + wlen > style.width {
      out.push_str(line.trim_end());
      out.push('\n');
      line = rest.to_string();
      len = line.chars().count();
    } else if len > start {
      line.push(' ');
      len += 1;
    }
    for (s, p) in w {
      line.push_str(&style.paint_opt(s, *p));
    }
    len += wlen;
  }
  out.push_str(line.trim_end());
  out.push('\n');
  out
}

/// A table with aligned columns, or one row per line when it is too wide.
fn table(rows: &[&str], style: &Style) -> String {
  let cells: Vec<Vec<String>> = rows
    .iter()
    .filter(|r| !r.chars().all(|c| matches!(c, '|' | '-' | ':' | ' ')))
    .map(|r| {
      r.trim()
        .trim_matches('|')
        .split('|')
        .map(|c| strip_inline(c.trim()))
        .collect()
    })
    .collect();
  let cols = cells.iter().map(Vec::len).max().unwrap_or(0);
  let widths: Vec<usize> = (0..cols)
    .map(|i| {
      cells
        .iter()
        .filter_map(|r| r.get(i))
        .map(|c| c.chars().count())
        .max()
        .unwrap_or(0)
    })
    .collect();
  let total: usize = widths.iter().sum::<usize>() + 2 * cols;
  let mut out = String::new();
  for (n, row) in cells.iter().enumerate() {
    let paint = if n == 0 { Some(Paint::Heading) } else { None };
    if total <= style.width {
      let line: Vec<String> = row
        .iter()
        .enumerate()
        .map(|(i, c)| format!("{c:<w$}", w = if i + 1 == row.len() { 0 } else { widths[i] }))
        .collect();
      out.push_str(&format!("  {}\n", style.paint_opt(line.join("  ").trim_end(), paint)));
    } else if n > 0 {
      out.push_str(&wrap(&row.join(": "), "  • ", "    ", style));
    }
  }
  out
}

fn code_block(info: &str, code: &[&str], style: &Style) -> String {
  let lang = info.split_whitespace().next().unwrap_or("");
  let mut out = String::new();
  if lang == "output" {
    let (args, file) = output_args(info);
    out.push_str(&format!("    {}\n", style.paint(&format!("$ canon {args} {file}"), Paint::Dim)));
  }
  for l in code {
    let drawn = if lang == "cn" { highlight(l, style) } else { l.to_string() };
    let line = format!("    {drawn}");
    out.push_str(line.trim_end());
    out.push('\n');
  }
  out
}

/// An output fence's command and file: ```` ```output check --why ```` is
/// `("check --why", "example.cn")`.
pub fn output_args(info: &str) -> (String, String) {
  let mut words: Vec<&str> = info.split_whitespace().skip(1).collect();
  let file = match words.last() {
    Some(w) if w.ends_with(".cn") => words.pop().expect("just seen").to_string(),
    _ => "example.cn".to_string(),
  };
  let args = if words.is_empty() { "check".to_string() } else { words.join(" ") };
  (args, file)
}

const KEYWORDS: &[&str] = &["prem", "clm", "rfte", "qstn", "rule", "unl", "obj", "pref", "def"];
const OPERATORS: &[&str] = &[
  "not", "and", "or", "every", "some", "ought", "may", "always", "chance", "given", "from", "over",
];

/// One `.cn` line, coloured.
fn highlight(line: &str, style: &Style) -> String {
  if !style.color() {
    return line.to_string();
  }
  // The comment starts at `--` outside a quote.
  let mut quoted = false;
  let mut cut = line.len();
  for (i, c) in line.char_indices() {
    if c == '"' {
      quoted = !quoted;
    } else if !quoted && line[i..].starts_with("--") {
      cut = i;
      break;
    }
  }
  let (code, comment) = line.split_at(cut);
  let mut out = String::new();
  let trimmed = code.trim_start();
  let indent = &code[..code.len() - trimmed.len()];
  out.push_str(indent);
  let first = trimmed.split_whitespace().next().unwrap_or("");
  if trimmed.starts_with('"') {
    out.push_str(&style.paint(trimmed, Paint::Quote));
  } else if KEYWORDS.contains(&first) {
    out.push_str(&tokens(trimmed, style, true));
  } else if let Some((decl, meaning)) = trimmed.split_once(':')
    && !decl.contains(":=")
  {
    // A word: its type, its name, then its English meaning.
    let mut parts: Vec<&str> = decl.split_whitespace().collect();
    let name = parts.pop().unwrap_or("");
    let ty = parts.join(" ");
    if !ty.is_empty() {
      out.push_str(&style.paint(&ty, Paint::Type));
      out.push(' ');
    }
    out.push_str(&style.paint(name, Paint::Label));
    out.push(':');
    out.push_str(meaning);
  } else {
    out.push_str(trimmed);
  }
  out.push_str(&style.paint(comment, Paint::Comment));
  out
}

/// A statement line: keyword, label, then the formula.
fn tokens(s: &str, style: &Style, keyword_first: bool) -> String {
  let mut out = String::new();
  let mut chars = s.char_indices().peekable();
  let mut first = keyword_first;
  let mut after_keyword = false;
  while let Some((i, c)) = chars.next() {
    if c.is_alphanumeric() || c == '_' || c == '\'' {
      let mut end = i + c.len_utf8();
      while let Some(&(j, d)) = chars.peek() {
        if d.is_alphanumeric() || d == '_' || d == '.' && s[j + 1..].starts_with(|e: char| e.is_ascii_digit()) {
          end = j + d.len_utf8();
          chars.next();
        } else {
          break;
        }
      }
      let mut word = &s[i..end];
      if chars.peek().is_some_and(|&(_, d)| d == '%') {
        chars.next();
        end += 1;
        word = &s[i..end];
      }
      let paint: Option<Paint> = if first {
        first = false;
        after_keyword = true;
        Some(Paint::Keyword)
      } else if c == '\'' {
        Some(Paint::Type)
      } else if c.is_ascii_digit() {
        Some(Paint::Number)
      } else if OPERATORS.contains(&word) {
        Some(Paint::Operator)
      } else if c.is_uppercase() {
        Some(Paint::Label)
      } else {
        None
      };
      out.push_str(&style.paint_opt(word, paint));
    } else if c == '"' {
      out.push_str(&style.paint(&s[i..], Paint::Quote));
      break;
    } else {
      if after_keyword && c == ':' {
        after_keyword = false;
      }
      let op = matches!(c, '=' | '<' | '>' | '+' | '*' | '\\');
      out.push_str(&style.paint_opt(&c.to_string(), if op { Some(Paint::Operator) } else { None }));
    }
  }
  out
}

#[cfg(test)]
pub fn plain() -> Style {
  Style {
    md: false,
    width: 80,
    base: Color::PLAIN,
  }
}
