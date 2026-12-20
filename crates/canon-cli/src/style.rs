//! One colour scheme for everything `canon` prints. Colour goes only to a
//! terminal: it is on when standard output is one and `NO_COLOR` is unset,
//! or when `FORCE_COLOR` is set. Without colour the text is exactly the
//! plain text, so tests and files never see escape codes.
//!
//! Each paint means one thing everywhere:
//!
//! | Paint     | Look         | Used for                                                    |
//! |-----------|--------------|-------------------------------------------------------------|
//! | `Pass`    | bold green   | proved, accepted, "all expectations met"                    |
//! | `Fail`    | bold red     | refuted, rejected, a failed expectation (✗), errors         |
//! | `Open`    | bold yellow  | does not follow, unsupported                                |
//! | `Unknown` | bold blue    | unknown, undecided                                          |
//! | `Warn`    | yellow       | warnings: lint findings, contradictory premises             |
//! | `Label`   | bold         | statement labels and goal heads                             |
//! | `Heading` | bold         | section titles (`Why:`, `Usage:`, page headings)            |
//! | `Keyword` | bold magenta | statement keywords (`prem`, `clm`, …)                       |
//! | `Quote`   | green        | the source's own words, English meanings                    |
//! | `Code`    | cyan         | commands, flags and formulas inside prose                   |
//! | `Added`   | green        | a suggested addition (`+ …` lines of `--fix`)               |
//! | `Dim`     | dim          | line numbers, file paths, "Not used", built-in premises     |
//!
//! The `.cn` highlighting of `canon docs` adds `Type`, `Operator`, `Number`
//! and `Comment`, the same roles as in the editor grammar.

use std::io::IsTerminal;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Paint {
  Pass,
  Fail,
  Open,
  Unknown,
  Warn,
  Label,
  Heading,
  Keyword,
  Quote,
  Code,
  Added,
  Dim,
  Type,
  Operator,
  Number,
  Comment,
}

impl Paint {
  fn ansi(self) -> &'static str {
    match self {
      Paint::Pass => "1;32",
      Paint::Fail => "1;31",
      Paint::Open => "1;33",
      Paint::Unknown => "1;34",
      Paint::Warn => "33",
      Paint::Label | Paint::Heading => "1",
      Paint::Keyword => "1;35",
      Paint::Quote | Paint::Added => "32",
      Paint::Code | Paint::Type | Paint::Number => "36",
      Paint::Operator => "34",
      Paint::Dim | Paint::Comment => "2",
    }
  }
}

/// Whether to colour, decided once per run.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Style {
  pub color: bool,
}

impl Style {
  /// No colour: what tests, files and pipes get.
  pub const PLAIN: Style = Style { color: false };

  /// Colour when standard output is a terminal and `NO_COLOR` is unset, or
  /// when `FORCE_COLOR` is set.
  pub fn detect() -> Style {
    let forced = std::env::var_os("FORCE_COLOR").is_some_and(|v| !v.is_empty());
    let terminal = std::io::stdout().is_terminal() && std::env::var_os("NO_COLOR").is_none_or(|v| v.is_empty());
    Style { color: forced || terminal }
  }

  /// `s` in paint `p`, or `s` itself without colour.
  pub fn paint(&self, s: &str, p: Paint) -> String {
    if self.color && !s.is_empty() {
      format!("\x1b[{}m{s}\x1b[0m", p.ansi())
    } else {
      s.to_string()
    }
  }

  /// The paint of a verdict word, as `canon check` prints it.
  pub fn verdict(&self, verdict: &str) -> String {
    let p = match verdict {
      "proved" | "accepted" => Paint::Pass,
      "refuted" | "rejected" => Paint::Fail,
      "does not follow" | "unsupported" => Paint::Open,
      _ => Paint::Unknown,
    };
    self.paint(verdict, p)
  }
}

/// `s` padded with spaces to `width` visible characters, whatever escape
/// codes it holds: alignment that survives colouring.
pub fn pad(s: &str, width: usize) -> String {
  let visible = visible_len(s);
  format!("{s}{}", " ".repeat(width.saturating_sub(visible)))
}

/// The characters of `s` a terminal shows, escape codes left out.
pub fn visible_len(s: &str) -> usize {
  let mut n = 0;
  let mut chars = s.chars();
  while let Some(c) = chars.next() {
    if c == '\x1b' {
      for d in chars.by_ref() {
        if d == 'm' {
          break;
        }
      }
    } else {
      n += 1;
    }
  }
  n
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn plain_style_adds_nothing_and_padding_ignores_escape_codes() {
    assert_eq!(Style::PLAIN.paint("proved", Paint::Pass), "proved");
    let colored = Style { color: true }.verdict("proved");
    assert_ne!(colored, "proved");
    assert_eq!(visible_len(&colored), 6);
    assert_eq!(visible_len(&pad(&colored, 10)), 10);
  }
}
