//! The `.cn` statement syntax: lines, keywords, labels, word
//! lines, and the trailing source quote. No logic here: bodies
//! stay text until `load` parses them.

use canon_argue::Kind;
use canon_syntax::Percent;

#[derive(Debug)]
pub enum Stmt {
  /// `<type> name[: meaning]`: a word (a free variable) and, optionally,
  /// how to say it in English.
  Word {
    name: String,
    ty: String,
    gloss: Option<String>,
  },
  Def(String, String),
  /// A premise, optionally belonging to one reading (`prem L [A]: ...`).
  Premise {
    label: String,
    reading: Option<String>,
    /// How sure the author is, in parts per million (`(90%)` is 900_000).
    confidence: Option<Percent>,
    body: String,
  },
  /// `clm` (refute = false) or `rfte` (refute = true), optionally
  /// restricted to some readings and to the premises named after `from`.
  Goal {
    refute: bool,
    /// `qstn`: report the verdict(s), expect nothing.
    question: bool,
    label: String,
    /// `[A, B]`: the readings picked; empty: every one.
    readings: Vec<String>,
    from: Option<Vec<String>>,
    body: String,
  },
  /// `rule L: φ` or `obj L: φ`: attackable; a goal after
  /// one is assessed defeasibly.
  Defeasible {
    kind: Kind,
    label: String,
    /// `rule L [A]: φ`: the reading a rule belongs to.
    reading: Option<String>,
    body: String,
  },
  /// `use words.cn` or `use words.cn: a, b`: another file's words.
  Use {
    path: String,
    only: Option<Vec<String>>,
  },
  /// `unl R: E`: an exception (undercutter) to rule `R`.
  Unless {
    rule: String,
    body: String,
  },
  /// `pref A over B`: item `A` is strictly stronger than item `B` (ABA+).
  Prefer {
    stronger: String,
    weaker: String,
  },
}

/// Statement keywords.
const KEYWORDS: [&str; 10] = ["use", "def", "prem", "clm", "rfte", "qstn", "rule", "unl", "obj", "pref"];

/// A word's name: one identifier starting with a lowercase letter, not a
/// keyword (labels start with a capital letter, so `Rule: ...` with a
/// forgotten keyword is an error, not a word).
pub fn is_word_name(s: &str) -> bool {
  s.starts_with(|c: char| c.is_lowercase()) && s.chars().all(|c| c.is_alphanumeric() || c == '_') && !KEYWORDS.contains(&s)
}

/// `Label` or `Label [R, S]` (readings `R` and `S`).
fn split_readings(head: &str, n: usize) -> Result<(String, Vec<String>), String> {
  let head = head.trim();
  let (label, readings) = match head.split_once('[') {
    Some((label, rest)) => {
      let names = rest
        .strip_suffix(']')
        .ok_or_else(|| format!("line {n}: expected `Label [Reading]`"))?;
      let mut readings = Vec::new();
      for r in names.split(',').map(str::trim) {
        if r.is_empty() || r.contains(char::is_whitespace) {
          return Err(format!("line {n}: a reading name is one word, got `{r}`"));
        }
        readings.push(r.to_string());
      }
      (label.trim(), readings)
    },
    None => (head, Vec::new()),
  };
  if label.is_empty() || label.contains(char::is_whitespace) {
    return Err(format!("line {n}: a label is one word, got `{label}`"));
  }
  if !label.starts_with(|c: char| c.is_uppercase()) {
    return Err(format!("line {n}: a label starts with a capital letter, got `{label}`"));
  }
  Ok((label.to_string(), readings))
}

/// `Label` or `Label [R]`, for what belongs to at most one reading.
fn split_reading(head: &str, n: usize) -> Result<(String, Option<String>), String> {
  let (label, mut readings) = split_readings(head, n)?;
  if readings.len() > 1 {
    return Err(format!("line {n}: a premise or rule belongs to one reading, got {}", readings.join(", ")));
  }
  Ok((label, readings.pop()))
}

/// `90%` or `99.5%`, exact: more than 0 and at most 100.
fn percentage(text: &str, n: usize) -> Result<Percent, String> {
  let bad = || format!("line {n}: a confidence is a percentage above 0 and up to 100, like `(90%)` or `(99.5%)`, got `({text})`");
  let digits = text.trim().strip_suffix('%').ok_or_else(bad)?;
  let (whole, frac) = digits.split_once('.').unwrap_or((digits, ""));
  let all_digits = |s: &str| s.chars().all(|c| c.is_ascii_digit());
  if whole.is_empty() || !all_digits(whole) || !all_digits(frac) || (digits.contains('.') && frac.is_empty()) {
    return Err(bad());
  }
  let p = Percent::parse(whole, frac).ok_or_else(bad)?;
  if p.is_zero() || p > Percent::HUNDRED {
    return Err(bad());
  }
  Ok(p)
}

/// A premise head `Label`, `Label [Reading]`, each optionally followed by
/// `(90%)`: the head without it, and the confidence.
fn split_confidence(head: &str, n: usize) -> Result<(&str, Option<Percent>), String> {
  let head = head.trim();
  match head.strip_suffix(')').and_then(|h| h.rsplit_once('(')) {
    Some((rest, pct)) => Ok((rest.trim_end(), Some(percentage(pct, n)?))),
    None => Ok((head, None)),
  }
}

/// The keyword of a line that reads as a statement of its own (`prem Rule:
/// …`), not as part of a formula or a meaning.
fn starts_statement(line: &str) -> Option<&str> {
  let (kw, rest) = line.split_once(char::is_whitespace)?;
  let labelled = match kw {
    "def" => rest.contains(":="),
    "pref" => rest.contains(" over "),
    "use" => rest.contains(".cn"),
    _ => rest.trim_start().starts_with(|c: char| c.is_uppercase()) && rest.contains(':'),
  };
  (KEYWORDS.contains(&kw) && labelled).then_some(kw)
}

/// A meaning goes inside sentences, so a period at its end is dropped,
/// unless it belongs to an abbreviation (`Acme Inc.`, `the U.S.`).
fn meaning(text: &str) -> String {
  const ABBREVIATIONS: [&str; 10] = ["Inc", "Ltd", "Co", "Corp", "Jr", "Sr", "Bros", "St", "etc", "al"];
  let text = text.trim();
  let Some(short) = text.strip_suffix('.') else {
    return text.to_string();
  };
  let last = short.rsplit(' ').next().unwrap_or("");
  if ABBREVIATIONS.contains(&last) || last.contains('.') || last.chars().count() == 1 {
    text.to_string()
  } else {
    short.to_string()
  }
}

/// Split the file into statements: (first line number, statement).
pub fn statements(src: &str) -> Result<Vec<(usize, Stmt)>, String> {
  let mut joined: Vec<(usize, String)> = Vec::new();
  // A byte order mark (what some editors put first) is not text.
  let src = src.strip_prefix('\u{feff}').unwrap_or(src);
  // Whether the line so far leaves a quoted source text open.
  let mut quoted = false;
  for (i, raw) in src.lines().enumerate() {
    let indented = raw.starts_with(char::is_whitespace);
    // A quote may go on over the next lines of a statement; a meaning has
    // no quoted text, so a `"` in it is only a mark (`is 6" long`).
    let statement = |s: &str| KEYWORDS.contains(&s.split_whitespace().next().unwrap_or(""));
    if !indented || !joined.last().is_some_and(|(_, s)| statement(s)) {
      quoted = false;
    }
    let open = quoted;
    // A comment starts at `--` outside quoted source text.
    let cut = raw.char_indices().find(|&(k, c)| {
      quoted ^= c == '"';
      !quoted && raw[k..].starts_with("--")
    });
    let line = cut.map_or(raw, |(k, _)| &raw[..k]);
    if line.trim().is_empty() {
      continue;
    }
    if indented {
      let Some((first, last)) = joined.last_mut() else {
        return Err(format!("line {}: continuation with nothing to continue", i + 1));
      };
      if !open && let Some(kw) = starts_statement(line.trim()) {
        return Err(format!(
          "line {}: this `{kw}` line is indented, so it would continue line {first}; start it at the beginning of the line",
          i + 1
        ));
      }
      last.push(' ');
      last.push_str(line.trim());
    } else {
      joined.push((i + 1, line.trim().to_string()));
    }
  }
  joined
    .into_iter()
    .map(|(n, s)| {
      let (kw, rest) = s.split_once(char::is_whitespace).unwrap_or((&s, ""));
      let labelled = |rest: &str| -> Result<(String, String), String> {
        let (label, body) = rest
          .split_once(':')
          .ok_or_else(|| format!("line {n}: expected `{kw} Label: formula`"))?;
        let label = label.trim();
        if label.is_empty() {
          return Err(format!("line {n}: missing label"));
        }
        if kw != "prem" && label.ends_with("%)") {
          return Err(format!("line {n}: only premises take a confidence, not `{kw}`"));
        }
        Ok((label.to_string(), body.trim().to_string()))
      };
      let stmt = match kw {
        "def" => {
          let (name, body) = rest
            .split_once(":=")
            .ok_or_else(|| format!("line {n}: expected `def name := term`"))?;
          let name = name.trim();
          if name.is_empty() || name.contains(char::is_whitespace) {
            return Err(format!("line {n}: a definition name is one word, got `{name}`"));
          }
          Stmt::Def(name.to_string(), body.trim().to_string())
        },
        "prem" => {
          let (head, body) = labelled(rest)?;
          let (head, confidence) = split_confidence(&head, n)?;
          let (label, reading) = split_reading(head, n)?;
          Stmt::Premise {
            label,
            reading,
            confidence,
            body,
          }
        },
        "clm" | "rfte" | "qstn" => {
          let (head, body) = labelled(rest)?;
          let (head, from) = match head.split_once(" from ") {
            Some((h, names)) => (h.to_string(), Some(names.split(',').map(|s| s.trim().to_string()).collect())),
            None => (head, None),
          };
          let (label, readings) = split_readings(&head, n)?;
          Stmt::Goal {
            refute: kw == "rfte",
            question: kw == "qstn",
            label,
            readings,
            from,
            body,
          }
        },
        "rule" | "obj" => {
          let (head, body) = labelled(rest)?;
          let (label, reading) = split_reading(&head, n)?;
          if kw == "obj" && reading.is_some() {
            return Err(format!("line {n}: `obj` cannot belong to a reading"));
          }
          Stmt::Defeasible {
            kind: if kw == "rule" { Kind::Rule } else { Kind::Objection },
            label,
            reading,
            body,
          }
        },
        "unl" => {
          let (rule, body) = labelled(rest)?;
          Stmt::Unless { rule, body }
        },
        "use" => {
          let (path, only) = match rest.split_once(':') {
            Some((p, names)) => (
              p.trim(),
              Some(
                names
                  .split(',')
                  .map(|w| w.trim().to_string())
                  .collect::<Vec<_>>(),
              ),
            ),
            None => (rest.trim(), None),
          };
          let names = only
            .as_ref()
            .is_none_or(|o| o.iter().all(|w| is_word_name(w)));
          if !path.ends_with(".cn") || path.contains(|c: char| c.is_whitespace() || c == '"') || !names {
            return Err(format!("line {n}: expected `use words.cn`, or `use words.cn: citizen, voter`"));
          }
          Stmt::Use {
            path: path.to_string(),
            only,
          }
        },
        "pref" => {
          let (stronger, weaker) = rest
            .split_once(" over ")
            .ok_or_else(|| format!("line {n}: expected `pref A over B`"))?;
          let (stronger, weaker) = (stronger.trim(), weaker.trim());
          if [stronger, weaker]
            .iter()
            .any(|s| s.is_empty() || s.contains(char::is_whitespace))
          {
            return Err(format!("line {n}: expected `pref A over B` with two labels"));
          }
          Stmt::Prefer {
            stronger: stronger.to_string(),
            weaker: weaker.to_string(),
          }
        },
        // `<type> name[: meaning]`: a type starts with `'`, `(`, `bool`, `num` or `time`.
        _ if s.starts_with('\'') || s.starts_with('(') || matches!(kw, "bool" | "num" | "time") => {
          let (head, gloss) = match s.split_once(':') {
            Some((h, g)) => (h.trim(), Some(meaning(g))),
            None => (s.trim(), None),
          };
          let bad = || format!("line {n}: expected `<type> name: meaning`, e.g. `'p -> bool citizen: becomes a citizen`");
          let (ty, name) = head.rsplit_once(char::is_whitespace).ok_or_else(bad)?;
          if !name.chars().all(|c| c.is_alphanumeric() || c == '_') || matches!(name, "bool" | "num" | "time") || gloss.as_deref() == Some("") {
            return Err(bad());
          }
          Stmt::Word {
            name: name.to_string(),
            ty: ty.trim().to_string(),
            gloss,
          }
        },
        // `name: meaning` with no type: a statement (`bool`).
        _ if is_word_name(s.split_once(':').map_or(s.as_str(), |(h, _)| h).trim()) => {
          let (name, gloss) = match s.split_once(':') {
            Some((h, g)) => (h.trim(), Some(meaning(g))),
            None => (s.trim(), None),
          };
          if gloss.as_deref() == Some("") {
            return Err(format!("line {n}: expected `name: meaning`"));
          }
          Stmt::Word {
            name: name.to_string(),
            ty: "bool".to_string(),
            gloss,
          }
        },
        other => {
          return Err(format!("line {n}: unknown statement `{other}` (keywords: {})", KEYWORDS.join(", ")));
        },
      };
      Ok((n, stmt))
    })
    .collect()
}

/// Split a statement body into its formula and the source's own words, an
/// optional quoted text at the end. Canon never parses the quote.
pub fn split_source(body: &str, n: usize) -> Result<(&str, Option<&str>), String> {
  let Some(open) = body.find('"') else {
    return Ok((body, None));
  };
  let formula = body[..open].trim_end();
  let quoted = &body[open + 1..];
  match quoted.strip_suffix('"') {
    Some(text) if !text.contains('"') && !formula.is_empty() => Ok((formula, Some(text))),
    Some(_) if formula.is_empty() => Err(format!(
      "line {n}: a statement is a formula; quoted text after it holds the source's own words, e.g. `prem Rule: every p. abode p => citizen p \"Anyone with abode is a citizen.\"`"
    )),
    _ => Err(format!(
      "line {n}: quoted text holds the source's own words and goes once, at the end of the statement"
    )),
  }
}
