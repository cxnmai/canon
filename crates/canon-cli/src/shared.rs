//! `use words.cn`: another file's words and definitions, all of them or the
//! ones listed, as if they were written in place of the line.

use crate::load::load_in;
use crate::syntax::{Stmt, is_word_name, statements};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// A statement, the line of this file it stands at, and, for one another file
/// states, that file.
pub struct Placed {
  pub line: usize,
  pub stmt: Stmt,
  pub from: Option<String>,
  /// The same file, by its full path.
  home: Option<PathBuf>,
}

/// The name a word line or definition declares, or whose exception it states.
fn about(s: &Stmt) -> Option<&str> {
  match s {
    Stmt::Word { name, .. } | Stmt::Def(name, _) => Some(name),
    Stmt::Unless { rule, .. } if is_word_name(rule) => Some(rule),
    _ => None,
  }
}

fn declares(s: &Stmt) -> Option<&str> {
  about(s).filter(|_| !matches!(s, Stmt::Unless { .. }))
}

/// The statements of `src`, with those of the files it uses (looked up from
/// the folder `dir`) in place of its `use` lines. `open` are the files being
/// read, to notice one that uses itself.
pub fn expand(src: &str, dir: &Path, open: &[PathBuf]) -> Result<Vec<Placed>, String> {
  let mut out: Vec<Placed> = Vec::new();
  // Where each name was first declared: a word reached by two routes is one word.
  let mut origin: BTreeMap<String, PathBuf> = BTreeMap::new();
  for (line, stmt) in statements(src)? {
    let Stmt::Use { path, only } = stmt else {
      if let Some(name) = declares(&stmt)
        && let Some(p) = out
          .iter()
          .find(|p| p.from.is_some() && declares(&p.stmt) == Some(name))
      {
        return Err(format!(
          "line {line}: `{name}` is already declared: line {} takes it from {}",
          p.line,
          p.from.as_deref().unwrap_or_default()
        ));
      }
      out.push(Placed {
        line,
        stmt,
        from: None,
        home: None,
      });
      continue;
    };
    let file = dir.join(&path);
    let real = file
      .canonicalize()
      .map_err(|e| format!("line {line}: cannot read {path}: {e}"))?;
    if open.contains(&real) {
      return Err(format!("line {line}: {path} uses this file, so neither can come first"));
    }
    let text = std::fs::read_to_string(&real).map_err(|e| format!("line {line}: cannot read {path}: {e}"))?;
    let inside = |e: String| format!("line {line}: in {path}, {e}");
    let mut deeper = open.to_vec();
    deeper.push(real.clone());
    let home = real.parent().unwrap_or(dir).to_path_buf();
    // It has to be a file in order on its own.
    load_in(&text, &home, &deeper).map_err(inside)?;
    let theirs = expand(&text, &home, &deeper).map_err(inside)?;
    let names: Vec<String> = theirs
      .iter()
      .filter_map(|p| declares(&p.stmt).map(str::to_string))
      .collect();
    if let Some(only) = &only {
      for want in only {
        if !names.contains(want) {
          return Err(format!("line {line}: {path} declares no word `{want}`"));
        }
      }
      // A definition or an exception says nothing without its words.
      for p in &theirs {
        let (Stmt::Def(name, body) | Stmt::Unless { rule: name, body }) = &p.stmt else {
          continue;
        };
        if !only.contains(name) {
          continue;
        }
        let missing: Vec<&String> = names
          .iter()
          .filter(|n| !only.contains(n) && *n != name)
          .filter(|n| {
            body
              .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))
              .any(|w| w == **n)
          })
          .collect();
        if !missing.is_empty() {
          let list = |ws: Vec<&String>| ws.iter().map(|w| w.as_str()).collect::<Vec<_>>().join(", ");
          return Err(format!(
            "line {line}: `{name}` is defined with {}; list what it needs too: `use {path}: {}`",
            missing
              .iter()
              .map(|m| format!("`{m}`"))
              .collect::<Vec<_>>()
              .join(", "),
            list(only.iter().chain(missing.iter().copied()).collect())
          ));
        }
      }
    }
    for p in theirs {
      let Some(name) = about(&p.stmt).map(str::to_string) else { continue };
      if only.as_ref().is_some_and(|o| !o.contains(&name)) {
        continue;
      }
      let home = p.home.unwrap_or_else(|| real.clone());
      if declares(&p.stmt).is_some() {
        match origin.get(&name) {
          Some(o) if *o == home => continue,
          None if !out.iter().any(|q| declares(&q.stmt) == Some(&name)) => {
            origin.insert(name.clone(), home.clone());
          },
          _ => {
            return Err(format!(
              "line {line}: {path} declares `{name}`, which is already declared above; list the words to take, like `use {path}: …`"
            ));
          },
        }
      } else if origin.get(&name).is_some_and(|o| *o != home)
        || out
          .iter()
          .any(|q| matches!((&q.stmt, &p.stmt), (Stmt::Unless { rule: a, body: b }, Stmt::Unless { rule: c, body: d }) if a == c && b == d))
      {
        continue;
      }
      out.push(Placed {
        line,
        stmt: p.stmt,
        from: Some(p.from.unwrap_or_else(|| path.clone())),
        home: Some(home),
      });
    }
  }
  Ok(out)
}
