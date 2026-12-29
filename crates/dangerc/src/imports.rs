//! `use decisions::{f, g};` takes functions from the `.dg` file beside this one.
//!
//! Their text, and that of every item that they need, replaces the `use` before the file is read, so
//! the checker, the prover, an audit and a build all see the functions as if they stood here. A
//! `use` of anything else, or of a module that the file declares itself, stays as it is.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::ast::{Only, RustItem, Tokens};
use crate::diag::{Error, Result};
use crate::lexer::{lex, Token};

/// What one `use` asks for, and where it ends.
struct Use {
    file: PathBuf,
    /// All the functions of the file if empty.
    names: Vec<String>,
    end: usize,
}

/// The tokens of `file` with the items that it uses from its neighbors.
pub fn resolve(tokens: Tokens, file: &Path) -> Result<Tokens> {
    within(tokens, file, &mut vec![file.to_owned()])
}

fn within(tokens: Tokens, file: &Path, around: &mut Vec<PathBuf>) -> Result<Tokens> {
    let modules: BTreeSet<&str> = tokens.windows(2).filter(|w| w[0].is("mod")).map(|w| w[1].text.as_str()).collect();
    let mut out: Tokens = Vec::with_capacity(tokens.len());
    let mut here: BTreeMap<String, String> = BTreeMap::new();
    let (mut at, mut depth) = (0, 0);
    while at < tokens.len() {
        let t = &tokens[at];
        depth += i32::from(matches!(t.text.as_str(), "{" | "(" | "[")) - i32::from(matches!(t.text.as_str(), "}" | ")" | "]"));
        let use_at = if depth == 0 && (at == 0 || matches!(tokens[at - 1].text.as_str(), ";" | "}")) {
            if t.is("use") {
                Some(at)
            } else if t.is("pub") {
                let mut next = at + 1;
                if tokens.get(next).is_some_and(|t| t.is("(")) {
                    let mut d = 0i32;
                    while let Some(tok) = tokens.get(next) {
                        d += i32::from(tok.is("(")) - i32::from(tok.is(")"));
                        next += 1;
                        if d == 0 {
                            break;
                        }
                    }
                }
                tokens.get(next).is_some_and(|t| t.is("use")).then_some(next)
            } else {
                None
            }
        } else {
            None
        };
        let Some(this) = use_at.map(|u| asked(&tokens, u, file, &modules)).transpose()?.flatten() else {
            out.push(t.clone());
            at += 1;
            continue;
        };
        for item in items(&this, t.line, around)? {
            let said = crate::lexer::render(&item.body);
            let name = item.name.clone().filter(|_| !matches!(item.keyword.as_str(), "impl" | "use")).unwrap_or_else(|| said.clone());
            if declares(&tokens, &name) || here.get(&name).is_some_and(|known| *known != said) {
                return Err(Error::at(t.line, format!("the functions of {} need its `{name}`, and this file has another `{name}`. Rename one", this.file.display())));
            }
            if here.insert(name, said).is_none() {
                out.extend(text(&item, t.line));
            }
        }
        at = this.end;
    }
    Ok(out)
}

/// Whether the file itself declares an item with this name.
fn declares(tokens: &[Token], name: &str) -> bool {
    const ITEMS: [&str; 9] = ["fn", "const", "static", "struct", "enum", "type", "trait", "param", "union"];
    let mut depth = 0;
    tokens.windows(2).any(|w| {
        depth += i32::from(w[0].is("{")) - i32::from(w[0].is("}"));
        depth == 0 && ITEMS.contains(&w[0].text.as_str()) && w[1].is(name)
    })
}

/// The `use` at `at`, if it names a `.dg` file beside `file`.
fn asked(tokens: &[Token], at: usize, file: &Path, modules: &BTreeSet<&str>) -> Result<Option<Use>> {
    let line = tokens[at].line;
    let Some(end) = tokens[at..].iter().position(|t| t.is(";")).map(|n| at + n) else { return Ok(None) };
    let mut path = &tokens[at + 1..end];
    while let [first, colons, rest @ ..] = path {
        if !(matches!(first.text.as_str(), "self" | "super" | "crate") && colons.is("::")) {
            break;
        }
        path = rest;
    }
    let [module, colons, names @ ..] = path else { return Ok(None) };
    let beside = file.with_file_name(format!("{}.dg", module.text));
    if !module.is_ident() || !colons.is("::") || modules.contains(module.text.as_str()) || !beside.is_file() {
        return Ok(None);
    }
    let inside = match names {
        [open, inside @ .., close] if open.is("{") && close.is("}") => inside,
        [all] if all.is("*") => &[],
        [one] if one.is_ident() => names,
        _ => return Err(Error::at(line, format!("name what this file uses from {} by itself, as in `use {}::{{f, g}};`", beside.display(), module.text))),
    };
    if let Some(odd) = inside.iter().enumerate().find(|(k, t)| if k % 2 == 0 { !t.is_ident() } else { !t.is(",") }) {
        return Err(Error::at(line, format!("`{}` in a `use` of {}: name each item as it is there, as in `use {}::{{f, g}};`", odd.1.text, beside.display(), module.text)));
    }
    let names = inside.iter().step_by(2).map(|t| t.text.clone()).collect();
    Ok(Some(Use { file: beside, names, end: end + 1 }))
}

/// The items that `this` names, and all that they need, in the order of their file.
fn items(this: &Use, line: u32, around: &mut Vec<PathBuf>) -> Result<Vec<RustItem>> {
    let shown = this.file.display();
    if around.contains(&this.file) {
        return Err(Error::at(line, format!("{shown} uses this file in turn")));
    }
    let whole = std::fs::read_to_string(&this.file).map_err(|e| Error::at(line, format!("cannot read {shown}: {e}")))?;
    let inside = |e: Error| Error::at(line, format!("{shown}:{}: {}", e.line, e.message));
    around.push(this.file.clone());
    let tokens = within(lex(&whole).map_err(inside)?, &this.file, around).map_err(inside)?;
    around.pop();
    let program = crate::parser::parse(tokens).map_err(inside)?;
    let all = program.rust_items;
    let named = |name: &str| all.iter().position(|i| i.keyword != "impl" && i.keyword != "use" && i.name.as_deref() == Some(name));
    let mut wanted = Vec::new();
    for name in &this.names {
        wanted.push(named(name).ok_or_else(|| Error::at(line, format!("{shown} declares no function, constant or type `{name}`")))?);
    }
    if this.names.is_empty() {
        wanted.extend((0..all.len()).filter(|k| matches!(all[*k].keyword.as_str(), "fn" | "const" | "struct" | "enum")));
    }
    let mut kept: BTreeSet<usize> = BTreeSet::new();
    while let Some(k) = wanted.pop() {
        if !kept.insert(k) {
            continue;
        }
        let item = &all[k];
        if item.inlined {
            return Err(Error::at(line, format!("`{}` of {shown} works on the shared state of that file, so no other file can use it", item.name.as_deref().unwrap_or_default())));
        }
        wanted.extend(item.attrs.iter().chain(&item.body).filter(|t| t.is_ident()).filter_map(|t| named(&t.text)));
        let own = item.name.as_deref().filter(|_| matches!(item.keyword.as_str(), "struct" | "enum" | "union" | "type"));
        wanted.extend((0..all.len()).filter(|j| all[*j].keyword == "impl" && own.is_some_and(|own| implements(&all[*j], own))));
    }
    let uses = (0..all.len()).filter(|k| all[*k].keyword == "use" && !kept.is_empty());
    let kept: BTreeSet<usize> = uses.filter(|u| brings(&all[*u], kept.iter().map(|k| &all[*k]))).chain(kept.iter().copied()).collect();
    Ok(all.into_iter().enumerate().filter(|(k, _)| kept.contains(k)).map(|(_, item)| item).collect())
}

/// Whether this `impl` is for the type `name`.
fn implements(item: &RustItem, name: &str) -> bool {
    item.body.iter().take_while(|t| !t.is("{")).any(|t| t.is(name))
}

/// Whether some item says a name that this `use` brings.
fn brings<'a>(item: &RustItem, mut kept: impl Iterator<Item = &'a RustItem>) -> bool {
    let names: BTreeSet<&str> = item.body.iter().filter(|t| t.is_ident()).map(|t| t.text.as_str()).collect();
    kept.any(|k| k.body.iter().any(|t| names.contains(t.text.as_str()) && !t.is("use") && !t.is("pub")))
}

/// The text of an item as if it stood on `line`.
fn text(item: &RustItem, line: u32) -> Tokens {
    let only = match item.only {
        Some(Only::Model) => "#[model]",
        Some(Only::Native) => "#[native]",
        None => "",
    };
    let mut out = crate::sugar::toks(only, line);
    out.extend(item.attrs.iter().chain(&item.body).map(|t| Token { line, ..t.clone() }));
    out
}
