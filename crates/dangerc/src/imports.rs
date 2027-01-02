//! `use decisions::{f, g};` takes items from another `.dg` file.
//!
//! Their text, and that of every item that they need, replaces the `use` before the file is read, so
//! the checker, the prover, an audit and a build all see the items as if they stood here. A `use` of
//! anything else, or of a module that the file declares itself, stays as it is.
//!
//! What a `use` can name: functions, constants, statics and types, and the Danger items `param`,
//! `variant`, `spec`, `record`, `codes`, `names` and `shape`. An imported spec brings its params,
//! variants and helpers, so `use table::Table;` lets this file write `refines Table { .. }`, set the
//! params in its `model { .. }` and select the variants with `expect [..]` and `--variant`. Processes,
//! shared state, claims and `expect` lines stay in their file: they are its tests, not its API.
//!
//! `use a::b::m::{..}` reads `a/b/m.dg`. The module is looked up beside this file, and then in each
//! folder above it, up to and including the first one that holds a `.git`. The nearest one wins.
//!
//! `m::NAME` anywhere in the file names `NAME` of a used module `m`, and imports it. Where an
//! imported constant, static or function has the name of another item of this file (or of an item
//! imported from another module), the imported one is renamed and is reached as `m::NAME`. A param,
//! variant or spec that clashes is refused, unless the two are written alike, as a variant always
//! is: then they are one item. An imported variant that no `expect` of this file names is accepted
//! here (`accept v: ".."`), because the expects of its own file run it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::ast::{Only, RustItem, Tokens};
use crate::diag::{Error, Result};
use crate::lexer::{lex, Kind, Token};

/// What one `use` asks for, and where it ends.
struct Use {
    file: PathBuf,
    /// The last segment of its path, by which this file names the module's items: `m` of `m::X`.
    module: String,
    /// `(original_name, optional_alias)` pairs. All the public (or all) items of the file if empty and `all`.
    names: Vec<(String, Option<String>)>,
    all: bool,
    end: usize,
}

/// The Danger items that a `use` can name, beside the Rust ones that the parser reads.
const DANGER: [&str; 8] = ["param", "variant", "spec", "record", "codes", "names", "shape", "predicate"];

/// One item taken from another file.
pub(crate) struct Item {
    pub(crate) keyword: String,
    /// The name it is known by: a function's, a spec's, a `codes` family's.
    pub(crate) name: String,
    /// Every top-level name it declares: one, or the constants and functions of a `codes`,
    /// `names` or `record`.
    provides: Vec<String>,
    pub(crate) tokens: Tokens,
    line: u32,
    public: bool,
}

/// State threaded through recursive module resolution for cycle detection and canonical
/// one-copy deduplication across diamond imports.
struct ResolveState {
    around: Vec<PathBuf>,
    /// Maps canonical file path -> (name in that file -> (canonical origin file, origin name)).
    origins: BTreeMap<PathBuf, BTreeMap<String, (PathBuf, String)>>,
}

fn canon(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

/// The tokens of `file` with the items that it uses from its neighbors.
pub fn resolve(tokens: Tokens, file: &Path) -> Result<Tokens> {
    let mut state = ResolveState { around: vec![file.to_owned()], origins: BTreeMap::new() };
    crate::component::resolve(defined(within(tokens, file, &mut state)?)?, file)
}

/// Where `danger -D NAME=VALUE` leaves its settings for this process and the ones it starts: one
/// `NAME=VALUE` a line.
pub const DEFINES: &str = "DANGER_DEFINES";

/// The tokens with each `-D NAME=VALUE` written in: the value of `param NAME` (or the model value of
/// `shape NAME`), and of `NAME` in every `model { .. }` block, so the setting wins over the file's.
fn defined(tokens: Tokens) -> Result<Tokens> {
    let Ok(defines) = std::env::var(DEFINES) else { return Ok(tokens) };
    let mut items = top_items(&tokens);
    for define in defines.lines().filter(|l| !l.trim().is_empty()) {
        let Some((name, value)) = define.split_once('=') else {
            return Err(Error::at(0, format!("-D takes NAME=VALUE, not `{define}`")));
        };
        let (name, value) = (name.trim(), value.trim());
        let value = lex(value).map_err(|e| Error::at(0, format!("-D {name}={value}: {}", e.message)))?;
        if value.is_empty() {
            return Err(Error::at(0, format!("-D {name}= needs a value")));
        }
        let mut found = false;
        for item in &mut items {
            let line = item.line;
            let value: Tokens = value.iter().map(|t| Token { line, ..t.clone() }).collect();
            match item.keyword.as_str() {
                "param" | "shape" if item.name == name => {
                    let Some(k) = item.tokens.iter().position(|t| t.is("param") || t.is("shape")) else { continue };
                    let Some(eq) = (k..item.tokens.len()).find(|&j| is_at(&item.tokens, j, "=")) else { continue };
                    let end = if item.keyword == "shape" {
                        (eq..item.tokens.len()).find(|&j| is_at(&item.tokens, j, "prod")).unwrap_or(item.tokens.len() - 1)
                    } else {
                        item.tokens.len() - 1
                    };
                    item.tokens.splice(eq + 1..end, value);
                    found = true;
                }
                "model" => {
                    // `NAME = EXPR;` directly inside the block.
                    let mut depth = 0i32;
                    let mut j = 0;
                    while j < item.tokens.len() {
                        let t = &item.tokens[j];
                        depth += i32::from(matches!(t.text.as_str(), "{" | "(" | "[")) - i32::from(matches!(t.text.as_str(), "}" | ")" | "]"));
                        let starts = depth == 1 && j > 0 && (is_at(&item.tokens, j - 1, "{") || is_at(&item.tokens, j - 1, ";"));
                        if starts && t.is(name) && is_at(&item.tokens, j + 1, "=") {
                            let end = (j + 2..item.tokens.len()).find(|&e| is_at(&item.tokens, e, ";") || is_at(&item.tokens, e, "}")).unwrap_or(item.tokens.len());
                            let n = value.len();
                            item.tokens.splice(j + 2..end, value.clone());
                            j += 2 + n;
                            continue;
                        }
                        j += 1;
                    }
                }
                _ => {}
            }
        }
        if !found {
            return Err(Error::at(0, format!("-D {name}: this file has no `param {name}` or `shape {name}` to set")));
        }
    }
    Ok(items.into_iter().flat_map(|i| i.tokens).collect())
}

/// Where a `use` statement starts at `at`, if one does (`use` or `pub use`, `pub(crate) use`).
fn use_at(tokens: &[Token], at: usize) -> Option<usize> {
    let t = &tokens[at];
    if t.is("use") {
        return Some(at);
    }
    if !t.is("pub") {
        return None;
    }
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
}

fn within(tokens: Tokens, file: &Path, state: &mut ResolveState) -> Result<Tokens> {
    let tokens = opened(tokens, file, state)?;
    let modules: BTreeSet<&str> = tokens.windows(2).filter(|w| w[0].is("mod")).map(|w| w[1].text.as_str()).collect();
    // The `use`s of other `.dg` files: where each starts, and what it asks for.
    let mut uses: Vec<(usize, Use)> = Vec::new();
    let mut depth = 0;
    for at in 0..tokens.len() {
        let t = &tokens[at];
        let starts = depth == 0 && (at == 0 || matches!(tokens[at - 1].text.as_str(), ";" | "}"));
        depth += i32::from(matches!(t.text.as_str(), "{" | "(" | "[")) - i32::from(matches!(t.text.as_str(), "}" | ")" | "]"));
        if !starts {
            continue;
        }
        if let Some(u) = use_at(&tokens, at) {
            if let Some(this) = asked(&tokens, u, file, &modules)? {
                uses.push((at, this));
            }
        }
    }
    if uses.is_empty() {
        return Ok(tokens);
    }
    // `m::NAME` outside the `use`s names an item of a used module, and imports it.
    let spans: Vec<std::ops::Range<usize>> = uses.iter().map(|(start, u)| *start..u.end).collect();
    let inside_use = |k: usize| spans.iter().any(|span| span.contains(&k));
    let mut paths: Vec<(usize, usize)> = Vec::new(); // (token index of `m`, use)
    for k in 0..tokens.len().saturating_sub(2) {
        let (m, colons, name) = (&tokens[k], &tokens[k + 1], &tokens[k + 2]);
        if !(m.is_ident() && colons.is("::") && name.is_ident()) || (k > 0 && tokens[k - 1].is("::")) || inside_use(k) {
            continue;
        }
        if let Some(u) = uses.iter().position(|(_, u)| u.module == m.text) {
            paths.push((k, u));
            if !uses[u].1.names.iter().any(|(orig, _)| orig == &name.text) {
                uses[u].1.names.push((name.text.clone(), None));
            }
        }
    }
    let local = local_names(&tokens);
    let mut seen_aliases: BTreeSet<String> = BTreeSet::new();
    for (start, this) in &uses {
        let line = tokens[*start].line;
        for (_, alias) in &this.names {
            if let Some(alias) = alias {
                if local.contains_key(alias) || !seen_aliases.insert(alias.clone()) {
                    return Err(Error::at(line, format!("alias `{alias}` clashes with another `{alias}` in this file")));
                }
            }
        }
    }
    // What each module's names are called here: renamed where they clash or are aliased.
    let mut called: Vec<BTreeMap<String, String>> = vec![BTreeMap::new(); uses.len()];
    let mut here: BTreeMap<String, String> = BTreeMap::new();
    let mut emitted_origin: BTreeMap<(PathBuf, String), String> = BTreeMap::new();
    let mut bare_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut emitted: Vec<Tokens> = Vec::with_capacity(uses.len());
    let mut variants: Vec<(String, PathBuf)> = Vec::new();
    let file_canon = canon(file);
    for (u, (start, this)) in uses.iter().enumerate() {
        let line = tokens[*start].line;
        let items = items(this, line, file, state)?;
        let src = canon(&this.file);
        let mut renames: BTreeMap<String, String> = BTreeMap::new();
        let mut keep: Vec<bool> = Vec::with_capacity(items.len());
        let mut origs_all: Vec<Vec<(PathBuf, String)>> = Vec::with_capacity(items.len());
        let mut direct_aliases: BTreeSet<String> = BTreeSet::new();
        for item in &items {
            let said = crate::lexer::render(&item.tokens);
            let origs: Vec<(PathBuf, String)> = item
                .provides
                .iter()
                .map(|p| state.origins.get(&src).and_then(|m| m.get(p)).cloned().unwrap_or_else(|| (src.clone(), p.clone())))
                .collect();
            let all_emitted = !origs.is_empty() && origs.iter().all(|o| emitted_origin.contains_key(o));
            if all_emitted {
                for (name, orig) in item.provides.iter().zip(&origs) {
                    let existing = emitted_origin[orig].clone();
                    if &existing != name && !matches!(item.keyword.as_str(), "impl" | "use") {
                        renames.insert(name.clone(), existing);
                    }
                }
                keep.push(false);
                origs_all.push(origs);
                continue;
            }
            let mut kept = true;
            for (name, orig) in item.provides.iter().zip(&origs) {
                if let Some(existing) = emitted_origin.get(orig) {
                    if existing != name && !matches!(item.keyword.as_str(), "impl" | "use") {
                        renames.insert(name.clone(), existing.clone());
                    }
                    continue;
                }
                let has_unaliased = this.names.iter().any(|(o, a)| o == name && a.is_none());
                let aliases_for: Vec<&String> = this.names.iter().filter_map(|(o, a)| if o == name { a.as_ref() } else { None }).collect();
                let only_alias = if renameable(item) && !has_unaliased && aliases_for.len() == 1 {
                    Some(aliases_for[0])
                } else {
                    None
                };
                if let Some(alias) = only_alias {
                    let taken = local.contains_key(alias)
                        || here.contains_key(alias)
                        || renames.values().any(|r| r == alias)
                        || items.iter().any(|i| i.provides.contains(alias));
                    if !taken {
                        renames.insert(name.clone(), alias.clone());
                        direct_aliases.insert(alias.clone());
                        continue;
                    }
                }
                let clash = local.get(name).map(|ours| ours != &said).or_else(|| here.get(name).map(|known| *known != said));
                match clash {
                    None => {}
                    // The same text: one item, as two `variant v;` are.
                    Some(false) => kept = false,
                    Some(true) if renameable(item) => {
                        // `MODULE_m_NAME`, which no name of this file or the module's has: never a
                        // `__`, which C and C++ reserve, and the header of `danger emit --abi cpp` names it.
                        let taken = |c: &String| local.contains_key(c) || here.contains_key(c) || renames.values().any(|r| r == c) || items.iter().any(|i| i.provides.contains(c));
                        let mut renamed = format!("{}_m_{name}", this.module);
                        let mut k = 2;
                        while taken(&renamed) {
                            renamed = format!("{}_m{k}_{name}", this.module);
                            k += 1;
                        }
                        renames.insert(name.clone(), renamed);
                    }
                    Some(true) => {
                        return Err(Error::at(
                            line,
                            format!(
                                "the items of {} need its {} `{name}`, and this file has another `{name}`. Rename one",
                                this.file.display(),
                                item.keyword
                            ),
                        ));
                    }
                }
            }
            keep.push(kept);
            origs_all.push(origs);
        }
        let mut out = Tokens::new();
        for ((item, kept), origs) in items.iter().zip(keep).zip(origs_all) {
            if !kept {
                for (name, orig) in item.provides.iter().zip(&origs) {
                    let target = emitted_origin
                        .get(orig)
                        .cloned()
                        .or_else(|| renames.get(name).cloned())
                        .unwrap_or_else(|| name.clone());
                    called[u].insert(name.clone(), target);
                }
                continue;
            }
            let renamed = rename(&item.tokens, &renames, line);
            let said = crate::lexer::render(&item.tokens);
            let rendered_key = if matches!(item.keyword.as_str(), "impl" | "use") {
                Some(crate::lexer::render(&renamed))
            } else {
                None
            };
            for (name, orig) in item.provides.iter().zip(&origs) {
                let final_name = renames.get(name).cloned().unwrap_or_else(|| name.clone());
                let mapped = rendered_key.clone().unwrap_or_else(|| final_name.clone());
                called[u].insert(name.clone(), final_name.clone());
                here.entry(final_name).or_insert_with(|| said.clone());
                emitted_origin.entry(orig.clone()).or_insert_with(|| mapped.clone());
                state.origins.entry(file_canon.clone()).or_default().insert(mapped, orig.clone());
            }
            if item.keyword == "variant" {
                variants.push((item.name.clone(), this.file.clone()));
            }
            out.extend(renamed);
        }
        for (orig_name, alias) in &this.names {
            if let Some(alias) = alias {
                if !direct_aliases.contains(alias) {
                    let target = called[u].get(orig_name).cloned().unwrap_or_else(|| orig_name.clone());
                    if alias != &target {
                        bare_aliases.insert(alias.clone(), target);
                    }
                }
            }
        }
        emitted.push(out);
    }
    let mut out: Tokens = Vec::with_capacity(tokens.len());
    let mut at = 0;
    while at < tokens.len() {
        if let Some(u) = uses.iter().position(|(start, _)| *start == at) {
            out.extend(std::mem::take(&mut emitted[u]));
            at = uses[u].1.end;
            continue;
        }
        if let Some(&(_, u)) = paths.iter().find(|(k, _)| *k == at) {
            let name = &tokens[at + 2];
            let to = called[u].get(&name.text).cloned().unwrap_or_else(|| name.text.clone());
            out.push(Token { text: to, ..name.clone() });
            at += 3;
            continue;
        }
        let t = &tokens[at];
        if t.is_ident() && (at == 0 || !matches!(tokens[at - 1].text.as_str(), "." | "::")) {
            if let Some(target) = bare_aliases.get(&t.text) {
                out.push(Token { text: target.clone(), ..t.clone() });
                at += 1;
                continue;
            }
        }
        out.push(t.clone());
        at += 1;
    }
    if state.around.len() == 1 {
        out.extend(accepted(&out, &variants));
    }
    Ok(out)
}

/// `#[path = "h.dg"] mod h;` whose file declares params, variants, shapes, codes, names or records:
/// those are the program's, so they stand at the top of this file, and the rest of the file becomes
/// the body of `mod h { .. }`, which sees them as an inline module does. Any other `#[path]` module
/// stays as it is.
fn opened(tokens: Tokens, file: &Path, state: &mut ResolveState) -> Result<Tokens> {
    const HOISTED: [&str; 7] = ["param", "variant", "shape", "codes", "names", "record", "predicate"];
    if !tokens.iter().any(|t| t.is("path")) {
        return Ok(tokens);
    }
    let mut out = Tokens::with_capacity(tokens.len());
    for item in top_items(&tokens) {
        let t = &item.tokens;
        // `# [ path = "h.dg" ] [pub] mod NAME ;`
        let path = match t.as_slice() {
            [hash, open, path, eq, lit, close, rest @ ..]
                if hash.is("#") && open.is("[") && path.is("path") && eq.is("=") && close.is("]") && lit.kind == Kind::Literal && item.keyword == "mod" && rest.last().is_some_and(|l| l.is(";")) =>
            {
                crate::cargo::unquote(&lit.text).filter(|p| p.ends_with(".dg"))
            }
            _ => None,
        };
        let Some(helper) = path.map(|p| file.with_file_name(p)).filter(|p| p.is_file()) else {
            out.extend(item.tokens);
            continue;
        };
        let line = item.line;
        let shown = helper.display();
        let text = std::fs::read_to_string(&helper).map_err(|e| Error::at(line, format!("cannot read {shown}: {e}")))?;
        let inside = |e: Error| Error::at(line, format!("{shown}:{}: {}", e.line, e.message));
        state.around.push(helper.clone());
        let helper_tokens = within(lex(&text).map_err(inside)?, &helper, state).map_err(inside)?;
        state.around.pop();
        let parts = top_items(&helper_tokens);
        if !parts.iter().any(|p| HOISTED.contains(&p.keyword.as_str())) {
            out.extend(item.tokens);
            continue;
        }
        let at_line = |tokens: Tokens| tokens.into_iter().map(|t| Token { line, ..t });
        let (hoisted, rest): (Vec<Item>, Vec<Item>) = parts.into_iter().partition(|p| HOISTED.contains(&p.keyword.as_str()));
        for p in hoisted {
            out.extend(at_line(p.tokens));
        }
        // `[pub] mod NAME` without the attribute and the `;`, then the body.
        let head = &item.tokens[6..item.tokens.len() - 1];
        out.extend(at_line(head.to_vec()));
        out.extend(crate::sugar::toks("{", line));
        for p in rest {
            out.extend(at_line(p.tokens));
        }
        out.extend(crate::sugar::toks("}", line));
    }
    Ok(out)
}

/// An `accept` for each imported variant that no `expect` or `accept` of the file names.
fn accepted(tokens: &[Token], variants: &[(String, PathBuf)]) -> Tokens {
    let mut named: BTreeSet<&str> = BTreeSet::new();
    for (k, t) in tokens.iter().enumerate() {
        if t.is("expect") && tokens.get(k + 1).is_some_and(|t| t.is("[")) {
            named.extend(tokens[k + 2..].iter().take_while(|t| !t.is("]")).filter(|t| t.is_ident()).map(|t| t.text.as_str()));
        }
        if t.is("accept") && tokens.get(k + 2).is_some_and(|t| t.is(":")) {
            named.insert(tokens[k + 1].text.as_str());
        }
    }
    let mut out = Tokens::new();
    let line = tokens.last().map_or(1, |t| t.line);
    for (variant, file) in variants {
        if named.insert(variant.as_str()) {
            let from = file.file_name().map(|f| f.to_string_lossy().into_owned()).unwrap_or_default();
            out.extend(crate::sugar::toks(&format!("accept {variant}: \"imported from {from}, whose expects run it\";"), line));
        }
    }
    out
}

/// Whether `tokens[k]` is `text`.
fn is_at(tokens: &[Token], k: usize, text: &str) -> bool {
    tokens.get(k).is_some_and(|t| t.is(text))
}

/// Whether an item that clashes can take another name: a function, constant or static.
fn renameable(item: &Item) -> bool {
    matches!(item.keyword.as_str(), "fn" | "const" | "static") && item.provides.len() == 1
}

/// The tokens with each name in `renames` replaced, all on `line`. A field (after `.`) keeps its name.
fn rename(tokens: &[Token], renames: &BTreeMap<String, String>, line: u32) -> Tokens {
    let mut out: Tokens = Vec::with_capacity(tokens.len());
    for t in tokens {
        let to = (t.is_ident() && !out.last().is_some_and(|p: &Token| p.is(".")))
            .then(|| renames.get(&t.text))
            .flatten()
            .cloned();
        out.push(Token { text: to.unwrap_or_else(|| t.text.clone()), line, ..t.clone() });
    }
    out
}

/// The top-level names this file declares, each with the text of its item.
fn local_names(tokens: &[Token]) -> BTreeMap<String, String> {
    const ITEMS: [&str; 20] = [
        "fn", "const", "static", "struct", "enum", "type", "trait", "param", "union", "variant", "spec", "shared", "aux", "ghost", "proc", "machine", "monitor",
        "record", "shape", "predicate",
    ];
    let mut out = BTreeMap::new();
    for item in top_items(tokens) {
        if !ITEMS.contains(&item.keyword.as_str()) && !matches!(item.keyword.as_str(), "codes" | "names") {
            continue;
        }
        let said = crate::lexer::render(&item.tokens);
        for name in provides(&item.keyword, &item.name, &item.tokens, &[]) {
            out.insert(name, said.clone());
        }
    }
    out
}

/// The top-level items of a file, by their keyword: each with its attributes, up to its `;` or the
/// `}` that closes its body.
pub(crate) fn top_items(tokens: &[Token]) -> Vec<Item> {
    const BRACED: [&str; 17] =
        ["fn", "struct", "enum", "union", "trait", "impl", "mod", "spec", "record", "codes", "names", "proc", "machine", "monitor", "refines", "model", "recovery"];
    let mut out = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        let start = at;
        while tokens.get(at).is_some_and(|t| t.is("#")) {
            // `#[..]`, or the file's own `#![..]`
            let open = if tokens.get(at + 1).is_some_and(|t| t.is("!")) { at + 2 } else { at + 1 };
            at = close(tokens, open).map_or(tokens.len(), |c| c + 1);
        }
        let mut public = false;
        while tokens.get(at).is_some_and(|t| t.is("pub")) {
            public = true;
            at += 1;
            if tokens.get(at).is_some_and(|t| t.is("(")) {
                at = close(tokens, at).map_or(tokens.len(), |c| c + 1);
            }
        }
        let Some(keyword) = tokens.get(at).map(|t| t.text.clone()) else { break };
        let name = tokens.get(at + 1).filter(|t| t.is_ident()).map(|t| t.text.clone()).unwrap_or_default();
        let braced = BRACED.contains(&keyword.as_str());
        let mut end = at;
        let mut depth = 0i32;
        while end < tokens.len() {
            let t = &tokens[end];
            if t.kind == Kind::Punct {
                match t.text.as_str() {
                    "{" | "(" | "[" => depth += 1,
                    "}" | ")" | "]" => depth -= 1,
                    _ => {}
                }
            }
            end += 1;
            if depth == 0 && t.is(";") {
                break;
            }
            if depth == 0 && t.is("}") && braced {
                if tokens.get(end).is_some_and(|t| t.is(";")) {
                    end += 1;
                }
                break;
            }
        }
        let line = tokens[at.min(tokens.len() - 1)].line;
        out.push(Item { keyword, name, provides: Vec::new(), tokens: tokens[start..end].to_vec(), line, public });
        at = end.max(start + 1);
    }
    out
}

/// The index of the bracket that closes the one at `open`.
fn close(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(open) {
        if t.kind != Kind::Punct {
            continue;
        }
        match t.text.as_str() {
            "{" | "(" | "[" => depth += 1,
            "}" | ")" | "]" => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Some(k);
        }
    }
    None
}

/// The names an item declares. `codes`, `names` and `record` stand for constants and functions,
/// which their expansion names; `context` holds the `codes` that a `record` may read.
fn provides(keyword: &str, name: &str, tokens: &[Token], context: &[Token]) -> Vec<String> {
    if !matches!(keyword, "codes" | "names" | "record") {
        return if name.is_empty() { Vec::new() } else { vec![name.to_owned()] };
    }
    let declared = |tokens: Vec<Token>| -> BTreeSet<String> {
        let Ok(expanded) = crate::parser::expanded(tokens) else { return BTreeSet::new() };
        top_items(&expanded).into_iter().filter(|i| !i.name.is_empty() && i.keyword != "impl").map(|i| i.name).collect()
    };
    let before = declared(context.to_vec());
    let after = declared(context.iter().chain(tokens).cloned().collect());
    let mut out: Vec<String> = vec![name.to_owned()];
    out.extend(after.difference(&before).filter(|n| *n != name).cloned());
    out
}

/// The `use` at `at`, if it names a `.dg` file that this one can see.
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
    // `a :: b :: m :: {..}`, `a :: m :: *` or `a :: m :: X`: the segments before the last name the file.
    let mut segments: Vec<&Token> = Vec::new();
    while let [segment, colons, rest @ ..] = path {
        if !(segment.is_ident() && colons.is("::")) {
            break;
        }
        segments.push(segment);
        path = rest;
    }
    let names = path;
    let Some(module) = segments.last() else { return Ok(None) };
    if modules.contains(segments[0].text.as_str()) {
        return Ok(None);
    }
    let relative: PathBuf = segments.iter().map(|s| s.text.as_str()).collect::<PathBuf>().with_extension("dg");
    let Some(found) = look_up(file, &relative) else { return Ok(None) };
    let shown = found.display();
    let (inside, all) = match names {
        [open, inside @ .., close] if open.is("{") && close.is("}") => (inside, false),
        [star] if star.is("*") => (&[][..], true),
        [one] if one.is_ident() => (names, false),
        [one, as_kw, alias] if one.is_ident() && as_kw.is("as") && alias.is_ident() => (names, false),
        _ => return Err(Error::at(line, format!("name what this file uses from {shown} by itself, as in `use {}::{{f, g as h}};`", module.text))),
    };
    let mut parsed_names: Vec<(String, Option<String>)> = Vec::new();
    let mut seen_aliases: BTreeSet<String> = BTreeSet::new();
    let mut idx = 0;
    while idx < inside.len() {
        let orig = &inside[idx];
        if !orig.is_ident() {
            return Err(Error::at(line, format!("`{}` in a `use` of {shown}: name each item as it is there, as in `use {}::{{f, g as h}};`", orig.text, module.text)));
        }
        idx += 1;
        let alias = if inside.get(idx).is_some_and(|t| t.is("as")) {
            let Some(a) = inside.get(idx + 1).filter(|t| t.is_ident()) else {
                return Err(Error::at(line, format!("expected an identifier after `as` in `use` of {shown}")));
            };
            if !seen_aliases.insert(a.text.clone()) {
                return Err(Error::at(line, format!("duplicate alias `{}` in `use` of {shown}", a.text)));
            }
            idx += 2;
            Some(a.text.clone())
        } else {
            None
        };
        parsed_names.push((orig.text.clone(), alias));
        if idx < inside.len() {
            if !inside[idx].is(",") {
                return Err(Error::at(line, format!("`{}` in a `use` of {shown}: separate items with commas, as in `use {}::{{f, g as h}};`", inside[idx].text, module.text)));
            }
            idx += 1;
        }
    }
    Ok(Some(Use { file: found, module: module.text.clone(), names: parsed_names, all, end: end + 1 }))
}

/// `relative` beside `file`, or in the nearest folder above it, up to the first that holds a `.git`.
fn look_up(file: &Path, relative: &Path) -> Option<PathBuf> {
    let beside = file.with_file_name(relative);
    if beside.is_file() {
        return Some(beside);
    }
    let mut dir = file.parent()?.to_path_buf();
    let mut absolute = if dir.as_os_str().is_empty() { std::env::current_dir().ok()? } else { dir.canonicalize().ok()? };
    loop {
        if absolute.join(".git").exists() {
            return None;
        }
        absolute = absolute.parent()?.to_path_buf();
        dir.push("..");
        let candidate = dir.join(relative);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
}

/// The items that `this` names, and all that they need, in the order of their file.
fn items(this: &Use, line: u32, importer: &Path, state: &mut ResolveState) -> Result<Vec<Item>> {
    let shown = this.file.display();
    let same = |a: &Path, b: &Path| a == b || a.canonicalize().ok().zip(b.canonicalize().ok()).is_some_and(|(a, b)| a == b);
    if state.around.iter().any(|f| same(f, &this.file)) {
        return Err(Error::at(line, format!("{shown} uses this file in turn")));
    }
    let whole = std::fs::read_to_string(&this.file).map_err(|e| Error::at(line, format!("cannot read {shown}: {e}")))?;
    let inside = |e: Error| Error::at(line, format!("{shown}:{}: {}", e.line, e.message));
    state.around.push(this.file.clone());
    let tokens = within(lex(&whole).map_err(inside)?, &this.file, state).map_err(inside)?;
    state.around.pop();
    let program = crate::parser::parse(tokens.clone()).map_err(inside)?;
    crate::deprecations::record(&this.file.display().to_string(), &program.deprecations);

    // The Danger items of the file, as written.
    let tops = top_items(&tokens);
    let codes: Tokens = tops.iter().filter(|i| i.keyword == "codes").flat_map(|i| i.tokens.clone()).collect();
    let danger: Vec<Item> = tops
        .into_iter()
        .filter(|i| DANGER.contains(&i.keyword.as_str()) && !i.name.is_empty())
        .map(|mut i| {
            let context: &[Token] = if i.keyword == "codes" { &[] } else { &codes };
            i.provides = provides(&i.keyword, &i.name, &i.tokens, context);
            i
        })
        .collect();
    let by_danger: BTreeMap<&str, usize> = danger.iter().enumerate().flat_map(|(k, i)| i.provides.iter().map(move |n| (n.as_str(), k))).collect();
    // The Rust items, as the parser read them. Those that a `codes`, `names` or `record` stands for
    // come with it instead.
    let all: Vec<RustItem> = program.rust_items;
    let rust_named = |name: &str| {
        all.iter().position(|i| i.keyword != "impl" && i.keyword != "use" && i.name.as_deref() == Some(name)).filter(|_| !by_danger.contains_key(name))
    };
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    enum At {
        Danger(usize),
        Rust(usize),
    }
    let named = |name: &str| by_danger.get(name).map(|&k| At::Danger(k)).or_else(|| rust_named(name).map(At::Rust));
    let is_public = |at: At| match at {
        At::Danger(k) => danger[k].public,
        At::Rust(k) => all[k].body.first().is_some_and(|t| t.is("pub")),
    };
    let is_danger_generated = |k: usize| all[k].name.as_deref().is_some_and(|n| by_danger.contains_key(n));
    let has_pub = danger.iter().any(|i| i.public)
        || all.iter().enumerate().any(|(k, i)| !matches!(i.keyword.as_str(), "impl" | "use") && !is_danger_generated(k) && i.body.first().is_some_and(|t| t.is("pub")));
    let mut pub_needed: BTreeSet<At> = BTreeSet::new();
    if has_pub {
        let mut queue: Vec<At> = (0..danger.len())
            .filter(|&k| danger[k].public)
            .map(At::Danger)
            .chain(
                (0..all.len())
                    .filter(|&k| !matches!(all[k].keyword.as_str(), "impl" | "use") && !is_danger_generated(k) && all[k].body.first().is_some_and(|t| t.is("pub")))
                    .map(At::Rust),
            )
            .collect();
        while let Some(at) = queue.pop() {
            if !pub_needed.insert(at) {
                continue;
            }
            match at {
                At::Danger(k) => {
                    let item = &danger[k];
                    queue.extend(item.tokens.iter().filter(|t| t.is_ident() && !item.provides.contains(&t.text)).filter_map(|t| named(&t.text)));
                }
                At::Rust(k) => {
                    let item = &all[k];
                    if item.inlined {
                        continue;
                    }
                    queue.extend(item.attrs.iter().chain(&item.body).filter(|t| t.is_ident()).filter_map(|t| named(&t.text)));
                    let own = item.name.as_deref().filter(|_| matches!(item.keyword.as_str(), "struct" | "enum" | "union" | "type"));
                    queue.extend((0..all.len()).filter(|j| all[*j].keyword == "impl" && own.is_some_and(|own| implements(&all[*j], own))).map(At::Rust));
                }
            }
        }
    }
    let mut wanted: Vec<At> = Vec::new();
    let mut warned_private: BTreeSet<String> = BTreeSet::new();
    for (name, _) in &this.names {
        let at = named(name).ok_or_else(|| {
            Error::at(line, format!("{shown} declares no function, constant, type, param, variant, spec or record `{name}`"))
        })?;
        if has_pub && !is_public(at) {
            if pub_needed.contains(&at) {
                if warned_private.insert(name.clone()) {
                    eprintln!("warning: {}:{line}: `{name}` in {shown} is private (needed by a `pub` item); mark it `pub` to export it", importer.display());
                }
            } else {
                return Err(Error::at(line, format!("`{name}` in {shown} is private; mark it `pub` to export it")));
            }
        }
        wanted.push(at);
    }
    if this.all {
        wanted.extend(
            (0..all.len())
                .filter(|k| matches!(all[*k].keyword.as_str(), "fn" | "const" | "struct" | "enum"))
                .filter(|k| !all[*k].name.as_deref().is_some_and(|n| by_danger.contains_key(n)))
                .filter(|k| !has_pub || all[*k].body.first().is_some_and(|t| t.is("pub")))
                .map(At::Rust),
        );
        wanted.extend(
            (0..danger.len())
                .filter(|k| matches!(danger[*k].keyword.as_str(), "record" | "codes" | "names"))
                .filter(|k| !has_pub || danger[*k].public)
                .map(At::Danger),
        );
    }
    let mut kept: BTreeSet<At> = BTreeSet::new();
    while let Some(at) = wanted.pop() {
        if !kept.insert(at) {
            continue;
        }
        match at {
            At::Danger(k) => {
                let item = &danger[k];
                wanted.extend(item.tokens.iter().filter(|t| t.is_ident() && !item.provides.contains(&t.text)).filter_map(|t| named(&t.text)));
            }
            At::Rust(k) => {
                let item = &all[k];
                if item.inlined {
                    return Err(Error::at(line, format!("`{}` of {shown} works on the shared state of that file, so no other file can use it", item.name.as_deref().unwrap_or_default())));
                }
                wanted.extend(item.attrs.iter().chain(&item.body).filter(|t| t.is_ident()).filter_map(|t| named(&t.text)));
                let own = item.name.as_deref().filter(|_| matches!(item.keyword.as_str(), "struct" | "enum" | "union" | "type"));
                wanted.extend((0..all.len()).filter(|j| all[*j].keyword == "impl" && own.is_some_and(|own| implements(&all[*j], own))).map(At::Rust));
            }
        }
    }
    let kept_rust: Vec<&RustItem> = kept.iter().filter_map(|at| if let At::Rust(k) = at { Some(&all[*k]) } else { None }).collect();
    let uses: Vec<usize> = (0..all.len()).filter(|k| all[*k].keyword == "use" && !kept_rust.is_empty() && brings(&all[*k], kept_rust.iter().copied())).collect();
    kept.extend(uses.into_iter().map(At::Rust));
    let mut out: Vec<Item> = kept
        .into_iter()
        .map(|at| match at {
            At::Danger(k) => {
                let i = &danger[k];
                Item { keyword: i.keyword.clone(), name: i.name.clone(), provides: i.provides.clone(), tokens: i.tokens.clone(), line: i.line, public: i.public }
            }
            At::Rust(k) => {
                let i = &all[k];
                let public = i.body.first().is_some_and(|t| t.is("pub"));
                let name = i.name.clone().filter(|_| !matches!(i.keyword.as_str(), "impl" | "use"));
                let tokens = text(i);
                let line = tokens.iter().map(|t| t.line).find(|l| *l > 0).unwrap_or(0);
                // An `impl` or a `use` is known by its text: two alike are one.
                let key = name.clone().unwrap_or_else(|| crate::lexer::render(&tokens));
                Item { keyword: i.keyword.clone(), provides: vec![key.clone()], name: key, tokens, line, public }
            }
        })
        .collect();
    out.sort_by_key(|i| i.line);
    Ok(out)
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

/// The text of a Rust item, with the attribute that the parser took from it.
fn text(item: &RustItem) -> Tokens {
    let only = match item.only {
        Some(Only::Model) => "#[model]",
        Some(Only::Native) => "#[native]",
        None => "",
    };
    let line = item.body.first().map_or(0, |t| t.line);
    let mut out = crate::sugar::toks(only, line);
    out.extend(item.attrs.iter().chain(&item.body).cloned());
    out
}
