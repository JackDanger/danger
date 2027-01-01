//! Claims about who holds a lock and who is inside an effect, read from the explorer's own state
//! instead of a holder bit the model keeps by hand:
//!
//! ```text
//! m.held()                 some thread holds the mutex `m`
//! m.held_by(p)             the process `p` (any member of a set `p`) holds it
//! m.held_by(p[k])          the member `p[k]` holds it
//! ms[i].held(), ms[i].held_by(p)       the same for an element of an array of locks
//! p.in_effect(E), p[k].in_effect(E)    the thread is inside a call of `E`, a `blocking for D` effect,
//!                                      while its ticks pass
//! ```
//!
//! A host task, events thread or pool counts as a process: `POOL.in_effect(E)` asks about any of the
//! pool's workers. The forms are rewritten here, after the host forms (src/parser/host.rs), only
//! inside claims (`invariant`, `property`, `cover`, `lemma`, `transition`): `m.held()` reads
//! `m__owner`, which the checker binds beside `m` (`crate::gen::state_view`), and `p.in_effect(E)`
//! reads the word of `p`'s thread in the host's state, which a `blocking for D` call marks with the
//! effect while its ticks pass.

use std::collections::BTreeMap;

use crate::ast::Effect;
use crate::diag::{Error, Result};
use crate::lexer::{render, Token};
use crate::sugar::toks;

const CLAIMS: &[&str] = &["invariant", "lemma", "transition", "cover", "property"];

#[derive(Clone, Copy, PartialEq)]
enum Lock {
    Mutex,
    Array,
    Semaphore,
}

fn close_of(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(open) {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Some(k);
        }
    }
    None
}

/// The locks and processes the top level declares: by name, what each lock is, and whether each
/// process is a set.
fn declared(tokens: &[Token]) -> (BTreeMap<String, Lock>, BTreeMap<String, bool>) {
    let (mut locks, mut procs) = (BTreeMap::new(), BTreeMap::new());
    let mut depth = 0i32;
    for (i, t) in tokens.iter().enumerate() {
        let top = depth == 0 && (i == 0 || matches!(tokens[i - 1].text.as_str(), ";" | "}" | "]"));
        if top && t.is("shared") && tokens.get(i + 2).is_some_and(|c| c.is(":")) {
            let name = tokens[i + 1].text.clone();
            match (tokens.get(i + 3), tokens.get(i + 4)) {
                (Some(a), _) if a.is("Mutex") => {
                    locks.insert(name, Lock::Mutex);
                }
                (Some(a), Some(b)) if a.is("[") && b.is("Mutex") => {
                    locks.insert(name, Lock::Array);
                }
                (Some(a), _) if a.is("Semaphore") => {
                    locks.insert(name, Lock::Semaphore);
                }
                _ => {}
            }
        }
        if top
            && (t.is("proc") || t.is("machine"))
            && tokens.get(i + 1).is_some_and(Token::is_ident)
        {
            procs.insert(
                tokens[i + 1].text.clone(),
                tokens.get(i + 2).is_some_and(|b| b.is("[")),
            );
        }
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            _ => {}
        }
    }
    (locks, procs)
}

/// The tokens with each holder and effect form of a claim written out.
pub fn expand(tokens: Vec<Token>, effects: &[Effect]) -> Result<Vec<Token>> {
    let asks = |w: &str| tokens.windows(2).any(|p| p[0].is(".") && p[1].is(w));
    if !asks("held") && !asks("held_by") && !asks("in_effect") {
        return Ok(tokens);
    }
    let (locks, procs) = declared(&tokens);
    let mut out = Vec::with_capacity(tokens.len());
    let (mut depth, mut claim) = (0i32, false);
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if depth == 0
            && CLAIMS.iter().any(|w| t.is(w))
            && tokens.get(i + 1).is_some_and(Token::is_ident)
        {
            claim = true;
        }
        if depth == 0 && t.is(";") {
            claim = false;
        }
        let named = t.is_ident() && !(i > 0 && matches!(tokens[i - 1].text.as_str(), "." | "::"));
        if claim && named {
            if let Some((code, next)) = form(&tokens, i, &locks, &procs, effects)? {
                out.extend(toks(&code, t.line));
                i = next;
                continue;
            }
        }
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            _ => {}
        }
        out.push(t.clone());
        i += 1;
    }
    let line = out.last().map_or(1, |t| t.line);
    out.extend(toks(HOLDER, line));
    Ok(out)
}

/// `NAME[INDEX]` from `tokens[at]`: the index, if there is one, and where the tokens go on.
fn indexed(tokens: &[Token], at: usize) -> Option<(Option<String>, usize)> {
    match tokens.get(at + 1) {
        Some(b) if b.is("[") => {
            let close = close_of(tokens, at + 1)?;
            Some((Some(render(&tokens[at + 2..close])), close + 1))
        }
        _ => Some((None, at + 1)),
    }
}

/// The process or set of processes that a holder names: a task, events thread or pool is its workers'.
fn thread_set(name: &str, procs: &BTreeMap<String, bool>) -> String {
    if procs.contains_key(name) { name.to_string() } else { format!("{name}_worker") }
}

/// What a holder form is, for the explorer and for the prover: the explorer's reading is the last
/// argument, from its own state; the prover reads the others (src/formal/control/eval.rs, `holder`).
const HOLDER: &str = "#[allow(dead_code, clippy::too_many_arguments)] fn __dg_holder(_kind: u64, _lock: &str, _at: u64, _proc: &str, _member: u64, _effect: &str, explored: bool) -> bool { explored }";

/// The threads a process names, as the pid of the first and how many: `p`, `p[k]`, or a set `p`.
fn threads(
    name: &str,
    index: Option<&str>,
    procs: &BTreeMap<String, bool>,
    line: u32,
) -> Result<(String, String)> {
    let proc = if procs.contains_key(name) {
        name.to_string()
    } else {
        format!("{name}_worker")
    };
    let Some(&set) = procs.get(&proc) else {
        return Err(Error::at(
            line,
            format!(
                "`{name}` is no process, task, events thread or pool: a holder is one of these"
            ),
        ));
    };
    Ok(match (set, index) {
        (false, None) => (format!("pid::{proc}().index()"), "1".into()),
        (false, Some(_)) => {
            return Err(Error::at(
                line,
                format!("`{name}` is one process, not a set: name it without an index"),
            ))
        }
        (true, Some(k)) => (format!("pid::{proc}(({k}) as usize).index()"), "1".into()),
        (true, None) => (
            format!("pid::base_{proc}()"),
            format!("pid::count_{proc}()"),
        ),
    })
}

/// The form that starts at `tokens[at]`, if one does: its code and where the tokens go on.
fn form(
    tokens: &[Token],
    at: usize,
    locks: &BTreeMap<String, Lock>,
    procs: &BTreeMap<String, bool>,
    effects: &[Effect],
) -> Result<Option<(String, usize)>> {
    let t = &tokens[at];
    let line = t.line;
    let Some((index, after)) = indexed(tokens, at) else {
        return Ok(None);
    };
    let (Some(dot), Some(method), Some(open)) = (
        tokens.get(after),
        tokens.get(after + 1),
        tokens.get(after + 2),
    ) else {
        return Ok(None);
    };
    if !dot.is(".") || !open.is("(") {
        return Ok(None);
    }
    let Some(close) = close_of(tokens, after + 2) else {
        return Ok(None);
    };
    let args = &tokens[after + 3..close];
    let name = t.text.as_str();
    match method.text.as_str() {
        "held" | "held_by" if locks.contains_key(name) => {
            let kind = locks[name];
            if kind == Lock::Semaphore {
                return Err(Error::at(line, format!("`{name}` is a `Semaphore`: its units have no holder; `*{name}` is how many are free")));
            }
            let at = index.as_ref().map_or("u64::MAX".to_owned(), |k| format!("(({k}) as u64)"));
            let owner = match (kind, &index) {
                (Lock::Array, Some(k)) => format!("{name}__owner[({k}) as usize]"),
                (Lock::Array, None) => return Err(Error::at(
                    line,
                    format!(
                        "`{name}` is an array of locks: ask about one element, `{name}[i].{}(..)`",
                        method.text
                    ),
                )),
                (_, Some(_)) => return Err(Error::at(line, format!("`{name}` is not an array"))),
                (_, None) => format!("{name}__owner"),
            };
            let code = if method.is("held") {
                if !args.is_empty() {
                    return Err(Error::at(
                        line,
                        format!(
                            "`{name}.held()` takes nothing: `{name}.held_by(p)` names the holder"
                        ),
                    ));
                }
                format!("__dg_holder(0, \"{name}\", {at}, \"\", u64::MAX, \"\", ({owner}.is_some()))")
            } else {
                let [who, rest @ ..] = args else {
                    return Err(Error::at(
                        line,
                        format!("`{name}.held_by(p)` names a process, `p` or `p[k]`"),
                    ));
                };
                let member = match rest {
                    [] => None,
                    [l, k @ .., r] if l.is("[") && r.is("]") && !k.is_empty() => Some(render(k)),
                    _ => {
                        return Err(Error::at(
                            line,
                            format!("`{name}.held_by(p)` names a process, `p` or `p[k]`"),
                        ))
                    }
                };
                let (base, count) = threads(&who.text, member.as_deref(), procs, line)?;
                let (proc, member) = (thread_set(&who.text, procs), member.map_or("u64::MAX".to_owned(), |m| format!("(({m}) as u64)")));
                format!("__dg_holder(1, \"{name}\", {at}, \"{proc}\", {member}, \"\", ({owner}.unwrap_or(usize::MAX).wrapping_sub({base}) < {count}))")
            };
            Ok(Some((code, close + 1)))
        }
        "in_effect" => {
            let [e] = args else {
                return Err(Error::at(
                    line,
                    format!("`{name}.in_effect(E)` names one effect"),
                ));
            };
            let Some(k) = effects.iter().position(|x| x.name == e.text) else {
                return Err(Error::at(
                    line,
                    format!(
                        "`{name}.in_effect({})`: no effect `{}` is declared",
                        e.text, e.text
                    ),
                ));
            };
            if effects[k].ticks.is_none() {
                return Err(Error::at(
                    line,
                    format!("`{}` is one step of the model, so no thread is ever inside it: declare it `blocking for D` to let its calls take time", e.text),
                ));
            }
            let (base, count) = threads(name, index.as_deref(), procs, line)?;
            let (proc, member) = (thread_set(name, procs), index.as_ref().map_or("u64::MAX".to_owned(), |m| format!("(({m}) as u64)")));
            Ok(Some((
                format!("__dg_holder(2, \"\", u64::MAX, \"{proc}\", {member}, \"{}\", __host_in_effect(__host.as_slice(), {base}, {count}, {}))", e.text, k + 1),
                close + 1,
            )))
        }
        _ => Ok(None),
    }
}
