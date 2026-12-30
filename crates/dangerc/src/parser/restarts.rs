//! `restarts N [keeps NAME, ..];`: the whole program may crash and start again, up to N times.
//!
//! A restart is one step of the model-only proc `restart`, an unfair `#[environment]` daemon that is
//! never made to move: every proc starts again from its first statement with fresh locals, every
//! `shared` item takes its first value, the network is empty and no lock is held. What lives outside
//! the replica is kept: the state of each spec that effects are bound to (the service it talks to),
//! `aux` state (what was observed, so a claim can say what an earlier life promised), and each
//! `shared` item that `keeps` names (a disk). The step itself is written by `src/model.rs`; the proc
//! written here gives it a process, a name in traces and a count, `aux __dg_restarts`.

use crate::ast::{Restarts, Tokens};
use crate::diag::{Error, Result};
use crate::lexer::Token;
use crate::sugar::toks;

/// The tokens without the `restarts` item and with the proc that restarts, and the item.
pub fn expand(tokens: Vec<Token>) -> Result<(Vec<Token>, Option<Restarts>)> {
    let mut depth = 0i32;
    let mut found = None;
    for (i, t) in tokens.iter().enumerate() {
        if depth == 0 && t.is("restarts") && (i == 0 || matches!(tokens[i - 1].text.as_str(), ";" | "}" | "]")) {
            if found.is_some() {
                return Err(Error::at(t.line, "a program restarts once: one `restarts N;` item"));
            }
            found = Some(i);
        }
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            _ => {}
        }
    }
    let Some(at) = found else { return Ok((tokens, None)) };
    let line = tokens[at].line;
    let bad = |why: &str| Error::at(line, format!("{why}: the item is `restarts N;` or `restarts N keeps NAME, ..;`"));
    let end = (at..tokens.len()).find(|&j| tokens[j].is(";")).ok_or_else(|| bad("no `;` at its end"))?;
    let body = &tokens[at + 1..end];
    let keeps_at = body.iter().position(|t| t.is("keeps"));
    let count: Tokens = body[..keeps_at.unwrap_or(body.len())].to_vec();
    if count.is_empty() {
        return Err(bad("how many restarts"));
    }
    let mut keeps = Vec::new();
    if let Some(k) = keeps_at {
        for part in body[k + 1..].split(|t| t.is(",")) {
            match part {
                [name] if name.is_ident() => keeps.push(name.text.clone()),
                _ => return Err(bad("each kept item is a name")),
            }
        }
        if keeps.is_empty() {
            return Err(bad("a name after `keeps`"));
        }
    }
    let mut out: Vec<Token> = tokens[..at].to_vec();
    out.extend_from_slice(&tokens[end + 1..]);
    out.extend(toks(
        "aux __dg_restarts: u64 = 0;\n#[model] #[environment] proc restart daemon unfair { loop { aux { __dg_restarts += 1; } } }\n",
        line,
    ));
    Ok((out, Some(Restarts { count, keeps, line })))
}
