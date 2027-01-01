//! The points where a process stands between two steps, by the statement that it runs next.
//!
//! A claim or a fact names one as `p[i].at("store x = 1")`. The checker and the prover number the
//! points of a process alike, in the order of its text, and both ask here which of them are meant.

use std::collections::BTreeSet;

use crate::ast::{Program, Tokens};
use crate::diag::{Error, Result};
use crate::lexer::{Kind, Token};

/// The name of the point before `source`.
pub fn name(source: &str, takes_a_lock: bool) -> &str {
    let text = if takes_a_lock { source.split(" {").next().unwrap_or(source) } else { source };
    text.trim_end_matches([';', ' '])
}

/// Which of the points with the same name each one is, from 1, where there are several.
pub fn numbered<S: AsRef<str>>(names: &[S]) -> Vec<Option<usize>> {
    let same = |among: &[S], name: &S| among.iter().filter(|n| n.as_ref() == name.as_ref()).count();
    names.iter().enumerate().map(|(k, name)| (same(names, name) > 1).then(|| same(&names[..=k], name))).collect()
}

/// The points that `statement` names, or the one that is `nth` of them. An access also stands for
/// the statements that keep what it returns.
pub fn meant<S: AsRef<str>>(names: &[S], numbers: &[Option<usize>], statement: &str, nth: Option<usize>) -> Vec<usize> {
    let laid = |text: &str| crate::lexer::lex(text).map_or_else(|_| text.to_owned(), |t| crate::lexer::pretty(&t));
    let done = statement.trim().strip_prefix("after `").and_then(|rest| rest.strip_suffix('`'));
    let wanted = done.map_or_else(|| laid(statement), |done| format!("after `{}`", laid(done)));
    let whole = names.iter().any(|n| n.as_ref() == wanted);
    let access = ["fetch ", "load ", "swap ", "cas "].iter().any(|op| wanted.starts_with(op));
    let reads = |n: &str| !whole && access && n.strip_suffix(wanted.as_str()).is_some_and(|before| before.ends_with("= "));
    let same = (0..names.len()).filter(|k| names[*k].as_ref() == wanted || reads(names[*k].as_ref()));
    same.filter(|k| nth.is_none() || numbers[*k] == nth || (numbers[*k].is_none() && nth == Some(1))).collect()
}

/// A statement that a claim names a point by, and which of several alike.
pub type Asked = (String, Option<usize>);

/// The call `.at("STATEMENT")` or `.at("STATEMENT", NTH)` at `k`, and how many tokens it has.
fn call(tokens: &[Token], k: usize) -> Option<(Asked, usize)> {
    let [dot, at, open, text, rest @ ..] = tokens.get(k..)? else { return None };
    if !(dot.is(".") && at.is("at") && open.is("(") && text.text.starts_with('"')) {
        return None;
    }
    let statement = crate::formal::control::quoted(&text.text)?;
    match rest {
        [close, ..] if close.is(")") => Some(((statement, None), 5)),
        [comma, n, close, ..] if comma.is(",") && n.kind == Kind::Literal && close.is(")") => Some(((statement, Some(n.text.parse().ok()?)), 7)),
        _ => None,
    }
}

/// The process whose member or whole set ends just before `k`.
fn owner<'p>(program: &'p Program, tokens: &[Token], k: usize) -> Option<&'p str> {
    let mut last = k.checked_sub(1)?;
    if tokens[last].is("]") {
        let mut depth = 0;
        last = (0..=last).rev().find(|j| {
            depth += i32::from(tokens[*j].is("]")) - i32::from(tokens[*j].is("["));
            depth == 0
        })?.checked_sub(1)?;
    }
    let field = last > 0 && (tokens[last - 1].is(".") || tokens[last - 1].is("::"));
    program.procs.iter().map(|p| p.name.as_str()).find(|name| !field && tokens[last].is(name))
}

fn claims(program: &mut Program) -> impl Iterator<Item = &mut Tokens> {
    let formulas = program.properties.iter_mut().flat_map(|p| p.exprs_mut()).chain(program.overtakes.iter_mut().flat_map(|o| o.parts_mut()));
    let fields = program.refinements.iter_mut().flat_map(|r| r.fields.iter_mut().map(|(_, e)| e));
    program
        .invariants
        .iter_mut()
        .chain(&mut program.transitions)
        .chain(&mut program.covers)
        .map(|c| &mut c.expr)
        .chain(formulas)
        .chain(fields)
}

/// A claim that names a point: of which process if it says so, and where.
struct Use {
    of: Option<String>,
    asked: Asked,
    line: u32,
}

/// The points that the claims of a program name.
#[derive(Default)]
pub struct Points {
    asked: Vec<Asked>,
    uses: Vec<Use>,
}

impl Points {
    /// Puts the call of a method in place of each point that a claim of `program` names.
    pub fn take(program: &mut Program) -> Points {
        let mut found: BTreeSet<Asked> = BTreeSet::new();
        let names = Program { procs: program.procs.clone(), ..Program::default() };
        for tokens in claims(program) {
            found.extend((0..tokens.len()).filter_map(|k| Some(call(tokens, k)?.0)));
        }
        let asked: Vec<Asked> = found.into_iter().collect();
        let mut uses = Vec::new();
        for tokens in claims(program) {
            let mut k = 0;
            while k < tokens.len() {
                if let Some((this, len)) = call(tokens, k) {
                    let method = asked.iter().position(|a| *a == this).expect("every call was found");
                    let line = tokens[k].line;
                    uses.push(Use { of: owner(&names, tokens, k).map(str::to_owned), asked: this, line });
                    tokens.splice(k..k + len, crate::sugar::toks(&format!(".__at_{method}()"), line));
                }
                k += 1;
            }
        }
        Points { asked, uses }
    }

    /// The name of each method, and the points of a process with these `names` at which it holds.
    pub fn methods(&self, names: &[String]) -> Vec<(String, Vec<usize>)> {
        let numbers = numbered(names);
        self.asked.iter().enumerate().map(|(k, (text, nth))| (format!("__at_{k}"), meant(names, &numbers, text, *nth))).collect()
    }

    /// Refuses a claim that names a point which its process, or any, does not have.
    pub fn check(&self, procs: &[(&str, Vec<String>)]) -> Result<()> {
        for Use { of, asked: (text, nth), line } in &self.uses {
            let mine: Vec<_> = procs.iter().filter(|(name, _)| of.as_ref().is_none_or(|of| of == name)).collect();
            if mine.iter().any(|(_, names)| !meant(names, &numbered(names), text, *nth).is_empty()) {
                continue;
            }
            let known: BTreeSet<String> = mine.iter().flat_map(|(_, names)| names).filter(|n| *n != "start").map(|n| format!("`{n}`")).collect();
            let known = known.into_iter().collect::<Vec<_>>().join(", ");
            let who = of.as_ref().map_or_else(|| "no process stops".to_owned(), |of| format!("`{of}` does not stop"));
            let which = nth.map_or_else(String::new, |n| format!(" number {n}"));
            return Err(Error::at(*line, format!("{who} before a statement `{text}`{which}. The points are {known}")));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spaces_do_not_tell_statements_apart() {
        let names = ["send to a[k] : Msg::Go { n }", "after `send to a[k] : Msg::Go { n }`"];
        let found = |text| meant(&names, &numbered(&names), text, None);
        assert_eq!(found("send to a[k]: Msg::Go { n }"), [0]);
        assert_eq!(found("after `send to a[k]: Msg::Go { n }`"), [1]);
        assert_eq!(found("after `send to a[k]: Msg::Stop`"), [] as [usize; 0]);
    }
}
