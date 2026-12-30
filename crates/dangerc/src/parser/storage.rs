//! Storage specifications lower once, before either simulation or exhaustive exploration.
//! Each durable scalar has a live value and one persisted image. A background step can
//! save that scalar independently between actions. Only a completed fsync saves them all.

use crate::ast::{Action, Fairness, Spec, Tokens, Var};
use crate::diag::{Error, Result};
use crate::lexer::Token;
use crate::sugar::toks;

#[derive(Default)]
pub(super) struct Storage {
    durable: Vec<Var>,
    volatile: Vec<Var>,
    epochs: Option<(u64, u32)>,
    recovery: Option<Vec<(Tokens, u32)>>,
    /// The rules broken so far: every one is reported, not only the first.
    broken: Vec<Error>,
}

/// One error that names every broken rule: the first, then each other one by its line.
fn all(mut broken: Vec<Error>) -> Result<()> {
    if broken.is_empty() {
        return Ok(());
    }
    broken.sort_by_key(|e| e.line);
    broken.dedup_by(|a, b| a.line == b.line && a.message == b.message);
    let first = broken.remove(0);
    let mut message = first.message;
    for e in &broken {
        message.push_str(&format!("\n  and at line {}: {}", e.line, e.message));
    }
    Err(Error::at(first.line, message))
}

fn reserved(name: &str, staged: bool) -> bool {
    matches!(name, "epoch" | "recovering" | "crash" | "recovery" | "fsync")
        || name.starts_with("disk_")
        || name.starts_with("persist_")
        || (staged && name.starts_with("recovery_"))
}

fn action(name: String, guard: &str, body: Tokens, line: u32) -> Action {
    Action {
        name,
        fair: None,
        params: vec![],
        types: vec![],
        guard: Some(toks(guard, line)),
        split: vec![],
        body,
        line,
    }
}

impl Storage {
    pub(super) fn word(&mut self, var: &Var, durable: bool, line: u32) -> Result<()> {
        let valid = match (&var.ty[..], &var.init[..]) {
            ([ty], [init]) if ty.is("bool") => init.is("true") || init.is("false"),
            ([ty], [init]) => match ty.text.as_str() {
                "u8" => init.text.parse::<u8>().is_ok(),
                "u16" => init.text.parse::<u16>().is_ok(),
                "u32" => init.text.parse::<u32>().is_ok(),
                "u64" => init.text.parse::<u64>().is_ok(),
                "usize" => init.text.parse::<usize>().is_ok(),
                _ => false,
            },
            _ => false,
        };
        if !valid {
            self.broken.push(Error::at(line, format!("storage word `{}` needs a bool or unsigned integer type and a plain literal initializer", var.name)));
        }
        if durable {
            self.durable.push(var.clone());
        } else {
            self.volatile.push(var.clone());
        }
        Ok(())
    }

    pub(super) fn limit(&mut self, tokens: &[Token], line: u32) -> Result<()> {
        if self.epochs.is_some() {
            return Err(Error::at(line, "duplicate crash epoch bound"));
        }
        let n = match tokens {
            [t] => t.text.parse::<u64>().ok(),
            _ => None,
        };
        let n = n.filter(|n| *n > 0).ok_or_else(|| Error::at(line, "crash epochs needs a positive decimal integer"))?;
        self.epochs = Some((n, line));
        Ok(())
    }

    pub(super) fn recover(&mut self, stages: Vec<(Tokens, u32)>, line: u32) -> Result<()> {
        if self.recovery.replace(stages).is_some() {
            return Err(Error::at(line, "duplicate recovery block"));
        }
        Ok(())
    }

    pub(super) fn lower(mut self, spec: &mut Spec) -> Result<()> {
        let mut broken = std::mem::take(&mut self.broken);
        if self.epochs.is_none() {
            if self.durable.is_empty() && self.volatile.is_empty() && self.recovery.is_none() && broken.is_empty() {
                return Ok(());
            }
            broken.push(Error::at(spec.line, "a storage spec needs a crash bound, e.g. `crash epochs 2;`"));
        }
        // Lowered all the same, so that each broken rule is named at once.
        let (limit, line) = self.epochs.unwrap_or((1, spec.line));
        let lowered = self.lowered(spec, limit, line);
        broken.extend(lowered.err().map(|e: Errors| e.0).unwrap_or_default());
        all(broken)
    }

    fn lowered(self, spec: &mut Spec, limit: u64, line: u32) -> std::result::Result<(), Errors> {
        let mut broken: Vec<Error> = Vec::new();
        if self.durable.is_empty() {
            broken.push(Error::at(line, "crash epochs requires at least one durable word"));
        }
        let stages = self.recovery.unwrap_or_else(|| vec![(vec![], line)]);
        let count = stages.len();
        let staged = count > 1;
        let check_name = |name: &str, at, broken: &mut Vec<Error>| {
            if reserved(name, staged) {
                broken.push(Error::at(at, format!("`{name}` is reserved in a storage spec")));
            }
        };
        let mut fields = std::collections::BTreeSet::new();
        for v in &spec.vars {
            check_name(&v.name, spec.line, &mut broken);
            if !fields.insert(&v.name) {
                broken.push(Error::at(spec.line, format!("duplicate storage field `{}`", v.name)));
            }
        }
        for a in &mut spec.actions {
            check_name(&a.name, a.line, &mut broken);
            for (name, _) in &a.params {
                check_name(name, a.line, &mut broken);
                if fields.contains(name) {
                    broken.push(Error::at(a.line, format!("action parameter shadows storage field `{name}`")));
                }
            }
            let mut guard = toks("!recovering", a.line);
            if let Some(old) = a.guard.take() {
                guard.extend(toks("&& (", a.line));
                guard.extend(old);
                guard.extend(toks(")", a.line));
            }
            a.guard = Some(guard);
            broken.extend(lower_body(&mut a.body, &self.durable, staged));
        }
        for (name, ty, init) in [("epoch", "u64", "0"), ("recovering", "bool", "false")] {
            spec.vars.push(Var { name: name.into(), ty: toks(ty, line), init: toks(init, line) });
        }
        let mut crash = toks("epoch += 1; recovering = true;", line);
        // A second power loss discards volatile progress even when a repair
        // already flushed data. Keep the old state layout for atomic recovery.
        if staged {
            spec.vars.push(Var { name: "recovery_step".into(), ty: toks("u64", line), init: toks("0", line) });
            crash.extend(toks("recovery_step = 0;", line));
        }
        for var in &self.durable {
            let name = &var.name;
            let disk = format!("disk_{name}");
            spec.vars.push(Var { name: disk.clone(), ..var.clone() });
            spec.actions.push(action(
                format!("persist_{name}"),
                &format!("{disk} != {name}"),
                toks(&format!("{disk} = {name};"), line),
                line,
            ));
            crash.extend(toks(&format!("{name} = {disk};"), line));
        }
        for var in &self.volatile {
            crash.extend(toks(&format!("{} =", var.name), line));
            crash.extend(var.init.clone());
            crash.extend(toks(";", line));
        }
        spec.actions.push(action("crash".into(), &format!("epoch < {limit}"), crash, line));
        for (i, (mut body, at)) in stages.into_iter().enumerate() {
            broken.extend(lower_body(&mut body, &self.durable, staged));
            let mut guard = "recovering".to_string();
            let next = i + 1;
            if staged {
                guard.push_str(&format!(" && recovery_step == {i}"));
                let progress = if next == count { 0 } else { next };
                body.extend(toks(&format!("recovery_step = {progress};"), at));
            }
            if next == count {
                body.extend(toks("recovering = false;", at));
            }
            let name = if i == 0 { "recovery".into() } else { format!("recovery_{next}") };
            let mut recovery = action(name, &guard, body, at);
            recovery.fair = Some(Fairness::Weak);
            spec.actions.push(recovery);
        }
        if broken.is_empty() { Ok(()) } else { Err(Errors(broken)) }
    }
}

/// The rules that lowering found broken.
struct Errors(Vec<Error>);

// A sync can end an atomic transition. Split a transaction into actions to allow
// a crash before the sync. Reject conditional/embedded markers instead of hoisting them.
fn lower_body(body: &mut Tokens, words: &[Var], staged: bool) -> Vec<Error> {
    let mut broken = Vec::new();
    let mut depth = 0i32;
    let mut sync = None;
    for (i, t) in body.iter().enumerate() {
        if t.is("fsync") && sync.is_none() {
            // A statement of its own at the top of the body, after a `;` or a closed block, and the last.
            let after_statement = i == 0 || body[i - 1].is(";") || (depth == 0 && body[i - 1].is("}"));
            if depth != 0 || !after_statement || !matches!(&body[i + 1..], [l, r, end] if l.is("(") && r.is(")") && end.is(";")) {
                broken.push(Error::at(t.line, "write `fsync();` as the final standalone statement of a storage action"));
            } else {
                sync = Some(i);
            }
            continue;
        }
        depth += i32::from(t.is("{")) - i32::from(t.is("}"));
        if (reserved(&t.text, staged) && !t.is("fsync")) || t.is("let") || t.is("return") {
            broken.push(Error::at(t.line, format!("storage action bodies cannot use `{}`; read storage metadata in guards and claims", t.text)));
        }
    }
    if let Some(i) = sync.filter(|_| broken.is_empty()) {
        let line = body[i].line;
        body.truncate(i);
        for word in words {
            body.extend(toks(&format!("disk_{0} = {0};", word.name), line));
        }
    }
    broken
}
