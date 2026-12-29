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
            return Err(Error::at(
                line,
                "storage words need a bool or unsigned integer type and a plain literal initializer",
            ));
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

    pub(super) fn lower(self, spec: &mut Spec) -> Result<()> {
        let Some((limit, line)) = self.epochs else {
            if self.durable.is_empty() && self.volatile.is_empty() && self.recovery.is_none() {
                return Ok(());
            }
            return Err(Error::at(spec.line, "a storage spec needs a crash bound, e.g. `crash epochs 2;`"));
        };
        if self.durable.is_empty() {
            return Err(Error::at(line, "crash epochs requires at least one durable word"));
        }
        let stages = self.recovery.unwrap_or_else(|| vec![(vec![], line)]);
        let count = stages.len();
        let staged = count > 1;
        let check_name = |name: &str, at| {
            if reserved(name, staged) {
                return Err(Error::at(at, format!("`{name}` is reserved in a storage spec")));
            }
            Ok(())
        };
        let mut fields = std::collections::BTreeSet::new();
        for v in &spec.vars {
            check_name(&v.name, spec.line)?;
            if !fields.insert(&v.name) {
                return Err(Error::at(spec.line, format!("duplicate storage field `{}`", v.name)));
            }
        }
        for a in &mut spec.actions {
            check_name(&a.name, a.line)?;
            for (name, _) in &a.params {
                check_name(name, a.line)?;
                if fields.contains(name) {
                    return Err(Error::at(a.line, format!("action parameter shadows storage field `{name}`")));
                }
            }
            let mut guard = toks("!recovering", a.line);
            if let Some(old) = a.guard.take() {
                guard.extend(toks("&& (", a.line));
                guard.extend(old);
                guard.extend(toks(")", a.line));
            }
            a.guard = Some(guard);
            lower_body(&mut a.body, &self.durable, staged)?;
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
            lower_body(&mut body, &self.durable, staged)?;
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
        Ok(())
    }
}

// A sync can end an atomic transition. Split a transaction into actions to allow
// a crash before the sync. Reject conditional/embedded markers instead of hoisting them.
fn lower_body(body: &mut Tokens, words: &[Var], staged: bool) -> Result<()> {
    for (i, t) in body.iter().enumerate() {
        if t.is("fsync") {
            if (i != 0 && !body[i - 1].is(";"))
                || !matches!(&body[i + 1..], [l, r, end] if l.is("(") && r.is(")") && end.is(";"))
            {
                return Err(Error::at(
                    t.line,
                    "write `fsync();` as the final standalone statement of a storage action",
                ));
            }
            let line = t.line;
            body.truncate(i);
            for word in words {
                body.extend(toks(&format!("disk_{0} = {0};", word.name), line));
            }
            break;
        }
        if reserved(&t.text, staged) || t.is("let") || t.is("return") {
            return Err(Error::at(
                t.line,
                format!("storage action bodies cannot use `{}`; read storage metadata in guards and claims", t.text),
            ));
        }
    }
    Ok(())
}
