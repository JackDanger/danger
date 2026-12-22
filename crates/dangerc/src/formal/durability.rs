//! Crash safety for one straight-line writer and literal recovery assignments.
//! Compare declared predicates, never a guessed relation between field names.
//! A persist/flush separates two independent windows of pending writes.

use danger_rt::durability::{check_crash_safety, DurableStore};
use std::collections::{BTreeMap, BTreeSet};

use super::{scalar, Finding};
use crate::ast::{InvariantScope, Op, Program, SharedKind, StmtKind};
use crate::lexer::Token;

type Loc = u64;
type Words<'a> = BTreeMap<&'a str, (Loc, &'a str)>;

#[derive(Clone, Copy)]
struct Test {
    loc: Loc,
    value: u64,
    equal: bool,
}
impl Test {
    fn holds(self, disk: &DurableStore) -> bool {
        (disk.read_durable(self.loc) == Some(self.value)) == self.equal
    }
}

fn test(words: &Words<'_>, expr: &[Token]) -> Option<Test> {
    let (word, rhs, equal) = match expr {
        [word] => (word, None, true),
        [neg, word] if neg.is("!") => (word, None, false),
        [word, cmp, val] if cmp.is("==") || cmp.is("!=") => (word, Some(val), cmp.is("==")),
        _ => return None,
    };
    let &(loc, ty) = words.get(word.text.as_str())?;
    let value = match rhs {
        Some(token) => scalar::literal(ty, std::slice::from_ref(token))?,
        None if ty == "bool" => 1,
        _ => return None,
    };
    Some(Test { loc, value, equal })
}

fn flush(tokens: &[Token]) -> bool {
    let tokens = match tokens {
        [body @ .., end] if end.is(";") => body,
        body => body,
    };
    matches!(tokens, [name, open, close] if matches!(name.text.as_str(), "persist" | "fsync" | "persist_barrier")
        && open.is("(") && close.is(")"))
}

enum Action {
    Write(Loc, u64),
    Persist,
}

struct Log {
    initial: BTreeMap<Loc, u64>,
    actions: Vec<Action>,
    recovery: BTreeMap<Loc, u64>,
}

fn lower<'a>(program: &'a Program, words: &mut Words<'a>) -> Option<Log> {
    let [proc] = program.procs.as_slice() else {
        return None;
    };
    if proc.index.is_some()
        || proc.dormant
        || proc.only.is_some()
        || !program.variants.is_empty()
        || program.recoveries.len() > 1
        || program.models.iter().any(|m| !m.constraints.is_empty())
    {
        return None;
    }
    let mut log = Log {
        initial: BTreeMap::new(),
        actions: Vec::new(),
        recovery: BTreeMap::new(),
    };
    for shared in program.shared.iter().filter(|s| s.durable) {
        let SharedKind::Atomic { prim } = &shared.kind else {
            return None;
        };
        let loc = words.len() as Loc;
        if shared.havoc || words.insert(&shared.name, (loc, prim)).is_some() {
            return None;
        }
        log.initial
            .insert(loc, scalar::literal(prim, &shared.init)?);
    }
    for stmt in &proc.body {
        log.actions.push(match &stmt.kind {
            StmtKind::OpStmt(Op::Store { place, value, .. }) if place.index.is_none() => {
                let &(loc, ty) = words.get(place.name.as_str())?;
                Action::Write(loc, scalar::literal(ty, value)?)
            }
            StmtKind::Rust(tokens) if flush(tokens) => Action::Persist,
            _ => return None,
        });
    }
    // Constant recovery stores are idempotent. Replaying them after a
    // nested crash always overwrites the same locations with the final values.
    for block in &program.recoveries {
        for statement in block.body.split_inclusive(|token| token.is(";")) {
            let [store, name, eq, val, end] = statement else {
                return None;
            };
            if !store.is("store") || !eq.is("=") || !end.is(";") {
                return None;
            }
            let &(loc, ty) = words.get(name.text.as_str())?;
            log.recovery
                .insert(loc, scalar::literal(ty, std::slice::from_ref(val))?);
        }
    }
    Some(log)
}

impl Log {
    // For each referenced word an arbitrary subset of pending writes leaves
    // its last flushed value or the value of *any one* pending write. The
    // choices are independent for distinct words. This includes every prefix
    // of the window, since no later writes must be selected. Projecting first
    // keeps the runtime's subset enumeration at one write per predicate word.
    fn check(&self, first: Test, second: Test, and: bool) -> Result<(), String> {
        let a = first.loc;
        let b = second.loc;
        let mut base = DurableStore::new([(a, self.initial[&a]), (b, self.initial[&b])]);
        let mut pending = base.clone();
        let mut values = BTreeMap::from([(a, BTreeSet::new()), (b, BTreeSet::new())]);
        for action in self.actions.iter().chain([&Action::Persist]) {
            if let Action::Write(loc, value) = action {
                if let Some(writes) = values.get_mut(loc) {
                    writes.insert(*value);
                    pending.write(*loc, *value);
                }
                continue;
            }
            for (loc, writes) in &mut values {
                writes.insert(base.read_durable(*loc).expect("projected word"));
            }
            for &x in &values[&a] {
                for &y in &values[&b] {
                    if a == b && x != y {
                        continue;
                    }
                    let mut window = base.clone();
                    window.write(a, x);
                    if a != b {
                        window.write(b, y);
                    }
                    check_crash_safety(
                        &window,
                        values.len(),
                        |disk| {
                            for loc in values.keys() {
                                if let Some(val) = self.recovery.get(loc) {
                                    disk.write(*loc, *val);
                                }
                            }
                        },
                        |disk| {
                            if and {
                                first.holds(disk) && second.holds(disk)
                            } else {
                                first.holds(disk) || second.holds(disk)
                            }
                        },
                    )
                    .map_err(|(_, detail)| detail)?;
                }
            }
            pending.persist();
            base = pending.clone();
            values.values_mut().for_each(BTreeSet::clear);
        }
        Ok(())
    }
}

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    if !program.shared.iter().any(|s| s.durable) && program.recoveries.is_empty() {
        return Vec::new();
    }
    let unavailable = |reason: &str| {
        Finding::info(
            module,
            "durability",
            program.recoveries.first().map(|block| block.line),
            format!("no crash-safety verdict: {reason}"),
        )
    };
    if program.invariants.is_empty() {
        return vec![unavailable("no declared state invariant")];
    }
    let mut words = Words::new();
    let Some(log) = lower(program, &mut words) else {
        return vec![unavailable("requires a single straight-line writer with literal durable stores and constant recovery assignments")];
    };
    program.invariants.iter().map(|inv| {
        let name = &inv.name;
        let unsupported = || unavailable(&format!("unsupported predicate `{name}`"));
        if program.invariant_scopes.iter().any(|(n, scope)| n == name && *scope == InvariantScope::Assumed) {
            return unavailable(&format!("`{name}` is assumed"));
        }
        let (left, right, and) = match inv.expr.iter().position(|t| t.is("||") || t.is("&&")) {
            Some(i) => (&inv.expr[..i], &inv.expr[i+1..], inv.expr[i].is("&&")),
            None => (&inv.expr[..], &inv.expr[..], true),
        };
        let (Some(a), Some(b)) = (test(&words, left), test(&words, right)) else { return unsupported() };
        let line = inv.expr.first().map(|t| t.line);
        match log.check(a, b, and) {
            Ok(()) => Finding::pass(module, "durability", line,
                format!("crash-safety proved for `{name}` across all crash cuts in the persistence-marker model")),
            Err(detail) => Finding::error(module, "durability", line,
                format!("crash-safety violation of `{name}` in the persistence-marker model: {detail}")),
        }
    }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projected_images_agree_with_all_subsets_of_every_prefix() {
        // Exhaust every four-step sequence of flushes and binary stores to
        // either address. Compare against the runtime's full mask enumeration.
        for code in 0..5usize.pow(4) {
            let mut n = code;
            let actions = (0..4)
                .map(|_| {
                    let op = n % 5;
                    n /= 5;
                    if op == 4 {
                        Action::Persist
                    } else {
                        Action::Write((op / 2) as u64, (op % 2) as u64)
                    }
                })
                .collect();
            let mut log = Log {
                initial: BTreeMap::from([(0, 0), (1, 0)]),
                actions,
                recovery: BTreeMap::new(),
            };
            for repair in [false, true] {
                if repair {
                    log.recovery.insert(1, 1);
                }
                let published = Test {
                    loc: 0,
                    value: 1,
                    equal: false,
                };
                let ready = Test {
                    loc: 1,
                    value: 1,
                    equal: true,
                };
                let mut disk = DurableStore::new([(0, 0), (1, 0)]);
                let full = log.actions.iter().all(|action| {
                    match action {
                        Action::Persist => disk.persist(),
                        Action::Write(loc, val) => disk.write(*loc, *val),
                    }
                    check_crash_safety(
                        &disk,
                        disk.pending_len().max(1),
                        |image| {
                            if repair {
                                image.write(1, 1);
                            }
                        },
                        |image| {
                            image.read_durable(0) == Some(0) || image.read_durable(1) == Some(1)
                        },
                    )
                    .is_ok()
                });
                assert_eq!(
                    log.check(published, ready, false).is_ok(),
                    full,
                    "case {code}, repair {repair}"
                );
            }
        }
    }
}
