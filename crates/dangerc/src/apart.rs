//! Warns of `aux` code behind a lock that a claim takes to be one step with the lock's block.
use std::collections::BTreeSet;

use crate::ast::{Program, Rhs, Stmt, StmtKind, Temporal, Tokens};
use crate::lexer::Token;
use crate::rename::group_end;

const CHANGES: &[&str] = &["=", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=", "<<=", ">>="];
/// Methods of the standard collections that change what they are called on.
const CHANGERS: &[&str] = &[
    "insert", "remove", "push", "push_back", "push_front", "pop", "pop_back", "pop_front", "clear", "extend", "retain", "take", "replace", "append",
    "truncate", "entry", "get_mut", "iter_mut", "swap", "sort", "drain", "fill",
];

/// `aux` code: its line, and the names it changes.
type Ghosts = (u32, BTreeSet<String>);

struct Finder<'p> {
    program: &'p Program,
    claims: Vec<(&'p str, Vec<&'p Tokens>)>,
    found: Vec<(u32, String)>,
}

/// The line and the text of each warning. Another process may run once a lock is free, so `aux`
/// code behind the block is a step of its own.
pub fn warnings(program: &Program) -> Vec<(u32, String)> {
    let stated = program.invariants.iter().chain(&program.transitions).chain(&program.lemmas);
    let mut claims: Vec<(&str, Vec<&Tokens>)> = stated.map(|c| (c.name.as_str(), vec![&c.expr])).collect();
    claims.extend(program.properties.iter().map(|p| {
        (p.name.as_str(), p.formula.parts())
    }));
    claims.extend(program.refinements.iter().map(|r| (r.spec.as_str(), r.fields.iter().map(|(_, e)| e).collect())));
    let mut finder = Finder { program, claims, found: Vec::new() };
    for p in &program.procs {
        finder.block(&p.body, Vec::new());
    }
    vacuous_claims(program, &mut finder.found);
    finder.found.sort();
    finder.found.dedup();
    finder.found
}

fn unwrapped(mut tokens: &[Token]) -> &[Token] {
    while tokens.len() >= 2 && tokens[0].is("(") && tokens[tokens.len() - 1].is(")") && group_end(tokens, 0) == tokens.len() {
        tokens = &tokens[1..tokens.len() - 1];
    }
    tokens
}

fn is_trivially_true(tokens: &[Token]) -> bool {
    let tokens = unwrapped(tokens);
    matches!(tokens, [t] if t.is("true"))
        || matches!(tokens, [a, eq, b] if eq.is("==") && a.is_ident() && b.is_ident() && a.text == b.text)
}

fn is_trivially_false(tokens: &[Token]) -> bool {
    matches!(unwrapped(tokens), [t] if t.is("false"))
}

/// Warns on trivially true or vacuously satisfied claims (inspired by `apenugon/maraca`, Apache-2.0).
fn vacuous_claims(program: &Program, out: &mut Vec<(u32, String)>) {
    for c in program.invariants.iter().chain(&program.transitions).chain(&program.lemmas) {
        if is_trivially_true(&c.expr) {
            let line = c.expr.first().map_or(1, |t| t.line);
            out.push((line, format!("`{}` is vacuously true: it holds of every state and tests nothing", c.name)));
        }
    }
    for p in &program.properties {
        let vacuous = match &p.formula {
            Temporal::LeadsTo { p: lhs, q: rhs } => is_trivially_false(lhs) || is_trivially_true(rhs),
            Temporal::Eventually { p: inner } | Temporal::AlwaysEventually { p: inner } | Temporal::EventuallyAlways { p: inner } => is_trivially_true(inner),
            Temporal::Within { formula, .. } => match &**formula {
                Temporal::LeadsTo { p: lhs, q: rhs } => is_trivially_false(lhs) || is_trivially_true(rhs),
                Temporal::Eventually { p: inner } | Temporal::AlwaysEventually { p: inner } | Temporal::EventuallyAlways { p: inner } => is_trivially_true(inner),
                _ => false,
            },
        };
        if vacuous {
            let line = p.formula.parts().first().and_then(|t| t.first()).map_or(1, |t| t.line);
            out.push((line, format!("`{}` is vacuously true: it tests nothing", p.name)));
        }
    }
}

/// Whether the claim reads the global `name`, now or as `old.name`.
fn reads(claim: &[&Tokens], name: &str) -> bool {
    claim.iter().any(|t| t.iter().enumerate().any(|(k, w)| w.is(name) && (k == 0 || !t[k - 1].is(".") || k > 1 && t[k - 2].is("old"))))
}

impl Finder<'_> {
    /// `next` is the `aux` code between the end of the block and the step that follows it. Returns
    /// the same for the start of the block.
    fn block(&mut self, body: &[Stmt], mut next: Vec<Ghosts>) -> Vec<Ghosts> {
        for s in body.iter().rev() {
            match &s.kind {
                StmtKind::Lock { lock, body, .. } => {
                    self.judge(s.line, lock, &next);
                    self.block(body, Vec::new());
                    next.clear();
                }
                // The end of the lock's step, which stands between the two.
                StmtKind::Pause => {}
                StmtKind::Aux(tokens) | StmtKind::Let { aux: true, rhs: Rhs::Expr(tokens), .. } => next.push((s.line, self.changed(tokens))),
                StmtKind::If { then, otherwise, .. } => {
                    let mut before = self.block(then, next.clone());
                    before.extend(self.block(otherwise.as_deref().unwrap_or_default(), next));
                    next = before;
                }
                StmtKind::Block(body) => next = self.block(body, next),
                StmtKind::Match { arms, .. } => next = arms.iter().flat_map(|(_, body)| self.block(body, next.clone())).collect(),
                StmtKind::Break | StmtKind::Continue | StmtKind::Return => next.clear(),
                _ => {
                    let past = if s.is_loop() { next.clone() } else { Vec::new() };
                    let inside: Vec<Ghosts> = s.children().into_iter().flat_map(|body| self.block(body, past.clone())).collect();
                    if s.is_interleaving_point() {
                        next.clear();
                    } else {
                        next.extend(inside);
                    }
                }
            }
        }
        next
    }

    fn judge(&mut self, from: u32, lock: &str, next: &[Ghosts]) {
        for (line, changed) in next {
            let ghost_in = |claim: &[&Tokens]| changed.iter().find(|g| reads(claim, g)).cloned();
            let both = self.claims.iter().filter(|(_, claim)| reads(claim, lock)).find_map(|(name, claim)| Some((name, ghost_in(claim)?)));
            if let Some((claim, ghost)) = both {
                self.found.push((
                    *line,
                    format!(
                        "this `aux` is not atomic with the `lock {lock}` block of line {from}: another process can run between the two, \
                         and `{claim}` reads both `{lock}` and `{ghost}`. To make them one step, move the `aux` into the block"
                    ),
                ));
            }
        }
    }

    /// The `aux` state that the code assigns, or calls a changing method on.
    fn changed(&self, tokens: &[Token]) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for (k, t) in tokens.iter().enumerate() {
            let own = k == 0 || !(tokens[k - 1].is(".") || tokens[k - 1].is("::"));
            if !own || !self.program.auxes.iter().any(|a| t.is(&a.name)) {
                continue;
            }
            let mut at = k + 1;
            let changes = loop {
                match tokens.get(at) {
                    Some(n) if n.is("[") => at = group_end(tokens, at),
                    Some(n) if n.is(".") && tokens.get(at + 2).is_some_and(|n| n.is("(")) => break CHANGERS.iter().any(|c| tokens[at + 1].is(c)),
                    Some(n) if n.is(".") => at += 2,
                    Some(n) => break CHANGES.iter().any(|c| n.is(c)),
                    None => break false,
                }
            };
            if changes {
                out.insert(t.text.clone());
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    fn warned(body: &str, claim: &str) -> Vec<(u32, String)> {
        let source = format!(
            "shared m: Mutex<u8> = 0;\nshared x: u8 = 0;\naux ghost: u8 = 0;\naux seen: Vec<u8> = Vec::new();\nproc p[i in 0..2] {{\n{body}\n}}\n{claim}\n"
        );
        super::warnings(&crate::parser::parse(crate::lexer::lex(&source).unwrap()).unwrap().for_build(crate::ast::Only::Model))
    }

    #[test]
    fn aux_code_behind_a_lock_is_named_where_a_claim_reads_both() {
        let claim = "invariant counted: *m == ghost;";
        let found = warned("lock g = m { *g += 1; }\naux { ghost += 1; }", claim);
        assert_eq!(found.iter().map(|(line, _)| *line).collect::<Vec<_>>(), [7]);
        assert!(found[0].1.contains("not atomic with the `lock m` block of line 6") && found[0].1.contains("`counted` reads both `m` and `ghost`"), "{found:?}");
        for body in [
            "lock g = m { *g += 1; }\nlet n: u8 = 1;\naux { ghost += n; }",
            "if i == 0 { lock g = m { *g += 1; } }\naux { ghost += 1; }",
            "if i == 0 { lock g = m { *g += 1; }\naux { ghost += 1; } }",
            "lock g = m { *g += 1; }\nif i == 0 { aux { ghost += 1; } }",
            "loop { lock g = m { *g += 1; }\naux { ghost += 1; } }",
        ] {
            assert_eq!(warned(body, claim).len(), 1, "{body}");
        }
        assert_eq!(warned("lock g = m { *g += 1; }\naux { seen.push(1); }", "transition c: old.seen.len() <= *m as usize;").len(), 1);
    }

    #[test]
    fn aux_code_that_no_claim_ties_to_the_lock_is_let_be() {
        let claim = "invariant counted: *m == ghost;";
        for body in [
            "lock g = m { *g += 1; aux { ghost += 1; } }",
            "store x = 1;\naux { ghost += 1; }",
            "lock g = m { *g += 1; }\nstore x = 1;\naux { ghost += 1; }",
            "lock g = m { *g += 1; }\naux { assert!(ghost < 9); }",
        ] {
            assert!(warned(body, claim).is_empty(), "{body}");
        }
        assert!(warned("lock g = m { *g += 1; }\naux { ghost += 1; }", "invariant small: ghost < 9;").is_empty());
    }

    #[test]
    fn vacuous_claims_are_warned() {
        let found = warned("store x = 1;", "invariant always_ok: true;\ninvariant refl: x == x;\nproperty dead: false leads_to x == 1;\nproperty real: eventually x == 1;");
        assert_eq!(found.len(), 3, "{found:?}");
        assert!(found.iter().any(|(_, m)| m.contains("`always_ok` is vacuously true")), "{found:?}");
        assert!(found.iter().any(|(_, m)| m.contains("`refl` is vacuously true")), "{found:?}");
        assert!(found.iter().any(|(_, m)| m.contains("`dead` is vacuously true")), "{found:?}");
    }
}
