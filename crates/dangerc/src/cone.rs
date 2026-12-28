//! Which invariants stand whatever a process does, so that they are settled although it panicked.
//!
//! The words of a program are its `shared` and `aux` state and its processes, which stand for their
//! locals. Everything an invariant reads is inside, and so is each process that may write a word
//! inside, with all it mentions. The rest can neither change what is inside nor stop it, so the
//! states that the inside reaches alone are all it ever reaches, and a search has them unless a
//! process inside panicked. `proofs/src/Apart.antt` proves this as `an_apart_claim_is_searched`.
//!
//! What a process mentions counts as read, and as written too unless it only loads it.
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{walk, Op, Program, Stmt, StmtKind};
use crate::lexer::Token;

type Words = BTreeSet<String>;

/// For each invariant, the processes that cannot change what it says. Empty for a program in which
/// something other than a named word ties processes together.
pub fn apart(program: &Program) -> Vec<(&str, Vec<&str>)> {
    let tied = program.shared.iter().any(|s| s.havoc || s.durable)
        || !program.monitors.is_empty()
        || !program.recoveries.is_empty()
        || program.procs.iter().any(|p| p.mailbox.is_some() || p.dormant || p.may_panic || ties(&p.body));
    if tied {
        return Vec::new();
    }
    let reader = Reader::new(program);
    let procs: Vec<(&str, Words, Words)> = program
        .procs
        .iter()
        .map(|p| {
            let (mut read, mut written) = reader.body(&p.body);
            for bound in p.index.iter().flat_map(|(_, from, to)| [from, to]) {
                read.extend(reader.named(bound));
            }
            read.insert(p.name.clone());
            written.insert(p.name.clone());
            read.extend(written.iter().cloned());
            (p.name.as_str(), read, written)
        })
        .collect();
    program
        .invariants
        .iter()
        .map(|claim| {
            let mut inside = reader.named(&claim.expr);
            let mut out: Vec<usize> = (0..procs.len()).collect();
            while let Some(k) = out.iter().position(|&p| !procs[p].2.is_disjoint(&inside)) {
                inside.extend(procs[out.remove(k)].1.iter().cloned());
            }
            (claim.name.as_str(), out.into_iter().map(|p| procs[p].0).collect())
        })
        .collect()
}

fn ties(body: &[Stmt]) -> bool {
    let mut found = false;
    walk(body, &mut |s| found |= matches!(s.kind, StmtKind::Send { .. } | StmtKind::Receive { .. } | StmtKind::Start { .. }));
    found
}

struct Reader {
    words: Words,
    /// What each item of Rust code mentions, by its name.
    items: BTreeMap<String, Words>,
    /// The same for the items without a name, which any code may use.
    nameless: Words,
}

/// The words in some code, also those in a string, which a macro may read as code.
fn pieces(tokens: &[Token]) -> impl Iterator<Item = &str> {
    tokens.iter().flat_map(|t| t.text.split(|c: char| !(c.is_alphanumeric() || c == '_')))
}

impl Reader {
    fn new(program: &Program) -> Self {
        let mut words: Words = program.shared.iter().map(|s| s.name.clone()).collect();
        words.extend(program.auxes.iter().map(|a| a.name.clone()));
        words.extend(program.procs.iter().map(|p| p.name.clone()));
        let (mut items, mut nameless) = (BTreeMap::<String, Words>::new(), Words::new());
        for item in &program.rust_items {
            let source = item.module_source.iter().flat_map(|s| s.split(|c: char| !(c.is_alphanumeric() || c == '_')));
            let mentioned = pieces(&item.body).chain(source).map(str::to_owned);
            match &item.name {
                Some(name) => items.entry(name.clone()).or_default().extend(mentioned),
                None => nameless.extend(mentioned),
            }
        }
        Reader { words, items, nameless }
    }

    /// The words that the code names, itself or in the items it uses.
    fn named(&self, tokens: &[Token]) -> Words {
        let mut seen = self.nameless.clone();
        seen.extend(pieces(tokens).map(str::to_owned));
        let mut left: Vec<String> = seen.iter().cloned().collect();
        while let Some(name) = left.pop() {
            for more in self.items.get(&name).into_iter().flatten() {
                if seen.insert(more.clone()) {
                    left.push(more.clone());
                }
            }
        }
        seen.retain(|name| self.words.contains(name));
        seen
    }

    /// What a process only reads, and what it may write.
    fn body(&self, body: &[Stmt]) -> (Words, Words) {
        let (mut read, mut written) = (Words::new(), Words::new());
        walk(body, &mut |s| {
            for tokens in s.tokens() {
                written.extend(self.named(tokens));
            }
            if let Some(op) = s.op() {
                if let Some(place) = op.place() {
                    let into = if matches!(op, Op::Load { .. }) { &mut read } else { &mut written };
                    into.insert(place.name.clone());
                }
            }
            if let StmtKind::Lock { lock, .. } = &s.kind {
                written.insert(lock.clone());
            }
        });
        (read, written)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stays(source: &str) -> Vec<(String, Vec<String>)> {
        let program = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap().for_build(crate::ast::Only::Model);
        apart(&program).into_iter().map(|(c, p)| (c.to_owned(), p.into_iter().map(str::to_owned).collect())).collect()
    }

    fn outside(body: &str) -> Vec<String> {
        let state = "shared x: u8 = 0;\nshared y: u8 = 0;\nshared z: u8 = 0;\nshared m: Mutex<u8> = 0;\naux seen: u8 = 0;\nfn twice(n: u8) -> u8 { n * 2 }\n";
        stays(&format!("{state}proc q {{ store x = 1; let k = load y; if k == 1 {{ store x = 2; }} }}\nproc p {{ {body} }}\ninvariant c: x < 3;\n")).remove(0).1
    }

    #[test]
    fn a_process_that_only_reads_what_is_inside_stays_outside() {
        for body in ["let a = load x; store z = a;", "load x until |v| v == 1; store z = 1;", "let a = load y; store z = twice(a);", "lock g = m { *g = 1; }"] {
            assert_eq!(outside(body), ["p"], "{body}");
        }
    }

    #[test]
    fn a_process_that_may_write_a_word_inside_is_inside() {
        for body in ["store x = 1;", "fetch x += 1;", "store y = 1;", "let a = swap y = 1;", "let a = cas y: 0 => 1;", "if load z == 1 { loop { store y = 1; break; } }"] {
            assert_eq!(outside(body), Vec::<String>::new(), "{body}");
        }
        // `y` is inside only since `r`, which writes `x`, takes the lock that `p` takes.
        let source = "shared x: u8 = 0;\nshared m: Mutex<u8> = 0;\nshared z: u8 = 0;\nproc r { lock g = m { store x = 1; } }\nproc p { lock g = m { *g = 1; } }\nproc q { store z = 1; }\ninvariant c: x < 3;\ninvariant d: r.done() || true;\n";
        assert_eq!(stays(source), [("c".into(), vec!["q".into()]), ("d".into(), vec!["q".to_owned()])]);
    }

    #[test]
    fn a_word_read_in_a_function_or_a_string_counts() {
        let source = "shared x: u8 = 0;\naux seen: u8 = 0;\nproc p { store x = 1; aux { seen += 1; } }\nproc q { store x = 2; aux { println!(\"{seen}\"); } }\ninvariant c: seen < 3;\n";
        assert_eq!(stays(source), [("c".into(), vec![])]);
    }
}
