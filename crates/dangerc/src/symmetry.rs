//! Finds indexed processes the checker may relabel. The analysis reads the generated step
//! functions, so it judges the code the checker runs. A set qualifies when no process in it can
//! learn its own index: the index variable only selects the process's own element of arrays that
//! nothing else touches, and `me` is unused. Then swapping two processes, with their elements and
//! the locks they hold, maps every step to a step.
//!
//! Predicates may tell the processes apart. The checker asks those about every relabeling, so they
//! only have to be named here. A `constraint` that can tell them apart rules the set out, because
//! it decides which states are searched.

use crate::ast::{Proc, Program, SharedKind, Tokens};
use crate::lexer::{lex, Kind, Token};
use crate::sema::{ProcInfo, Symbols};
use std::fmt::Write;

struct Set<'a> {
    proc: &'a Proc,
    info: &'a ProcInfo,
    index: &'a str,
    arrays: Vec<&'a str>,
}

/// The step function's own handling of the index and the process id, which the checker relabels.
const OWN_LINES: [&str; 2] = [
    "danger_rt::Pending::Send(to, message) => __deliver(__net, to, __me, message, __o),",
    "danger_rt::Pending::Unlock(lock) => __unlock(__g, lock, __me),",
];

fn step_tokens(text: &str, index: Option<&str>) -> Option<Vec<Token>> {
    let start = text.find("fn step_")?;
    let body = &text[start + text[start..].find('{')?..];
    let mut own: Vec<String> = OWN_LINES.iter().map(|line| line.to_string()).collect();
    if let Some(index) = index {
        own.push(format!(
            "let mut {index}: usize = std::mem::take(&mut L.{index});"
        ));
        own.push(format!("L.{index} = {index};"));
    }
    let kept: Vec<&str> = body
        .lines()
        .filter(|line| {
            !own.iter().any(|o| line.trim() == o) && !line.trim().starts_with("let me = Pid::<")
        })
        .collect();
    let tokens = lex(&kept.join("\n")).ok()?;
    let mut out = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        if tokens[at].is("log") && follows(&tokens, at + 1, &["!", "("]) {
            at = closing(&tokens, at + 2)? + 1;
        } else {
            out.push(tokens[at].clone());
            at += 1;
        }
    }
    Some(out)
}

fn follows(tokens: &[Token], at: usize, words: &[&str]) -> bool {
    words
        .iter()
        .enumerate()
        .all(|(k, word)| tokens.get(at + k).is_some_and(|t| t.is(word)))
}

fn precedes(tokens: &[Token], at: usize, words: &[&str]) -> bool {
    at >= words.len() && follows(tokens, at - words.len(), words)
}

fn closing(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0;
    for (at, token) in tokens.iter().enumerate().skip(open) {
        if ["(", "[", "{"].iter().any(|b| token.is(b)) {
            depth += 1;
        } else if [")", "]", "}"].iter().any(|b| token.is(b)) {
            depth -= 1;
            if depth == 0 {
                return Some(at);
            }
        }
    }
    None
}

/// `[i]`, `[i as usize]` or `[(i) as usize]` starting at `at`, with where the index stands.
fn own_element(tokens: &[Token], at: usize, index: &str) -> Option<usize> {
    let forms: [(&[&str], usize); 3] = [
        (&["[", index, "]"], 1),
        (&["[", index, "as", "usize", "]"], 1),
        (&["[", "(", index, ")", "as", "usize", "]"], 2),
    ];
    forms
        .iter()
        .find(|(form, _)| follows(tokens, at, form))
        .map(|(_, offset)| at + offset)
}

/// The arguments of `assert!` and its kin that are messages: they are printed, never stored.
fn messages(tokens: &[Token]) -> Vec<usize> {
    let mut found = Vec::new();
    for at in 0..tokens.len() {
        let known = ["assert", "assert_eq", "assert_ne", "panic", "unreachable"]
            .iter()
            .any(|m| tokens[at].is(m));
        if !known || !follows(tokens, at + 1, &["!", "("]) {
            continue;
        }
        let Some(end) = closing(tokens, at + 2) else {
            continue;
        };
        let mut depth = 0;
        for (k, token) in tokens.iter().enumerate().take(end).skip(at + 3) {
            if ["(", "[", "{"].iter().any(|b| token.is(b)) {
                depth += 1;
            } else if [")", "]", "}"].iter().any(|b| token.is(b)) {
                depth -= 1;
            } else if depth == 0 && token.kind == Kind::Literal {
                found.push(k);
            }
        }
    }
    found
}

fn set<'a>(
    program: &'a Program,
    infos: &'a [ProcInfo],
    steps: &[String],
    k: usize,
) -> Option<Set<'a>> {
    let proc = &program.procs[k];
    let (index, start, _) = proc.index.as_ref()?;
    if crate::lexer::render(start).trim() != "0" {
        return None;
    }
    let tokens = step_tokens(&steps[k], Some(index))?;
    let others: Vec<Vec<Token>> = steps
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != k)
        .map(|(_, text)| step_tokens(text, None))
        .collect::<Option<_>>()?;

    let shared = program
        .shared
        .iter()
        .filter(|s| !s.havoc && matches!(s.kind, SharedKind::AtomicArray { .. }))
        .map(|s| s.name.as_str());
    let indexable = |ty: &[Token]| ty.first().is_some_and(|t| t.is("[") || t.is("Vec"));
    let aux = program
        .auxes
        .iter()
        .filter(|a| indexable(&a.ty))
        .map(|a| a.name.as_str());
    let used = |name: &str| {
        (0..tokens.len())
            .filter(|&at| tokens[at].is(name))
            .collect::<Vec<_>>()
    };
    let arrays: Vec<&str> = shared
        .chain(aux)
        .filter(|name| {
            let at = used(name);
            at.iter()
                .any(|&at| own_element(&tokens, at + 1, index).is_some())
                && at.iter().all(|&at| {
                    own_element(&tokens, at + 1, index).is_some()
                        || (precedes(&tokens, at, &["let", "mut"])
                            && follows(
                                &tokens,
                                at + 1,
                                &[
                                    "=", "std", "::", "mem", "::", "take", "(", "&", "mut", "__g",
                                    ".", name, ")", ";",
                                ],
                            ))
                        || precedes(
                            &tokens,
                            at,
                            &[
                                "std", "::", "mem", "::", "take", "(", "&", "mut", "__g", ".",
                            ],
                        )
                        || (precedes(&tokens, at, &["__g", "."])
                            && follows(&tokens, at + 1, &["=", name, ";"]))
                        || precedes(&tokens, at, &["__g", ".", name, "="])
                })
                && others.iter().all(|step| step.iter().all(|t| !t.is(name)))
        })
        .collect();

    let printed = messages(&tokens);
    for (at, token) in tokens.iter().enumerate() {
        if token.kind == Kind::Literal {
            let names_it = [index.as_str(), "me", "__me", "L", "__g"]
                .iter()
                .any(|name| token.text.contains(&format!("{{{name}")));
            if names_it && !printed.contains(&at) {
                return None;
            }
        } else if token.is("me") || (token.is("L") && follows(&tokens, at + 1, &[".", index])) {
            return None;
        } else if token.is("__me") {
            let taken = precedes(&tokens, at, &["=", "Some", "("]);
            let unlocked = at >= 6
                && follows(&tokens, at - 6, &["__unlock", "(", "__g", ","])
                && tokens[at - 1].is(",");
            if !taken && !unlocked {
                return None;
            }
        } else if token.is(index) && !precedes(&tokens, at, &["."]) {
            let own = arrays.iter().any(|name| {
                (2..=3).any(|back| {
                    at >= back
                        && tokens[at - back].is(name)
                        && own_element(&tokens, at - back + 1, index) == Some(at)
                })
            });
            if !own {
                return None;
            }
        }
    }
    Some(Set {
        proc,
        info: &infos[k],
        index,
        arrays,
    })
}

/// The `Model` methods that let the checker relabel processes, or nothing.
pub fn code(
    program: &Program,
    symbols: &Symbols,
    infos: &[ProcInfo],
    constraints: &[Tokens],
    steps: &[String],
) -> String {
    let mailboxes =
        !symbols.message_types.is_empty() || program.procs.iter().any(|p| p.mailbox.is_some());
    // Both macros' arguments are taken to have no effect on the state, so neither may be redefined.
    let redefined = program.rust_items.iter().any(|item| {
        item.body.iter().any(|t| t.is("macro_rules"))
            && item
                .body
                .iter()
                .any(|t| t.text == "log" || t.text.starts_with("assert") || t.is("panic"))
    });
    // A pending unlock holds an element's number, which moving the process would leave behind.
    if redefined
        || mailboxes
        || !symbols.lock_arrays.is_empty()
        || symbols.weak_orderings()
        || !program.monitors.is_empty()
        || program.procs.iter().any(|p| p.dormant)
    {
        return String::new();
    }
    let sets: Vec<Set> = (0..program.procs.len())
        .filter_map(|k| set(program, infos, steps, k))
        .filter(|set| !constraints.iter().any(|c| tells_apart(c, set)))
        .collect();
    if sets.is_empty() {
        return String::new();
    }

    let mut out = String::from("    fn interchangeable(s: &State) -> Vec<std::ops::Range<usize>> {\n        let mut all = Vec::new();\n");
    for set in &sets {
        let n = &set.proc.name;
        let fits: String = set
            .arrays
            .iter()
            .map(|a| format!(" && s.g.{a}.len() >= pid::count_{n}()"))
            .collect();
        writeln!(out, "        if true{fits} {{ all.push(pid::base_{n}()..pid::base_{n}() + pid::count_{n}()); }}").unwrap();
    }
    out.push_str("        all\n    }\n\n    fn permute(s: &State, to: &[usize]) -> State {\n        let mut n = s.clone();\n");
    for set in &sets {
        let (n, i) = (&set.proc.name, set.index);
        writeln!(out, "        for k in 0..pid::count_{n}() {{\n            let t = to[pid::base_{n}() + k] - pid::base_{n}();\n            if t == k {{ continue; }}").unwrap();
        writeln!(
            out,
            "            n.{n}[t] = {n}Locals {{ {i}: s.{n}[t].{i}, ..s.{n}[k].clone() }};"
        )
        .unwrap();
        for a in &set.arrays {
            writeln!(out, "            n.g.{a}[t] = s.g.{a}[k].clone();").unwrap();
        }
        out.push_str("        }\n");
    }
    for name in symbols.mutexes.keys() {
        writeln!(
            out,
            "        n.g.{name}__owner = s.g.{name}__owner.map(|p| to[p]);"
        )
        .unwrap();
    }
    out.push_str("        n\n    }\n\n    fn process_key(s: &State, pid: usize) -> u64 {\n        use std::hash::{Hash, Hasher};\n        let mut h = danger_rt::check::key_hasher();\n");
    for set in &sets {
        let n = &set.proc.name;
        writeln!(out, "        if pid >= pid::base_{n}() && pid < pid::base_{n}() + pid::count_{n}() {{\n            let k = pid - pid::base_{n}();\n            let l = &s.{n}[k];\n            (l.pc, &l.__pending).hash(&mut h);").unwrap();
        for local in set.info.hoisted.iter().filter(|l| l.name != set.index) {
            writeln!(out, "            l.{}.hash(&mut h);", local.name).unwrap();
        }
        for a in &set.arrays {
            writeln!(out, "            s.g.{a}[k].hash(&mut h);").unwrap();
        }
        out.push_str("        }\n");
    }
    for name in symbols.mutexes.keys() {
        writeln!(
            out,
            "        (s.g.{name}__owner == Some(pid)).hash(&mut h);"
        )
        .unwrap();
    }
    out.push_str(
        "        h.finish()\n    }\n\n    fn tells_apart(predicate: &str) -> bool {\n        [",
    );
    let named = program
        .invariants
        .iter()
        .map(|i| (&i.name, i.expr.clone()))
        .chain(
            program
                .transitions
                .iter()
                .map(|t| (&t.name, t.expr.clone())),
        )
        .chain(program.refinements.iter().map(|r| {
            (
                &r.spec,
                r.fields.iter().flat_map(|(_, e)| e.clone()).collect(),
            )
        }));
    for (name, expr) in named {
        if sets.iter().any(|set| tells_apart(&expr, set)) {
            write!(out, "\"{name}\", ").unwrap();
        }
    }
    out.push_str("\"\"].contains(&predicate)\n    }\n\n");
    out
}

fn tells_apart(expr: &[Token], set: &Set) -> bool {
    expr.iter().any(|t| {
        t.text == set.proc.name
            || set.arrays.contains(&t.text.as_str())
            || (t.kind == Kind::Literal && t.text.contains('{'))
    })
}
