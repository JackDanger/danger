//! What the MIR explorer passes over, so that its pass proves nothing.
//!
//! A failure it reports is a real run. A pass is withheld in two cases:
//!
//! - It records a process's local together with the process's next operation. A claim that reads a
//!   local therefore never sees the state between the change and that operation.
//! - Coarse steps join `aux` code behind a `lock` region to the release, although another process may
//!   take the lock first. A toolchain that separates them says so in its report, as [`SEES`].

use std::path::{Path, PathBuf};

use crate::ast::{walk, Program, StmtKind};
use crate::backend::ExploreOutput;
use crate::lexer::{lex, Token};
use crate::moments;

/// What the explorer prints if it shows claims all that a process does between two operations.
const SEES: &str = "- claims see what a process does between its operations";

/// What the explorer prints if it runs every loss, repeat, order and `else` that a mailbox allows.
const DELIVERS: &str = "- messages arrive in every way that their mailboxes allow";

/// What the explorer prints if it tries every value of a `choose`.
const CHOOSES: &str = "- every value that a `choose` allows is tried";

fn says(output: &ExploreOutput, line: &str) -> bool {
    output.stdout.lines().any(|l| l.trim() == line)
}

/// Why a pass is withheld, how the explorer comes to miss it, and what to do instead.
pub(crate) struct Withheld {
    pub why: String,
    pub how: &'static str,
    pub next: String,
}

/// What a pass of `program` in `mode` does not cover, if anything. `package` holds the sources that
/// `text`, the program's own, may call into.
pub(crate) fn withheld(output: &ExploreOutput, program: &Program, text: &str, is_spec: bool, mode: &str, package: &[PathBuf]) -> Option<Withheld> {
    let roots = roots(text);
    let alone = roots.is_empty() && crate::cargo::models::reason(program).is_none();
    let instead = |otherwise: String| if alone { "check again with --explorer local".to_owned() } else { otherwise };
    let picks = if is_spec && !program.specs.is_empty() {
        Some("a `spec` picks one of the actions that are enabled".to_owned())
    } else {
        lex(text).ok().filter(|t| chooses(t)).map(|_| "the model has a `choose`".to_owned())
    };
    if let Some(what) = picks.or_else(|| source_with(&roots, package, chooses).map(|file| format!("{file} has a `choose`"))).filter(|_| !says(output, CHOOSES)) {
        return Some(Withheld {
            why: format!("{what}, and the installed explorer always picks the same one"),
            how: "The local checker tries every value.",
            next: instead("put the choice in a model of its own, and check that with --explorer local".to_owned()),
        });
    }
    let sees = says(output, SEES);
    if let Some((process, local)) = moments::locals_in_claims(program).into_iter().find(|(p, l)| !sees || !is_followed(program, text, p, l)) {
        return Some(Withheld {
            why: format!("a claim reads `{local}` of `{process}`, and this explorer does not see every value it takes"),
            how: if sees {
                "The MIR explorer follows a local that one `let` at the top of the process declares and plain assignments change."
            } else {
                "The installed MIR explorer records a local only with the process's next operation, so it misses the state before that operation."
            },
            next: instead(format!("keep `{local}` in `aux` state, and let the claim read that")),
        });
    }
    if let Some(what) = kind_network(program).filter(|_| !says(output, DELIVERS)) {
        return Some(Withheld {
            why: format!("{what}, and the installed explorer delivers every message once, in the order of the sends"),
            how: "The local checker runs every order that the senders allow, every loss and repeat, and each `else`.",
            next: instead("put the processes that send in a model of their own, and check that with --explorer local".to_owned()),
        });
    }
    if mode == "fine" || sees {
        return None;
    }
    if let Some(place) = lock_in_rust(program).or_else(|| lock_outside(&roots, package)) {
        return Some(Withheld {
            why: format!("another process can run between the operations of {place}, and this toolchain does not show it"),
            how: "The installed MIR explorer runs a lock that Rust code takes in one step with the code around it.",
            next: "check again with --fine".to_owned(),
        });
    }
    if program.auxes.is_empty() && program.monitors.is_empty() {
        return None;
    }
    let place = moments::shown_between_steps(program).or_else(|| region_in_rust(program)).or_else(|| region_outside(&roots, package))?;
    Some(Withheld {
        why: format!("another process can see what `aux` code does {place}, and this toolchain does not show it"),
        how: "The installed MIR explorer runs that code in one step with the operation beside it, although another process may run in between.",
        next: instead("check again with --fine".to_owned()),
    })
}

/// Whether only one `let` at the top of the process and plain assignments give the local its values.
/// The parser gives a `let` that shadows another a name of its own, so the text counts those.
fn is_followed(program: &Program, text: &str, process: &str, local: &str) -> bool {
    let Ok(written) = lex(text) else { return false };
    let Some(p) = program.procs.iter().find(|p| p.name == process) else { return false };
    let declares = |kind: &StmtKind| matches!(kind, StmtKind::Let { name, .. } | StmtKind::For { var: name, .. } if name == local);
    let (mut declared, mut plain) = (0, true);
    let has_traits = program.rust_items.iter().any(|i| i.keyword == "trait");
    walk(&p.body, &mut |s| {
        declared += usize::from(declares(&s.kind));
        for tokens in s.tokens() {
            plain &= !tokens.iter().any(|t| t.is("ref"));
            plain &= !tokens.windows(2).any(|w| w[0].is("mut") && w[1].is(local) || w[0].is("}") && w[1].is("=") || has_traits && w[0].is(local) && w[1].is("."));
        }
    });
    let at_top = |p: &&crate::ast::Proc| p.body.iter().any(|s| matches!(s.kind, StmtKind::Let { .. }) && declares(&s.kind));
    let changing = written.windows(2).filter(|w| (w[0].is("mut") || w[0].is("var")) && w[1].is(local)).count();
    declared == 1 && plain && at_top(&p) && changing <= program.procs.iter().filter(at_top).count()
}

/// What a mailbox may do in the model that a queue of all sends never does.
fn kind_network(program: &Program) -> Option<String> {
    let program = program.for_model();
    let boxes: Vec<_> = program.procs.iter().filter_map(|p| Some((p, p.mailbox.as_ref()?))).collect();
    for (p, mailbox) in &boxes {
        let kinds = [("unordered", mailbox.unordered), ("lossy", mailbox.lossy), ("duplicating", mailbox.duplicating)];
        if let Some((kind, _)) = kinds.iter().find(|(_, is)| *is) {
            return Some(format!("the mailbox of `{}` is `{kind}`", p.name));
        }
        let mut waits = false;
        walk(&p.body, &mut |s| waits |= matches!(&s.kind, StmtKind::Receive { timeout: Some(_), .. }));
        if waits {
            return Some(format!("a `receive` of `{}` has an `else` arm, which may run at any time", p.name));
        }
    }
    let in_rust = |one: &str, two: &str| program.rust_items.iter().any(|i| i.body.windows(2).any(|w| w[0].is(one) && w[1].is(two)));
    if !boxes.is_empty() && (in_rust("send", "to") || in_rust("receive", "{")) {
        return Some("a function sends or receives messages".to_owned());
    }
    boxes.iter().find(|(to, _)| {
        let mut senders = 0;
        for from in &program.procs {
            let mut sends = false;
            walk(&from.body, &mut |s| {
                if let StmtKind::Send { target, .. } = &s.kind {
                    let named = target.first().filter(|t| program.procs.iter().any(|p| t.is(&p.name)));
                    sends |= named.is_none_or(|t| t.is(&to.name));
                }
            });
            senders += usize::from(sends) * if from.index.is_some() { 2 } else { 1 };
        }
        senders > 1
    }).map(|(to, _)| format!("more than one process may send to `{}`", to.name))
}

const LOCKS: &[&str] = &["Mutex", "MutexGuard", "RwLock", "RwLockReadGuard", "RwLockWriteGuard", "Condvar", "ReentrantLock"];

/// Whether Rust code takes a lock, by the names in it.
fn locks(tokens: &[Token]) -> bool {
    let called = |k: usize| k > 0 && tokens[k - 1].is(".") && (tokens[k].is("lock") || tokens[k].is("try_lock"));
    tokens.iter().enumerate().any(|(k, t)| LOCKS.iter().any(|l| t.is(l)) || called(k))
}

/// A lock that Rust code of the program itself takes.
fn lock_in_rust(program: &Program) -> Option<String> {
    let items = program.rust_items.iter().filter(|i| i.keyword != "use");
    if let Some(item) = items.clone().find(|i| locks(&i.body)) {
        return Some(item.name.as_ref().map_or("a lock in Rust code".to_owned(), |name| format!("a lock in `{} {name}`", item.keyword)));
    }
    let mut line = None;
    for p in &program.procs {
        walk(&p.body, &mut |s| {
            if line.is_none() && s.tokens().into_iter().any(|t| locks(t)) {
                line = Some(s.line);
            }
        });
    }
    line.map(|line| format!("the lock at line {line}"))
}

/// A `lock` region in a function, whose place in a process is not known.
fn region_in_rust(program: &Program) -> Option<String> {
    let item = program.rust_items.iter().find(|i| i.keyword == "fn" && !i.inlined && i.body.iter().any(|t| t.is("lock")))?;
    Some(format!("behind a release of a lock in `fn {}`", item.name.as_deref().unwrap_or("_")))
}

/// The crates and modules outside the file that its paths start from.
fn roots(text: &str) -> Vec<String> {
    const KNOWN: &[&str] = &["std", "core", "alloc", "self", "bool", "char", "str"];
    let Ok(tokens) = lex(text) else { return Vec::new() };
    let number = |t: &str| t.strip_prefix(['u', 'i', 'f']).is_some_and(|n| n == "size" || n.parse::<u8>().is_ok());
    let starts = |k: usize| k == 0 || !tokens[k - 1].is("::");
    let mut inner = vec![];
    for w in tokens.windows(2).filter(|w| w[0].is("mod")) {
        inner.push(w[1].text.clone());
    }
    let mut found: Vec<String> = Vec::new();
    for (k, t) in tokens.iter().enumerate() {
        let path = tokens.get(k + 1).is_some_and(|n| n.is("::")) && t.is_ident() && starts(k);
        let own = KNOWN.contains(&t.text.as_str()) || number(&t.text) || !t.text.starts_with(char::is_lowercase) || inner.contains(&t.text);
        if path && !own && !found.contains(&t.text) {
            found.push(t.text.clone());
        }
    }
    found
}

/// A source of the package that `holds` something, if the program calls into the package.
fn source_with(roots: &[String], package: &[PathBuf], holds: fn(&[Token]) -> bool) -> Option<String> {
    let may_hold = |path: &Path| std::fs::read_to_string(path).map_or(true, |text| lex(&text).map_or(true, |tokens| holds(&tokens)));
    let file = package.iter().find(|p| may_hold(p)).filter(|_| !roots.is_empty())?;
    Some(file.display().to_string())
}

/// Whether the text has Danger's `choose`, as a call, a block or an import. A method, and a
/// function that the file defines, are others of that name.
fn chooses(tokens: &[Token]) -> bool {
    let before = |k: usize, back: usize| k.checked_sub(back).map_or("", |at| tokens[at].text.as_str());
    let named = |k: usize| tokens[k].is("choose") && !["fn", "."].contains(&before(k, 1));
    let dangers = |k: usize| before(k, 1) == "::" && before(k, 2) == "danger";
    let defined = tokens.windows(2).any(|w| w[0].is("fn") && w[1].is("choose"));
    let imports = tokens.windows(3).any(|w| w[0].is("danger") && w[1].is("::") && (w[2].is("{") || w[2].is("*")));
    let runs = |k: usize| before(k, 1) != "::" && tokens.get(k + 1).is_some_and(|n| n.is("(") || n.is("{"));
    (0..tokens.len()).any(|k| named(k) && (dangers(k) || imports || !defined && runs(k)))
}

/// A lock that a call out of the file may take. What a dependency does is not known.
fn lock_outside(roots: &[String], package: &[PathBuf]) -> Option<String> {
    let other = roots.iter().find(|r| *r != "crate" && *r != "super").map(|r| format!("a lock in `{r}`, if it has one,"));
    other.or_else(|| source_with(roots, package, locks).map(|file| format!("a lock in {file}")))
}

/// A `lock` region that a call out of the file may enter.
fn region_outside(roots: &[String], package: &[PathBuf]) -> Option<String> {
    source_with(roots, package, |tokens| tokens.iter().any(|t| t.is("lock"))).map(|file| format!("behind a release of a lock in {file}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn asked(source: &str, mode: &str, said: &str) -> Option<String> {
        let program = crate::parser::parse(lex(source).unwrap()).unwrap();
        let output = ExploreOutput { exit_code: 0, stdout: said.to_owned(), stderr: String::new(), report: None };
        withheld(&output, &program, source, false, mode, &[]).map(|w| format!("{}; {}", w.why, w.next))
    }

    const LOCKED: &str = "shared m: Mutex<u8> = 0;\naux flag: bool = false;\n";

    #[test]
    fn code_behind_a_release_that_nobody_can_tell_from_it_keeps_the_pass() {
        for body in [
            "proc p { lock v = m { aux { flag = true; } } }",
            "proc p { let mut n: u8 = 0; lock v = m { n = *v; } n = 1; }",
            "proc p { lock v = m { aux { flag = true; } aux { flag = false; } } lock v = m { } }",
        ] {
            assert_eq!(asked(&format!("{LOCKED}{body}\ninvariant c: true;\n"), "coarse", ""), None, "{body}");
        }
    }

    #[test]
    fn aux_code_behind_a_release_needs_a_toolchain_that_separates_it() {
        let source = format!("{LOCKED}proc p {{ lock v = m {{ aux {{ flag = true; }} }} aux {{ flag = false; }} }}\ninvariant c: true;\n");
        let why = asked(&source, "coarse", "explored 3 states\n").unwrap();
        assert!(why.contains("the release of `lock v = m` at line 3") && why.ends_with("check again with --explorer local"), "{why}");
        assert_eq!(asked(&source, "fine", ""), None);
        assert_eq!(asked(&source, "coarse", &format!("explored 3 states\n  {SEES}\n")), None);
        assert!(asked(&source, "coarse", &format!("it says {SEES}, or not\n")).is_some());
        let caught = asked(&format!("#![panic(unwind)]\n{source}"), "coarse", "").unwrap();
        assert!(caught.ends_with("check again with --fine"), "{caught}");
    }

    #[test]
    fn aux_code_before_the_first_operation_is_a_moment_too() {
        let program = |first: &str| format!("aux flag: bool = false;\nshared x: u8 = 0;\nproc p {{ {first} store x = 1; aux {{ flag = false; }} }}\ninvariant c: !flag;\n");
        for first in ["aux { flag = true; }", "let n: u8 = 1; if n == 1 { aux { flag = true; } }"] {
            let why = asked(&program(first), "coarse", "").unwrap();
            assert!(why.contains("before the first operation of `p`"), "{why}");
            assert_eq!(asked(&program(first), "fine", ""), None);
            assert_eq!(asked(&program(first), "coarse", &format!("  {SEES}\n")), None);
        }
        assert_eq!(asked(&program("store x = 2; aux { flag = true; }"), "coarse", ""), None);
    }

    #[test]
    fn a_lock_that_rust_code_takes_hides_what_runs_around_it() {
        let program = |rust: &str, call: &str| format!("aux flag: bool = false;\nshared x: u8 = 0;\n{rust}\nproc p {{ store x = 1; {call} aux {{ flag = true; }} }}\ninvariant c: true;\n");
        for (rust, call, said) in [
            ("static M: std::sync::Mutex<u8> = std::sync::Mutex::new(0);\nfn put() { *M.lock().unwrap() = 1; }", "put();", "static M"),
            ("", "crate::gate::m().lock().unwrap();", "line 4"),
            ("", "other::put(1);", "`other`"),
        ] {
            let why = asked(&program(rust, call), "coarse", "").unwrap_or_else(|| panic!("{rust}{call}"));
            assert!(why.contains(said), "{why}");
            assert_eq!(asked(&program(rust, call), "fine", ""), None);
            assert_eq!(asked(&program(rust, call), "coarse", &format!("  {SEES}\n")), None);
        }
        assert_eq!(asked(&program("use std::sync::Mutex;\nfn put() -> u8 { u8::MAX }", "put();"), "coarse", ""), None);
        let plain = "static M: std::sync::Mutex<u8> = std::sync::Mutex::new(0);\nshared x: u8 = 0;\nproc p { *M.lock().unwrap() = 1; store x = 1; }\ninvariant c: true;\n";
        assert!(asked(plain, "coarse", "").is_some_and(|why| why.ends_with("check again with --fine")));
    }

    #[test]
    fn a_claim_that_reads_a_local_needs_a_toolchain_that_follows_it() {
        let program = |claim: &str| format!("aux g: u8 = 0;\nshared x: u8 = 0;\nproc p[i in 0..2] {{ let a: u8 = 3; store x = 1; }}\n{claim}\n");
        for claim in ["invariant c: p[0].a != 2;", "invariant c: forall q in p { q.a != 2 || x == 0 };", "invariant c: true;\nlemma l: p[1].a < 9;"] {
            for mode in ["coarse", "fine"] {
                let why = asked(&program(claim), mode, "").unwrap_or_else(|| panic!("{claim}"));
                assert!(why.contains("reads `a` of `p`"), "{why}");
                assert_eq!(asked(&program(claim), mode, SEES), None, "{claim}");
            }
        }
        for claim in ["invariant c: x < 2;", "invariant c: !p[0].done() || x == 1;", "invariant c: g == 0;"] {
            assert_eq!(asked(&program(claim), "coarse", ""), None, "{claim}");
        }
    }

    #[test]
    fn a_choice_needs_a_toolchain_that_tries_every_value() {
        let program = |body: &str| format!("shared x: u8 = 0;\nproc p {{ {body} }}\ninvariant c: x != 2;\n");
        for body in ["let k: u8 = choose(0..3); store x = k;", "choose { one => { store x = 1; } two => { store x = 2; } }"] {
            for mode in ["coarse", "fine"] {
                let told = asked(&program(body), mode, SEES).unwrap_or_else(|| panic!("{body}"));
                assert!(told.contains("the model has a `choose`") && told.contains("--explorer local"), "{told}");
                assert_eq!(asked(&program(body), mode, &format!("{SEES}\n{CHOOSES}")), None, "{body}");
            }
        }
        let own = format!("fn choose(n: u8) -> u8 {{ n }}\n{}", program("let k: u8 = choose(1); store x = k;"));
        assert_eq!(asked(&own, "fine", ""), None);
        for (rust, chose) in [
            ("fn f() -> u8 { std::danger::choose(0..3) }", true),
            ("use std::danger::choose as any; fn f() -> u8 { any(0..3) }", true),
            ("use std::danger::{choose, spawn};", true),
            ("fn choose() {} fn f() -> u8 { std::danger::choose(0..3) }", true),
            ("fn f(s: &S) { s.choose(3); other::choose(3); }", false),
            ("fn choose(n: u8) {} fn f() { choose(3) }", false),
        ] {
            assert_eq!(chooses(&lex(rust).unwrap()), chose, "{rust}");
        }
    }

    #[test]
    fn a_network_that_may_reorder_lose_or_repeat_is_never_passed() {
        let program = |kinds: &str, receiver: &str, more: &str| {
            format!("#[derive(Clone, Copy)]\nenum Msg {{ A, B }}\nproc r mailbox<Msg>{kinds} {{ {receiver} }}\nproc s {{ send to r: Msg::A; send to r: Msg::B; }}\n{more}\n")
        };
        let takes = "receive { Msg::A => {} Msg::B => {} }";
        for (source, why) in [
            (program("(unordered)", takes, ""), "`unordered`"),
            (program("(lossy)", takes, ""), "`lossy`"),
            (program("(duplicating)", takes, ""), "`duplicating`"),
            (program("", "receive { _ => {} else => {} }", ""), "`else` arm"),
            (program("", takes, "proc t { send to r: Msg::B; }"), "more than one process may send to `r`"),
            (program("", takes, "proc t[i in 0..2] { send to r: Msg::B; }"), "more than one process may send to `r`"),
            (program("", "receive { _ => { send to r: Msg::A; } }", ""), "more than one process may send to `r`"),
            (program("", takes, "fn tell() { send to r: Msg::A; }\nproc t { tell(); }"), "a function sends"),
        ] {
            for (mode, said) in [("coarse", ""), ("fine", ""), ("coarse", SEES), ("fine", SEES)] {
                let told = asked(&source, mode, said).unwrap_or_else(|| panic!("{source}"));
                assert!(told.contains(why) && told.contains("--explorer local"), "{told}");
            }
            assert_eq!(asked(&source, "coarse", &format!("{SEES}\n{DELIVERS}\n")), None, "{source}");
        }
        for more in ["", "proc t mailbox<Msg> { send to t: Msg::A; receive { _ => {} } }"] {
            assert_eq!(asked(&program("", takes, more), "coarse", ""), None, "{more}");
        }
    }

    #[test]
    fn a_local_that_changes_out_of_sight_is_never_passed() {
        let program = |items: &str, body: &str| format!("shared x: u8 = 0;\n{items}\nproc p {{ {body} store x = 1; }}\ninvariant c: p[0].a != 2;\n");
        for (items, body) in [
            ("fn set(n: &mut u8) { *n = 2; }", "let mut a: u8 = 1; set(&mut a);"),
            ("", "let mut a: u8 = 1; { let r = &mut a; *r = 2; }"),
            ("", "let mut a: u8 = 1; { let mut a: u8 = 2; a = 3; store x = a; }"),
            ("", "for a in 0..3 { store x = 2; }"),
            ("struct S { n: u8 }", "let mut a: u8 = 1; S { n: a } = S { n: 2 };"),
            ("trait Bump { fn bump(&mut self); }\nimpl Bump for u8 { fn bump(&mut self) { *self = 2; } }", "let mut a: u8 = 1; a.bump();"),
        ] {
            assert!(asked(&program(items, body), "fine", SEES).is_some(), "{body}");
        }
        assert_eq!(asked(&program("", "let mut a: u8 = 1; a = 3; if x == 0 { a += 1; }"), "fine", SEES), None);
    }
}
