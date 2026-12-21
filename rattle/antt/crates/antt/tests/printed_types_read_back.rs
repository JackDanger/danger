// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt prints reads back to the term that was printed.
//!
//! For a reader of the surface language antt leaves an implicit argument or a level group out of a printed term where printed
//! arguments determine it. This is the test of those rules. The declared type of every admitted definition of a text is printed
//! twice: by the rules, and with every implicit argument and level written. Each print is pasted at the end of the text as the
//! type of a check whose body is the definition's name:
//!
//! ```text
//! rb·r7 {ℓ} : <the type as printed>
//! rb·r7 = <the name>
//! ```
//!
//! (The kernel's Π has no implicit binders, so a type printed by this rule has none. Where the definition's telescope begins with implicit
//! positions the body is `λ v0 v1. <the name> {A = v0} {B = v1}`.)
//!
//! The kernel admits such a check only if the pasted text elaborates to a type that is convertible with the declared one. **Wherever
//! the check with every implicit argument written is admitted, the rule's must be.** So what the rule leaves out of a declared type is
//! found again, and found to be what it was. A third print is held to the same where it differs from both: the one for a term that
//! failed its check, which is the second with the operators kept of which nothing is left out.
//!
//! What it does not reach: a term over the variables of a context (a goal, a hypothesis, the terms of a message), and a fault that
//! both prints share, such as a wrong name in `{x = t}`: a print that does not read back with every implicit argument written either
//! (a private name of another module, a form that is no surface syntax) is counted and passed over. So that this cannot come to
//! hold nothing, each tree has a floor under how many of its checks put the rule to the test.
//!
//! **A signature.** `antt type` prints a definition's declared type with its signature's braces, `(n : ℕ) → {m : ℕ} → …` (`Checked::type_of`).
//! The second test pastes that text as the signature of a definition whose body is the definition itself, with every position of
//! its telescope bound and handed on, so that nothing is left to be found again and the pasted type must be the definition's own. Wherever the same
//! type with every binder explicit reads back, the signature must, and must give the new definition the same implicit positions under the same
//! names, but for a prime on one that would hide another. It does not reach a field's projection function `R.f`, which is no
//! definition's row.
//!
//! Over `lib`, the accept fixtures and two of the ports: some 12,700 checks that put the rule to the test, in under a minute. The third
//! port, seplogic, takes six minutes for 2,700 more, and is the ignored test. ANTT_ORACLE_JOBS (default 8) is how many texts are at
//! work at a time.

use antt_elab::ast::ImplicitBinder;
use antt_elab::elab::KernelRef;
use antt_elab::session::{Cache, CheckOptions, Checked, Status, check_file_with, check_path};
use antt_terms::StackBudget;
use antt_text::copy::Copier;
use antt_text::show::{NameWriter, Syntax, layout_as};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;

/// The trees, each with whether its texts are modules of a library, and how many of its checks must at least put the rule to the
/// test.
const TREES: [(&str, bool, usize); 4] = [
    ("lib/src", true, 1_800),
    ("fixtures/surface/accept", false, 200),
    ("port/cubical/src", true, 900),
    ("port/collections/src", true, 620),
];

#[derive(Default)]
struct Tally {
    texts: usize,
    definitions: usize,
    /// the two prints differ
    differ: usize,
    /// and the one with every implicit argument written reads back
    tested: usize,
    /// of the others: by the kind of the refusal, how many
    passed_over: std::collections::BTreeMap<String, usize>,
    failures: Vec<String>,
}

impl Tally {
    fn add(&mut self, other: Tally) {
        self.texts += other.texts;
        self.definitions += other.definitions;
        self.differ += other.differ;
        self.tested += other.tested;
        for (why, n) in other.passed_over {
            *self.passed_over.entry(why).or_default() += n;
        }
        self.failures.extend(other.failures);
    }
}

/// The row of the checked text's own `name`. An imported module may have a private item of the same name: its rows come first.
fn own_row<'c>(c: &'c Checked, name: &str) -> Option<&'c antt_elab::elab::Global> {
    let named = c.table.rows().filter(|(_, row)| row.name == name);
    named.last().map(|(_, row)| row)
}

/// Of each admitted definition of the text, and of each axiom: a term that is the definition and fits its type as printed, its level parameters as a
/// signature writes them, and its declared type by the rule, with every implicit argument written, and so with whole operators kept.
fn printed_types(c: &Checked, stack: StackBudget) -> Vec<[String; 5]> {
    let write = Some(antt_elab::names::written as NameWriter);
    let ts = c.globals.terms();
    let admitted =
        (c.decls.iter()).filter(|d| matches!(d.status, Status::Admitted | Status::Axiom));
    admitted
        .filter_map(|decl| {
            let row = own_row(c, &decl.name)?;
            let (KernelRef::Def(d) | KernelRef::Sealed(d)) = row.kernel else {
                return None;
            };
            let def = c.globals.def(d)?;
            // (of a sealed constant, the type as declared: `Checked::type_of`)
            let declared = match (&def.body, ts.get(def.ty)) {
                (antt_terms::globals::DefBody::Sealed, antt_terms::syntax::Tm::SubTy(a, _, _)) => a,
                _ => def.ty,
            };
            let copier = Copier::of(&c.globals, stack)
                .writing_names(antt_elab::names::written)
                .at_home(c.table.home.clone())
                .knowing_implicits(c.table.telescopes(&c.globals, |_| ()))
                .with_level_names(def.level_names.to_vec());
            let term = copier.term(&[], declared).with_numerals_written_out();
            let levels = match def.level_names.is_empty() {
                true => String::new(),
                false => format!(" {}", braces(&def.level_names.join(" "))),
            };
            let [rule, full, kept] = [
                &term,
                &term.with_every_implicit_written(),
                &term.in_full_with_whole_operators_kept(),
            ]
            .map(|term| layout_as(Syntax::Surface, term, write, write));
            let name = format!(
                "{}{}",
                antt_elab::names::written(&decl.name),
                given(&levels)
            );
            let leading: Vec<_> = row.telescope.iter().map_while(Option::as_ref).collect();
            let body = match leading.is_empty() {
                true => name,
                false => {
                    let binders: Vec<String> =
                        (0..leading.len()).map(|k| format!("v{k}")).collect();
                    let given = (leading.iter().enumerate())
                        .map(|(k, x)| format!(" {}", x.given(format!("v{k}"))));
                    format!(
                        "λ {}. {name}{}",
                        binders.join(" "),
                        given.collect::<String>()
                    )
                }
            };
            Some([body, levels, rule, full, kept])
        })
        .collect()
}

/// `{inside}`, with a space between a brace and a `-` or a `!`: `{-` opens a comment and `{!` a probe, `-}` and `!}` close
/// them, and a level or a parameter may be named `-ℓ` or `A!` (antt-elab's own `names::braces`, which is not public).
fn braces(inside: &str) -> String {
    let open = if inside.starts_with(['-', '!']) {
        "{ "
    } else {
        "{"
    };
    let close = if inside.ends_with(['-', '!']) {
        " }"
    } else {
        "}"
    };
    format!("{open}{inside}{close}")
}

/// The level parameters of a signature, as they are given to a name: antt does not infer a level that has a bound.
fn given(levels: &str) -> String {
    let names = levels.trim_matches([' ', '{', '}']).split(' ');
    match levels.is_empty() {
        true => String::new(),
        false => format!(" {}", braces(&Vec::from_iter(names).join(", "))),
    }
}

/// One text, which `check` elaborates.
fn one_text(shown: &str, text: &str, stack: StackBudget, check: &dyn Fn(&str) -> Checked) -> Tally {
    let mut tally = Tally {
        texts: 1,
        ..Tally::default()
    };
    let base = check(text);
    tally.failures.extend(internal::in_checked(shown, &base));
    if base.stopped.is_some() {
        return tally;
    }
    let types = printed_types(&base, stack);
    tally.definitions = types.len();
    drop(base);
    // (only where the two prints differ is there anything to test)
    let differ: Vec<&[String; 5]> = types.iter().filter(|t| t[2] != t[3]).collect();
    tally.differ = differ.len();
    // the checks that are still in the text: a print that is no surface syntax stops the whole text, and is taken out
    let third = |k: usize| differ[k][4] != differ[k][2] && differ[k][4] != differ[k][3];
    let mut pasted: Vec<(usize, char)> = (0..differ.len())
        .flat_map(|k| [(k, 'r'), (k, 'w'), (k, 'k')])
        .filter(|&(k, which)| which != 'k' || third(k))
        .collect();
    let again = loop {
        let (mut with_checks, mut at) = (format!("{text}\n"), Vec::new());
        for &(k, which) in &pasted {
            let [name, levels, rule, full, kept] = differ[k];
            let ty = match which {
                'r' => rule,
                'w' => full,
                _ => kept,
            };
            let from = with_checks.len();
            with_checks.push_str(&format!(
                "\nrb·{which}{k}{levels} : {ty}\nrb·{which}{k} = {name}\n"
            ));
            at.push(from..with_checks.len());
        }
        let again = check(&with_checks);
        let Some(stopped) = &again.stopped else {
            break again;
        };
        let place = stopped.span.start as usize;
        let Some(culprit) = at.iter().position(|at| at.contains(&place)) else {
            let said = stopped.message.finding();
            tally.failures.push(format!(
                "{shown}: with the checks pasted the text stops outside them: {said}"
            ));
            return tally;
        };
        pasted.remove(culprit);
    };
    let reads_back = |k: usize, which: char| {
        let name = format!("rb·{which}{k}");
        (again.decls.iter()).any(|d| d.name == name && d.status == Status::Admitted)
    };
    for (k, [name, _, rule, full, kept]) in differ.iter().enumerate() {
        if !reads_back(k, 'w') {
            let why = (again.decls.iter().find(|d| d.name == format!("rb·w{k}")))
                .and_then(|d| d.errors.first())
                .map_or("no surface syntax".to_string(), |e| format!("{:?}", e.kind));
            *tally.passed_over.entry(why).or_default() += 1;
            continue;
        }
        tally.tested += 1;
        if !reads_back(k, 'r') {
            let why = (again.decls.iter().find(|d| d.name == format!("rb·r{k}")))
                .and_then(|d| d.errors.first())
                .map_or("it is no surface syntax".to_string(), |e| {
                    e.message.finding()
                });
            tally.failures.push(format!(
                "{shown}: the type of `{name}` reads back with every implicit argument written, and not as the rule prints it:\n    the rule: {rule}\n    written:  {full}\n    {why}"
            ));
        }
        if third(k) && !reads_back(k, 'k') {
            let why = (again.decls.iter().find(|d| d.name == format!("rb·k{k}")))
                .and_then(|d| d.errors.first())
                .map_or("it is no surface syntax".to_string(), |e| {
                    e.message.finding()
                });
            tally.failures.push(format!(
                "{shown}: the type of `{name}` reads back with every implicit argument written and operators prefix, and not with whole operators kept:\n    kept:    {kept}\n    written: {full}\n    {why}"
            ));
        }
    }
    tally
}

/// Which of the leading Πs of a definition's declared type bind a proof `[φ]`, counted from 0.
fn proof_positions(c: &Checked, item: KernelRef) -> Vec<usize> {
    use antt_terms::syntax::Tm;
    let (KernelRef::Def(d) | KernelRef::Sealed(d)) = item else {
        return Vec::new();
    };
    let (ts, Some(def)) = (c.globals.terms(), c.globals.def(d)) else {
        return Vec::new();
    };
    let mut ty = match (&def.body, ts.get(def.ty)) {
        (antt_terms::globals::DefBody::Sealed, Tm::SubTy(a, _, _)) => a,
        _ => def.ty,
    };
    let (mut proofs, mut k) = (Vec::new(), 0);
    while let Tm::Pi(_, domain, codomain) = ts.get(ty) {
        if matches!(ts.get(domain), Tm::PrfType(_)) {
            proofs.push(k);
        }
        (ty, k) = (codomain, k + 1);
    }
    proofs
}

/// A definition with an implicit position, and what is pasted for it.
struct Signature {
    /// as a text writes it
    name: String,
    /// its level parameters, as a signature writes them
    levels: String,
    /// `Checked::type_of`'s text. `telescope` has its names: the second of two positions of one name may have a prime.
    signature: String,
    telescope: std::sync::Arc<[Option<ImplicitBinder>]>,
    /// the definition with every position of its telescope bound and handed on, an implicit one by its name, so that nothing is left to be found:
    /// `λ {A = p0} p1 {b = p2}. f {A = p0} p1 {b = p2}`. A proof `[φ]` is neither bound nor handed on: the surface language never writes one.
    handed_on: String,
    /// the control: the type with every binder explicit, and a term that fits it
    explicit: String,
    fits_it: String,
}

/// One text, which `check` elaborates: the signatures of its admitted definitions that have an implicit position.
fn signatures_of_one_text(
    shown: &str,
    text: &str,
    stack: StackBudget,
    check: &dyn Fn(&str) -> Checked,
) -> Tally {
    let mut tally = Tally {
        texts: 1,
        ..Tally::default()
    };
    let base = check(text);
    if base.stopped.is_some() {
        return tally;
    }
    // (the definitions in `printed_types`' order, which passes over the same ones)
    let admitted =
        (base.decls.iter()).filter(|d| matches!(d.status, Status::Admitted | Status::Axiom));
    let names: Vec<&str> = admitted
        .filter(|decl| {
            own_row(&base, &decl.name).is_some_and(|row| {
                let (KernelRef::Def(d) | KernelRef::Sealed(d)) = row.kernel else {
                    return false;
                };
                base.globals.def(d).is_some()
            })
        })
        .map(|decl| decl.name.as_str())
        .collect();
    let types = printed_types(&base, stack);
    assert_eq!(names.len(), types.len(), "{shown}");
    let signatures: Vec<Signature> = (names.iter().zip(&types))
        .filter_map(|(name, [fits_it, levels, explicit, ..])| {
            let row = own_row(&base, name)?;
            let (telescope, proofs) = (row.telescope.clone(), proof_positions(&base, row.kernel));
            if telescope.iter().all(Option::is_none) {
                return None;
            }
            let name = antt_elab::names::written(name).into_owned();
            let places = |telescope: &[Option<ImplicitBinder>]| {
                let places = (telescope.iter().enumerate())
                    .filter(|(k, _)| !proofs.contains(k))
                    .map(|(k, x)| match x {
                        Some(x) => x.given(format!("p{k}")),
                        None => format!("p{k}"),
                    });
                places.collect::<Vec<_>>().join(" ")
            };
            let (signature, mut shown) = (base.type_of(&name, stack).ok()?, telescope.to_vec());
            for (k, x) in shown.iter_mut().enumerate() {
                if let Some(x) = x
                    && telescope[..k].iter().flatten().any(|it| it.name == x.name)
                    && signature.contains(&format!("{{{}' :", x.name))
                {
                    x.name.push('\'');
                }
            }
            Some(Signature {
                signature,
                handed_on: format!(
                    "λ {}. {name}{} {}",
                    places(&shown),
                    given(levels),
                    places(&telescope)
                ),
                name,
                levels: levels.clone(),
                telescope: shown.into_iter().collect(),
                explicit: explicit.clone(),
                fits_it: fits_it.clone(),
            })
        })
        .collect();
    tally.definitions = signatures.len();
    drop(base);
    let mut pasted: Vec<(usize, char)> = (0..signatures.len())
        .flat_map(|k| [(k, 's'), (k, 'c')])
        .collect();
    // (why a pasted check stopped the whole text, and so was taken out)
    let mut stopped_at = std::collections::BTreeMap::new();
    let again = loop {
        let (mut with_checks, mut at) = (format!("{text}\n"), Vec::new());
        for &(k, which) in &pasted {
            let s = &signatures[k];
            let (ty, body) = match which {
                's' => (&s.signature, &s.handed_on),
                _ => (&s.explicit, &s.fits_it),
            };
            let from = with_checks.len();
            with_checks.push_str(&format!(
                "\nrb·{which}{k}{} : {ty}\nrb·{which}{k} = {body}\n",
                s.levels
            ));
            at.push(from..with_checks.len());
        }
        let again = check(&with_checks);
        let Some(stopped) = &again.stopped else {
            break again;
        };
        let place = stopped.span.start as usize;
        let Some(culprit) = at.iter().position(|at| at.contains(&place)) else {
            let said = stopped.message.finding();
            tally.failures.push(format!(
                "{shown}: with the checks pasted the text stops outside them: {said}"
            ));
            return tally;
        };
        stopped_at.insert(pasted.remove(culprit), stopped.message.finding());
    };
    let found = |name: &str| again.decls.iter().find(|d| d.name == name);
    let admitted = |name: &str| found(name).is_some_and(|d| d.status == Status::Admitted);
    for (k, s) in signatures.iter().enumerate() {
        let control = format!("rb·c{k}");
        if !admitted(&control) {
            let why = (found(&control).and_then(|d| d.errors.first()))
                .map_or("no surface syntax".to_string(), |e| format!("{:?}", e.kind));
            *tally.passed_over.entry(why).or_default() += 1;
            continue;
        }
        tally.tested += 1;
        let pasted = format!("rb·s{k}");
        let wrong = if admitted(&pasted) {
            let got = own_row(&again, &pasted).map(|row| &row.telescope);
            (got != Some(&s.telescope))
                .then(|| format!("gives the positions {got:?}, and not {:?}", s.telescope))
        } else {
            let refused = found(&pasted).and_then(|d| d.errors.first());
            let why = match (refused, stopped_at.get(&(k, 's'))) {
                (Some(e), _) => e.message.finding(),
                (None, Some(stopped)) => format!("it stops the text: {stopped}"),
                (None, None) => format!("{:?}", found(&pasted).map(|d| d.status)),
            };
            Some(format!("is not admitted: {why}"))
        };
        if let Some(wrong) = wrong {
            tally.failures.push(format!(
                "{shown}: the signature of `{}`, pasted as a signature, {wrong}\n    the signature: {}\n    all explicit:  {}",
                s.name, s.signature, s.explicit
            ));
        }
    }
    tally
}

fn texts_under(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.expect("an entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            texts_under(&path, out);
        } else if path.extension().is_some_and(|x| x == "antt") {
            out.push(path);
        }
    }
}

/// The prints are for a place outside every section, and a file with the line `mod M {ℓ} where` has no such place. So that line becomes a block round the declarations.
fn with_its_module_line_as_a_block(text: String) -> String {
    // (where the line begins, and how much stands before its binders)
    let own = |(at, _): (usize, &str)| {
        let name = text[at + 5..].split([' ', '\n']).next()?;
        (name != "_" && text[at + 5 + name.len()..].starts_with(" {"))
            .then_some((at + 1, 5 + name.len()))
    };
    let old = text.find("\nmodule {").map(|at| (at + 1, "module ".len()));
    let Some((at, before)) = old.or_else(|| text.match_indices("\nmod ").find_map(own)) else {
        return text;
    };
    let Some((lines, body)) = text[at..].split_once("\n\n") else {
        return text;
    };
    // (the line may go on over several, and lines below it may apply modules to its parameters)
    let further = lines
        .lines()
        .skip(1)
        .take_while(|line| line.starts_with(' '));
    let head = Vec::from_iter(lines.lines().take(1).chain(further)).join("\n");
    let applies = |line: &&str| {
        let mut words = line
            .split(' ')
            .skip_while(|it| !matches!(*it, "use" | "from"));
        line.contains("use (")
            || words
                .nth(2)
                .is_some_and(|it| !matches!(it, "use" | "as") && !line.contains(".{"))
    };
    let (applied, plain): (Vec<&str>, Vec<&str>) =
        (lines[head.len()..].lines().skip(1)).partition(applies);
    let applied = applied.iter().map(|line| line.trim_start_matches("pub "));
    let body: String = (applied.chain(body.lines()).map(|it| format!("  {it}\n"))).collect();
    let plain: String = plain.iter().map(|line| format!("{line}\n")).collect();
    let (above, binds) = (
        &text[..at],
        head[before..].trim_end_matches("where").trim_end(),
    );
    format!("{above}{plain}\nmod _ {binds} where\n{body}")
}

/// What is done with one text: its name for a message, the text, the thread's stack, and how a text is elaborated.
type OneText = fn(&str, &str, StackBudget, &dyn Fn(&str) -> Checked) -> Tally;

/// Which of the two tests runs over a tree.
#[derive(Clone, Copy)]
enum Pasted {
    /// [`one_text`]
    Types,
    /// [`signatures_of_one_text`]
    Signatures,
}

/// Every text under `root` (given from antt's directory). `in_a_library`: each is checked as the module of its library that it
/// is, its imports through a cache; otherwise by itself.
fn run(root: &str, in_a_library: bool, pasted: Pasted) -> Tally {
    let one_text: OneText = match pasted {
        Pasted::Types => one_text,
        Pasted::Signatures => signatures_of_one_text,
    };
    let started = std::time::Instant::now();
    let jobs: usize = (std::env::var("ANTT_ORACLE_JOBS").ok())
        .and_then(|j| j.parse().ok())
        .unwrap_or(8);
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(root);
    let mut files = Vec::new();
    texts_under(&dir, &mut files);
    assert!(!files.is_empty(), "no text under {}", dir.display());
    let scratch = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!(
            "antt-read-back-{}-{}",
            root.replace('/', "-"),
            std::process::id()
        ));
    let _ = std::fs::remove_dir_all(&scratch);
    let (files, next) = (Arc::new(files), Arc::new(AtomicUsize::new(0)));
    let workers: Vec<_> = (0..jobs.clamp(1, files.len()))
        .map(|_| {
            let (files, next, dir, scratch) =
                (files.clone(), next.clone(), dir.clone(), scratch.clone());
            std::thread::spawn(move || {
                antt_terms::with_large_stack(move |stack| {
                    let mut tally = Tally::default();
                    while let Some(path) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                        let shown = path
                            .strip_prefix(&dir)
                            .unwrap_or(path)
                            .display()
                            .to_string();
                        let text = std::fs::read_to_string(path)
                            .unwrap_or_else(|e| panic!("{shown}: {e}"));
                        let text = with_its_module_line_as_a_block(text);
                        let check = |text: &str| {
                            let mut options = CheckOptions::on(stack);
                            if !in_a_library {
                                return check_file_with(text, options);
                            }
                            options.cache = Some(Cache {
                                dir: scratch.clone(),
                                threads: 0,
                            });
                            check_path(path, text, options)
                        };
                        // (a panic is that text's failure, and the others are still run)
                        let one = || one_text(&shown, &text, stack, &check);
                        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(one)) {
                            Ok(one) => tally.add(one),
                            Err(_) => tally.failures.push(format!("{shown}: a panic")),
                        }
                    }
                    tally
                })
            })
        })
        .collect();
    let mut all = Tally::default();
    for w in workers {
        all.add(w.join().unwrap_or_else(|p| std::panic::resume_unwind(p)));
    }
    let _ = std::fs::remove_dir_all(&scratch);
    all.failures.sort();
    // (each mode in its own words)
    let put_to_the_test = match pasted {
        Pasted::Signatures => format!(
            "PRINTED-SIGNATURES-READ-BACK {root}: {} texts; {} definitions with an implicit position; {} of them read back with every binder explicit, and put the signature to the test",
            all.texts, all.definitions, all.tested
        ),
        Pasted::Types => format!(
            "PRINTED-TYPES-READ-BACK {root}: {} texts; {} definitions; the two prints differ for {}; {} of those read back with every implicit argument written, and put the rule to the test",
            all.texts, all.definitions, all.differ, all.tested
        ),
    };
    eprintln!(
        "{put_to_the_test}; the others: {:?}; {} failure(s); {:.1} s ({jobs} at a time)",
        all.passed_over,
        all.failures.len(),
        started.elapsed().as_secs_f64()
    );
    all
}

#[test]
fn the_printed_types_of_lib_the_accept_fixtures_and_two_ports_read_back() {
    let mut failures = Vec::new();
    for (root, in_a_library, floor) in TREES {
        let tree = run(root, in_a_library, Pasted::Types);
        if tree.tested < floor {
            failures.push(format!(
                "{root}: only {} checks put the rule to the test, and at least {floor} should: the tree's line says why the others were passed over",
                tree.tested
            ));
        }
        failures.extend(tree.failures);
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
#[ignore = "six minutes: run it when the rule for leaving an implicit argument out moves"]
fn the_printed_types_of_seplogic_read_back() {
    let failures = run("port/seplogic/src", true, Pasted::Types).failures;
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// How many signatures of each tree must at least be put to the test.
const SIGNATURES: [usize; 4] = [1_280, 700, 1_150, 620];

#[test]
fn the_printed_signatures_of_lib_the_accept_fixtures_and_two_ports_read_back() {
    let mut failures = Vec::new();
    for ((root, in_a_library, _), floor) in TREES.into_iter().zip(SIGNATURES) {
        let tree = run(root, in_a_library, Pasted::Signatures);
        if tree.tested < floor {
            failures.push(format!(
                "{root}: only {} signatures were put to the test, and at least {floor} should be: the tree's line says why the others were passed over",
                tree.tested
            ));
        }
        failures.extend(tree.failures);
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
