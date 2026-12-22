// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The surface builder held against a text: what comes back when a front end hands the builder
//! (`antt_elab::build`) and the session entry (`antt_elab::session::entry`) something that antt's own
//! scope checker would never make of a text. It uses what is public, and the tests' rig for records.
//!
//! One test a claim, named for it. Each case prints one line,
//! `VERDICT <test> | <case> | <what came back> | <the first words of the first message>`,
//! and is held to the KIND of what came back, never to a message or a line number:
//!
//! - `misuse:<kind>`: a former or a closer of the builder refused (`build::Misuse`);
//! - `name-refused`: the name table refused the name (`names::NameRefused`);
//! - `malformed`: `Entry::submit` refused the group before anything of it was admitted
//!   (`Submitted::refused` is `Some`);
//! - `admitted`, `rejected:<error kinds>`, `skipped:<error kinds>`, `has-holes`, `unsolved`: the status of
//!   each declaration that the group reports, in order;
//! - `panic`: the call unwound.
//!
//! Where what comes back is a refusal whose words are untrue or odd, the case is printed and held
//! only to be no admission and no panic, so that nothing wrong is pinned.

#![allow(clippy::too_many_lines, clippy::type_complexity)]

use super::internal;
use antt_elab::ast::{BinderKind, Derived, GlobalId};
use antt_elab::build::{
    ArgPat, Argument, Bind, Blank, Builder, Cof, Dim, Face, Group, LamBind, Level, Lhs, Misuse,
    MisuseKind, Node, OpHead, Opened, Pat, PatHead, TuplePattern, Var, mutual,
};
use antt_elab::names::{Brand, NameRef, NameTable, branded};
use antt_elab::scope::{FileId, GlobalEntry, GlobalKind, Import, ScopeError, ScopeErrorKind};
use antt_elab::session::entry::testing::RecordingSession;
use antt_elab::session::entry::{
    Built, Declared, DeclaredKind, Entry, Finished, GuestScope, ImportLine, Records, Session,
    Submitted,
};
use antt_elab::session::{CheckOptions, MemoryModules};
use antt_elab::span::Span;
use antt_text::digest::Hashed as _;

/// The name that `text` spells in antt's own notation, or else the atom of those characters.
fn nm(text: &str) -> antt_elab::names::Name {
    use antt_elab::names::Name;
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
}

// ------------------------------------------------------------------------------ the harness

/// What came back.
enum Came<'t> {
    Misuse(Misuse),
    Panic(String),
    Back(Submitted<'t>),
}

/// The kernel's name for the item `name` of a text that `session::check_file_with` checks.
fn own_item(name: &str) -> String {
    format!("{}.{name}", antt_elab::session::TEXT_MODULE)
}

fn verdict(c: &Came<'_>) -> String {
    match c {
        Came::Misuse(m) => format!(
            "misuse:{}",
            match m.kind {
                MisuseKind::OtherGroup => "OtherGroup",
                MisuseKind::OtherEntry => "OtherEntry",
                MisuseKind::TooDeep { .. } => "TooDeep",
                MisuseKind::WrongShape(_) => "WrongShape",
                _ => "another",
            }
        ),
        Came::Panic(_) => "panic".into(),
        Came::Back(s) if s.refused.is_some() => "malformed".into(),
        Came::Back(s) => (s.reports.iter())
            .map(|r| {
                let mut kinds: Vec<String> = r.errors.iter().map(|e| e.kind.name()).collect();
                kinds.dedup();
                match kinds.is_empty() {
                    true => r.status.name().to_string(),
                    false => format!("{}:{}", r.status.name(), kinds.join("+")),
                }
            })
            .collect::<Vec<_>>()
            .join(" "),
    }
}

/// Whether nothing of the group was admitted and the call came back.
fn turned_away(c: &Came<'_>) -> String {
    let v = verdict(c);
    (v != "panic" && !v.split(' ').any(|d| d == "admitted")).to_string()
}

fn words(c: &Came<'_>) -> String {
    let all = match c {
        Came::Misuse(m) => m.to_string(),
        Came::Panic(p) => p.clone(),
        Came::Back(s) => match &s.refused {
            Some(e) => e.message.finding(),
            None => (s.reports.iter().flat_map(|r| r.errors.iter()))
                .map(|e| e.message.finding())
                .next()
                .unwrap_or_default(),
        },
    };
    all.chars().take(330).collect::<String>().replace('\n', " ")
}

/// The cases of one test: each is printed, and those that came back otherwise than expected are
/// kept, so that one run shows them all.
struct Held {
    test: &'static str,
    wrong: Vec<String>,
}

impl Held {
    fn case(&mut self, what: &str, came: &Came<'_>, expected: &str) {
        self.said(what, &verdict(came), &words(came), expected);
    }

    fn said(&mut self, what: &str, got: &str, words: &str, expected: &str) {
        println!("VERDICT {} | {what} | {got} | {words}", self.test);
        if got != expected {
            self.wrong
                .push(format!("{what}: expected {expected}, got {got} ({words})"));
        }
    }
}

/// Run `body` on a thread with the kernel's large stack, under the default limits and that stack's
/// budget, as a front end does, and a [`Brand`] for one name table.
fn held(
    test: &'static str,
    body: impl for<'t> FnOnce(&mut Held, CheckOptions, Brand<'t>) + Send + 'static,
) {
    held_with_four(test, |h, opts, (brand, ..)| body(h, opts, brand));
}

/// [`held`] for a test of several name tables: with four [`Brand`]s.
fn held_with_four(
    test: &'static str,
    body: impl for<'a, 'b, 'c, 'd> FnOnce(
        &mut Held,
        CheckOptions,
        (Brand<'a>, Brand<'b>, Brand<'c>, Brand<'d>),
    ) + Send
    + 'static,
) {
    let wrong = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions::on(stack);
        let mut h = Held {
            test,
            wrong: Vec::new(),
        };
        branded(|a| branded(|b| branded(|c| branded(|d| body(&mut h, opts, (a, b, c, d))))));
        h.wrong
    });
    assert!(wrong.is_empty(), "{test}:\n{}", wrong.join("\n"));
}

/// The place of the `nth` (from 0) word `word` of `src`, a text of words between white space.
fn place(src: &str, word: &str, nth: usize) -> Span {
    (src.split_whitespace())
        .filter(|w| *w == word)
        .nth(nth)
        .map(|w| {
            let start = w.as_ptr() as usize - src.as_ptr() as usize;
            Span::new(start, start + w.len())
        })
        .unwrap_or_else(|| panic!("the text has no {nth}th word {word}"))
}

/// A front end: its text, its names, the entry and the module's one builder.
struct World<'s, 't> {
    src: &'s str,
    names: NameTable<'s, 't>,
    entry: Entry<'t>,
    b: Builder<'t>,
}

/// The ids of `World::base`.
#[derive(Clone, Copy)]
struct Base {
    bool_: GlobalId,
    tru: GlobalId,
    fls: GlobalId,
    nat: GlobalId,
    zero: GlobalId,
    suc: GlobalId,
}

/// The words `World::base` declares: every test's text begins with them.
const BASE: &str = "Bool true false Nat zero suc ";

impl<'s, 't> World<'s, 't> {
    fn open(src: &'s str, opts: CheckOptions, brand: Brand<'t>) -> World<'s, 't> {
        World::open_with(src, opts, &[], &[], brand)
    }

    fn open_with(
        src: &'s str,
        opts: CheckOptions,
        imports: &[&str],
        modules: &[(&str, &str)],
        brand: Brand<'t>,
    ) -> World<'s, 't> {
        let mut lib = MemoryModules(
            (modules.iter())
                .map(|(m, t)| (m.to_string(), t.to_string()))
                .collect(),
        );
        let lines: Vec<ImportLine> = (imports.iter())
            .map(|m| ImportLine {
                module: m.to_string(),
                at: Span::new(0, 0),
            })
            .collect();
        let entry = Entry::open("M", &lines, &mut lib, opts).expect("the entry opens");
        World::over(src, entry, brand)
    }

    fn over(src: &'s str, entry: Entry<'t>, brand: Brand<'t>) -> World<'s, 't> {
        let b = entry.builder();
        World {
            src,
            names: NameTable::new(src, brand),
            entry,
            b,
        }
    }

    fn at(&self, word: &str, nth: usize) -> Span {
        place(self.src, word, nth)
    }

    fn name(&mut self, word: &str, nth: usize) -> NameRef<'t> {
        let at = self.at(word, nth);
        self.names
            .name(&nm(word), at)
            .unwrap_or_else(|e| panic!("{e}"))
    }

    fn var(&mut self, word: &str, nth: usize) -> Var<'t> {
        let at = self.at(word, nth);
        Var::named(&mut self.names, &nm(word), at).unwrap_or_else(|e| panic!("{e}"))
    }

    fn submit(&mut self, built: &Built<'t>) -> Came<'t> {
        let (entry, names) = (&mut self.entry, &self.names);
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| entry.submit(names, built)))
        {
            Ok(s) => Came::Back(s),
            Err(p) => Came::Panic(
                (p.downcast_ref::<String>().cloned())
                    .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "(a panic that is no text)".into()),
            ),
        }
    }

    fn close(&mut self, built: Result<Built<'t>, Misuse>) -> Came<'t> {
        match built {
            Err(m) => Came::Misuse(m),
            Ok(b) => self.submit(&b),
        }
    }

    /// `name : ty ; name = body`, every node at the place of the name.
    fn define(
        &mut self,
        name: (&str, usize),
        make: impl FnOnce(&mut World<'s, 't>, &mut Group<'t>, Span) -> (Node, Node),
    ) -> Came<'t> {
        let mut g = self.b.group(&[], &[]);
        let at = self.at(name.0, name.1);
        let n = self.name(name.0, name.1);
        let (ty, body) = make(self, &mut g, at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        self.close(g.function(n, ty))
    }

    /// The id minted for the first name of a group that came back.
    fn first_id(came: &Came<'t>) -> GlobalId {
        match came {
            Came::Back(s) => s.minted.first().expect("a name was minted").1,
            _ => panic!("nothing came back: {}", words(came)),
        }
    }

    fn admitted(came: Came<'t>) -> Vec<GlobalId> {
        assert_eq!(verdict(&came), "admitted", "{}", words(&came));
        match came {
            Came::Back(s) => s.minted.iter().map(|(_, g)| *g).collect(),
            _ => unreachable!(),
        }
    }

    /// `data Bool : Type 0 where true false : Bool` and `data Nat : Type 0 where zero : Nat; suc : Nat → Nat`.
    fn base(&mut self) -> Base {
        let mut g = self.b.group(&[], &[]);
        let (at, d) = (self.at("Bool", 0), self.name("Bool", 0));
        let (t, f) = (self.name("true", 0), self.name("false", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[t, f], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let b = World::admitted(self.close(built));
        let mut g = self.b.group(&[], &[]);
        let (at, d) = (self.at("Nat", 0), self.name("Nat", 0));
        let (z, s) = (self.name("zero", 0), self.name("suc", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[z], ty);
        let (dom, cod) = (g.sibling(d, at), g.sibling(d, at));
        let ty = arrow(&mut g, dom, cod, at);
        g.constructor_decl(&[s], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let n = World::admitted(self.close(built));
        Base {
            bool_: b[0],
            tru: b[1],
            fls: b[2],
            nat: n[0],
            zero: n[1],
            suc: n[2],
        }
    }

    /// How many rows the session's table has, found as any caller can: `Entry::global` answers for
    /// every number.
    fn rows(&self) -> u32 {
        (0u32..)
            .find(|k| self.entry.global(GlobalId(*k)).is_none())
            .expect("the table ends")
    }

    /// A row by its name and whatever else, by going through the numbers: an id WRITTEN BY HAND,
    /// taken from no export set.
    fn row(&self, name: &str, pick: impl Fn(&GlobalEntry) -> bool) -> GlobalId {
        (0..self.rows())
            .map(GlobalId)
            .find(|g| {
                let e = self.entry.global(*g).expect("a row");
                e.name == name && pick(e)
            })
            .unwrap_or_else(|| panic!("no row {name}"))
    }

    fn finish(self) -> Finished {
        self.entry.finish(&self.names)
    }
}

fn arrow(g: &mut Group<'_>, dom: Node, cod: Node, at: Span) -> Node {
    g.pi(
        vec![Bind::Domain {
            kind: BinderKind::Explicit,
            ty: dom,
            marker: at,
        }],
        cod,
        at,
    )
}

fn named<'t>(name: Var<'t>, ty: Node) -> Bind<'t> {
    Bind::Named {
        name,
        kind: BinderKind::Explicit,
        ty,
    }
}

/// A kernel definition as the plain printer writes it: `type = body`.
fn kernel_def(fin: &Finished, name: &str) -> String {
    let print = antt_text::print::Printer::of(&fin.globals, antt_terms::StackBudget::UNLIMITED);
    (fin.globals.defs().iter().flatten())
        .find(|d| &*d.name == name)
        .map(|d| {
            ([d.ty].into_iter().chain(d.body.term()))
                .map(|t| print.term(&[], t))
                .collect::<Vec<_>>()
                .join(" = ")
        })
        .unwrap_or_else(|| format!("(the kernel holds no {name})"))
}

/// The file ids that the built-in texts' rows carry (AXIOM_FILE in `session.rs`, DERIVE_LIB_FILE in `session/texts.rs`; they are
/// private constants there, and a row's site is public).
const AXIOM_FILE: FileId = FileId(u32::MAX - 3);
const DERIVE_FILE: FileId = FileId(u32::MAX - 2);

// ------------------------------------------------------------------------------ Group::global

const LIB: &str = "abbrev secret : Type 1\nsecret = Type 0\n\nabbrev pub shown : Type 1\nshown = secret\n\nabbrev pub outer : Type 1 → Type 1\nouter A = inner\n  where\n    inner : Type 1\n    inner = A\n";

#[test]
fn global_takes_a_private_row_and_types_it_as_what_it_is() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c d");
        let mut w = World::open_with(&src, opts, &["Lib"], &[("Lib", LIB)], brand);
        let exported = w.entry.import("Lib").unwrap().clone().unwrap();
        h.said(
            "the import's export set lists the private name",
            &(!exported.named("secret").is_empty()).to_string(),
            "",
            "false",
        );
        let secret = w.row("secret", |e| e.kind == GlobalKind::Def);
        let came = w.define(("a", 0), |_, g, at| {
            (g.universe(Level::num(1), at), g.global(secret, at))
        });
        h.case(
            "an imported module's private definition, at its type",
            &came,
            "admitted",
        );
        let came = w.define(("b", 0), |_, g, at| {
            (g.universe(Level::num(0), at), g.global(secret, at))
        });
        h.case("the same, at another type", &came, "rejected:TypeMismatch");
        // Prim.Axiom's private Empty {ℓ} : Type ℓ, with no import line for Prim.Axiom
        let empty = w.row("Empty", |e| e.site.file == AXIOM_FILE);
        let came = w.define(("c", 0), |_, g, at| {
            (g.universe(Level::num(0), at), g.global(empty, at))
        });
        h.case(
            "Prim.Axiom's private Empty, its level inferred",
            &came,
            "admitted",
        );
        let fin = w.finish();
        h.said(
            "what the kernel holds for it",
            &kernel_def(&fin, "M.a"),
            "",
            "Type 1 = Lib.secret",
        );
        println!(
            "VERDICT global_private | M.c in the kernel | {} |",
            kernel_def(&fin, "M.c")
        );
    }
    held("global_private", test);
}

#[test]
fn no_row_is_a_lifted_one_so_global_cannot_name_a_where_function() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} outer x helper");
        let mut w = World::open_with(&src, opts, &["Lib"], &[("Lib", LIB)], brand);
        let base = w.base();
        // outer : Bool → Bool ; outer x = helper where helper : Bool ; helper = x
        let before = w.rows();
        let at = w.at("outer", 0);
        let (own, helper, x) = (w.name("outer", 0), w.name("helper", 0), w.var("x", 0));
        let mut wg = w.b.group(&[], &[]);
        let (ty, body) = (wg.global(base.bool_, at), wg.local(x, at));
        wg.clause(Lhs::Alias, body, Vec::new(), at);
        let wf = wg.where_function(helper, ty).unwrap();
        let mut g = w.b.group(&[], &[]);
        let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
        let ty = arrow(&mut g, d, c, at);
        let body = g.where_ref(helper, at);
        g.clause(
            Lhs::Patterns {
                pats: vec![ArgPat::explicit(Pat::var(x))],
                head_parts: vec![at],
            },
            body,
            vec![wf],
            at,
        );
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "(a function with a where-function, through the builder)",
            &came,
            "admitted",
        );
        h.said(
            "the rows that it added",
            &(w.rows() - before).to_string(),
            "",
            "1",
        );
        let all: Vec<&GlobalEntry> = (0..w.rows())
            .map(|k| w.entry.global(GlobalId(k)).unwrap())
            .collect();
        h.said(
            "rows of the kind Lifted, after the prelude, Prim.Derive, Prim.Axiom (by_cases), an import (inner) and helper",
            &(all.iter().filter(|e| e.kind == GlobalKind::Lifted).count()).to_string(),
            "",
            "0",
        );
        h.said(
            "rows whose name holds by_cases, inner or helper",
            &(all.iter())
                .filter(|e| {
                    ["by_cases", "inner", "helper"]
                        .iter()
                        .any(|n| e.name.contains(n))
                })
                .count()
                .to_string(),
            "",
            "0",
        );
        let fin = w.finish();
        let lifted: Vec<String> = (fin.globals.defs().iter().flatten())
            .map(|d| d.name.to_string())
            .filter(|n| {
                ["by_cases", "inner", "helper"]
                    .iter()
                    .any(|w| n.contains(w))
            })
            .collect();
        println!("VERDICT global_lifted | the kernel's definitions of those names | {lifted:?} |");
    }
    held("global_lifted", test);
}

/// What is reported of `use : Type 1 ; use = Lem {0}` by three roads: a text that imports Prim.Axiom, a
/// builder's caller that gives the import line and takes the id from the export set, and one that
/// gives no line and writes the id by hand.
#[test]
fn prim_axiom_named_without_an_import_is_reported_as_with_one() {
    held("axiom_unimported", |h, opts, brand| {
        /// what could tell the roads apart
        fn told(
            decls: &[antt_elab::session::DeclReport],
            globals: &antt_terms::Globals,
            kernel_name: &str,
            modules: Vec<String>,
        ) -> String {
            let d = decls
                .iter()
                .find(|d| d.name == "use")
                .expect("use is reported");
            let k = (globals.defs().iter().flatten())
                .find(|k| &*k.name == kernel_name)
                .expect("the kernel holds it");
            let t = antt_elab::session::trust_but_for_idle_axioms(globals);
            format!(
                "status={} notes={} aux={} unadmitted={:?} holes={:?} assumed={} reused={} steps={}/{} iface={} body={} admission={:?} trust=({:?},{:?},{:?}) modules={modules:?}",
                d.status.name(),
                d.notes.len(),
                d.auxiliary.len(),
                d.depends_on_unadmitted,
                d.depends_on_holes,
                d.assumed,
                d.reused,
                d.steps.elaboration,
                d.steps.kernel,
                (globals
                    .lookup(kernel_name)
                    .and_then(|k| globals.iface_hash(k)))
                .expect("the kernel holds it")
                .to_hex(),
                (globals
                    .lookup(kernel_name)
                    .and_then(|k| globals.body_hash(k)))
                .expect("the kernel holds it")
                .to_hex(),
                k.admission,
                t.assumed,
                t.on_trust,
                t.native_extensions,
            )
        }
        let text = "from Prim.Axiom use Lem\n\nabbrev «use» : Type 1\n«use» = Lem {0}\n";
        let checked = antt_elab::session::check_file_with(text, opts.clone());
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let by_text = told(
            &checked.decls,
            &checked.globals,
            &checked.kernel_name("use"),
            checked.modules.iter().map(|m| m.name.clone()).collect(),
        );
        let build =
            |imported: bool, opts: CheckOptions, brand: Brand<'_>| -> (String, Vec<String>) {
                let src = "use";
                let lines: &[&str] = if imported { &["Prim.Axiom"] } else { &[] };
                let mut w = World::open_with(src, opts, lines, &[], brand);
                let lem = match imported {
                    true => {
                        w.entry
                            .import("Prim.Axiom")
                            .unwrap()
                            .clone()
                            .unwrap()
                            .named("Lem")[0]
                            .global
                    }
                    false => w.row("Lem", |e| e.site.file == AXIOM_FILE),
                };
                let came = w.define(("use", 0), |_, g, at| {
                    let f = g.global(lem, at);
                    (
                        g.universe(Level::num(1), at),
                        g.app(f, Argument::Levels(vec![Level::num(0)]), at),
                    )
                });
                assert_eq!(verdict(&came), "admitted", "{}", words(&came));
                let fin = w.finish();
                let exports = fin
                    .exports
                    .names
                    .iter()
                    .map(|i| i.spelling.clone())
                    .collect();
                (
                    told(
                        &fin.report.decls,
                        &fin.globals,
                        "M.use",
                        fin.imported.iter().map(|m| m.name.clone()).collect(),
                    ),
                    exports,
                )
            };
        let (with_line, exports_with) = branded(|brand| build(true, opts.clone(), brand));
        let (by_hand, exports_by_hand) = build(false, opts, brand);
        println!("VERDICT axiom_unimported | the text | {by_text} |");
        println!("VERDICT axiom_unimported | the builder, with the line | {with_line} |");
        println!("VERDICT axiom_unimported | the builder, by hand | {by_hand} |");
        h.said(
            "by hand as with the line",
            &(by_hand == with_line).to_string(),
            "",
            "true",
        );
        h.said(
            "by hand as the text",
            &(by_hand == by_text).to_string(),
            "",
            "true",
        );
        h.said(
            "the export sets alike",
            &(exports_with == exports_by_hand).to_string(),
            "",
            "true",
        );
    });
}

#[test]
fn global_takes_a_row_of_prim_derive_and_types_it_as_what_it_is() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} a b c d");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        h.said(
            "the prelude's export set lists a row of the derivation library",
            &(w.entry.prelude().names.iter())
                .any(|i| w.entry.global(i.global).unwrap().site.file == DERIVE_FILE)
                .to_string(),
            "",
            "false",
        );
        let path = w.row("Path", |e| e.site.file != DERIVE_FILE);
        let subst = w.row("subst", |e| e.site.file == DERIVE_FILE);
        // a : Type 0 ; a = Path Bool true true
        let came = w.define(("a", 0), |_, g, at| {
            let mut t = g.global(path, at);
            let b = g.global(base.bool_, at);
            t = g.app(t, Argument::Explicit(b), at);
            for _ in 0..2 {
                let c = g.constructor_ref(vec![base.tru], at);
                t = g.app(t, Argument::Explicit(c), at);
            }
            (g.universe(Level::num(0), at), t)
        });
        h.case("Path Bool true true : Type 0", &came, "admitted");
        let came = w.define(("b", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(subst, at))
        });
        h.case(
            "Derive.subst (its body holds a coe) where a Bool is expected",
            &came,
            "rejected:TypeMismatch",
        );
        // c : Path Bool true true → Path Bool true true ; c = λ d. Derive.sym d
        let sym = w.row("sym", |e| e.site.file == DERIVE_FILE);
        let came = w.define(("c", 0), |w, g, at| {
            let loop_at_true = |g: &mut Group<'t>| {
                let mut t = g.global(path, at);
                let b = g.global(base.bool_, at);
                t = g.app(t, Argument::Explicit(b), at);
                for _ in 0..2 {
                    let c = g.constructor_ref(vec![base.tru], at);
                    t = g.app(t, Argument::Explicit(c), at);
                }
                t
            };
            let (dom, cod) = (loop_at_true(g), loop_at_true(g));
            let x = w.var("d", 0);
            let (f, a) = (g.global(sym, at), g.local(x, at));
            let body = g.app(f, Argument::Explicit(a), at);
            (
                arrow(g, dom, cod, at),
                g.lam(vec![LamBind::Name(x)], body, at),
            )
        });
        h.case(
            "λ d. Derive.sym d, whose unfolding holds an hcom",
            &came,
            "admitted",
        );
        let fin = w.finish();
        println!(
            "VERDICT global_derive | M.a in the kernel | {} |",
            kernel_def(&fin, "M.a")
        );
        println!(
            "VERDICT global_derive | M.c in the kernel | {} |",
            kernel_def(&fin, "M.c")
        );
    }
    held("global_derive", test);
}

#[test]
fn global_refuses_a_constructors_row() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let came = w.define(("a", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(base.tru, at))
        });
        h.case("a constructor named as a definition is", &came, "malformed");
        let yes = w.entry.prelude().named("yes")[0].global;
        let came = w.define(("b", 0), |_, g, at| {
            let op = g.op_app(OpHead::Global(yes), vec![at], Vec::new(), at);
            (g.global(base.bool_, at), op)
        });
        h.case("the prelude's, as an operator's head", &came, "malformed");
    }
    held("global_constructor", test);
}

#[test]
fn global_of_an_unadmitted_row_is_a_dependency_on_it() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} bad worse gone a b c d R f");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // rejected by the elaborator: bad : Bool ; bad = zero
        let came = w.define(("bad", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.zero], at),
            )
        });
        h.case(
            "(the group that the elaborator rejects)",
            &came,
            "rejected:ConstructorOfWrongType",
        );
        let bad = World::first_id(&came);
        let came = w.define(("a", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(bad, at))
        });
        h.case(
            "a row of a group that the elaborator rejected",
            &came,
            "skipped:DependsOnUnadmitted",
        );
        // refused by the session's checks
        let past = GlobalId(w.rows() + 100);
        let came = w.define(("worse", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(past, at))
        });
        h.case("(the group that the session refuses)", &came, "malformed");
        let worse = World::first_id(&came);
        let came = w.define(("b", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(worse, at))
        });
        h.case(
            "a row of a group that the session refused",
            &came,
            "skipped:DependsOnUnadmitted",
        );
        // refused by the front end itself
        let gone = w.name("gone", 0);
        let err = ScopeError {
            span: w.at("gone", 0),
            message: "the front end's own refusal".into(),
            kind: ScopeErrorKind::Scope,
        };
        let declared = [Declared {
            name: gone,
            kind: DeclaredKind::Def,
            private: false,
            fixity: None,
        }];
        let s = w.entry.submit_refused(&w.names, &declared, err);
        let gone = s.minted[0].1;
        let came = w.define(("c", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(gone, at))
        });
        h.case(
            "a row of a group that the front end refused",
            &came,
            "skipped:DependsOnUnadmitted",
        );
        // in a type, and as the record of an open
        let came = w.define(("d", 0), |_, g, at| {
            (g.global(bad, at), g.constructor_ref(vec![base.tru], at))
        });
        h.case(
            "an unadmitted row as the type",
            &came,
            "skipped:DependsOnUnadmitted",
        );
    }
    held("global_unadmitted", test);
}

#[test]
fn global_refuses_a_number_past_the_tables_end() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c d e");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        for (k, (what, word)) in [
            ("the first number past the end", "a"),
            ("the one after", "b"),
        ]
        .into_iter()
        .enumerate()
        {
            // (counted afresh: a refused group's name takes a row)
            let id = GlobalId(w.rows() + k as u32);
            let came = w.define((word, 0), |_, g, at| {
                (g.global(base.bool_, at), g.global(id, at))
            });
            h.case(what, &came, "malformed");
        }
        let came = w.define(("c", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(GlobalId(u32::MAX), at))
        });
        h.case("u32::MAX", &came, "malformed");
        // the id that the group's own name is about to get
        let own = GlobalId(w.rows());
        let came = w.define(("d", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(own, at))
        });
        h.case(
            "the number that the group's own name will get",
            &came,
            "malformed",
        );
        let came = w.define(("e", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![GlobalId(u32::MAX)], at),
            )
        });
        h.case("u32::MAX in a candidate set", &came, "malformed");
    }
    held("global_past_the_end", test);
}

#[test]
fn a_row_of_another_session_is_this_sessions_row_of_that_number() {
    held_with_four("global_foreign", |h, opts, (brand_a, brand_b, ..)| {
        let src = format!("{BASE} first second use more");
        // session A declares first = true, then second = false; session B the other way round
        let declare = |w: &mut World<'_, '_>, base: Base, word: &str, con: GlobalId| -> GlobalId {
            World::admitted(w.define((word, 0), |_, g, at| {
                (g.global(base.bool_, at), g.constructor_ref(vec![con], at))
            }))[0]
        };
        let mut a = World::open(&src, opts.clone(), brand_a);
        let base_a = a.base();
        let first_in_a = declare(&mut a, base_a, "first", base_a.tru);
        let _ = declare(&mut a, base_a, "second", base_a.fls);
        let more_in_a = declare(&mut a, base_a, "more", base_a.fls);
        let mut b = World::open(&src, opts, brand_b);
        let base_b = b.base();
        let second_in_b = declare(&mut b, base_b, "second", base_b.fls);
        let _ = declare(&mut b, base_b, "first", base_b.tru);
        h.said(
            "the two sessions gave one number to two names",
            &(first_in_a == second_in_b).to_string(),
            "",
            "true",
        );
        let came = b.define(("use", 0), |_, g, at| {
            (g.global(base_b.bool_, at), g.global(first_in_a, at))
        });
        h.case(
            "session A's id of first, used in session B",
            &came,
            "admitted",
        );
        let came = b.define(("more", 0), |_, g, at| {
            (g.global(base_b.bool_, at), g.global(more_in_a, at))
        });
        h.case(
            "session A's id of more, which in session B is the row of use",
            &came,
            "admitted",
        );
        let fin = b.finish();
        h.said(
            "what it denotes in B",
            &kernel_def(&fin, "M.use"),
            "",
            "M.Bool = M.second",
        );
        println!(
            "VERDICT global_foreign | M.more in the kernel | {} |",
            kernel_def(&fin, "M.more")
        );
    });
}

// ------------------------------------------------------------------------------ constructor_ref

/// A candidate set holds constructors, at most one of a data type, and the expected type picks among them.
#[test]
fn constructor_ref_is_held_to_constructors_at_most_one_of_a_data_type() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c d e f g h i Unit tt");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // data Unit : Type 0 where tt : Unit
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("Unit", 0), w.name("Unit", 0), w.name("tt", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[c], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let unit = World::admitted(w.close(built))[0];
        let came = w.define(("a", 0), |_, g, at| {
            (g.global(base.bool_, at), g.constructor_ref(Vec::new(), at))
        });
        h.case("no candidate", &came, "misuse:WrongShape");
        let came = w.define(("b", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.zero, base.tru], at),
            )
        });
        h.case(
            "two spellings, zero and true, where a Bool is expected",
            &came,
            "admitted",
        );
        let came = w.define(("c", 0), |_, g, at| {
            (
                g.global(base.nat, at),
                g.constructor_ref(vec![base.zero, base.tru], at),
            )
        });
        h.case("the same set where a Nat is expected", &came, "admitted");
        let came = w.define(("d", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru, base.fls], at),
            )
        });
        h.case("two of one sort, true first", &came, "malformed");
        h.said(
            "the refusal names both and their data type",
            &(["`true`", "`false`", "`Bool`"].iter())
                .all(|name| words(&came).contains(name))
                .to_string(),
            &words(&came),
            "true",
        );
        let came = w.define(("e", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.fls, base.tru], at),
            )
        });
        h.case("two of one sort, false first", &came, "malformed");
        let came = w.define(("h", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru, base.tru], at),
            )
        });
        h.case("one constructor twice", &came, "malformed");
        h.said(
            "and is told so",
            &words(&came).contains("stands twice").to_string(),
            &words(&came),
            "true",
        );
        let came = w.define(("i", 0), |_, g, at| {
            let op = OpHead::Con(vec![base.zero, base.suc]);
            (
                g.global(base.nat, at),
                g.op_app(op, vec![at], Vec::new(), at),
            )
        });
        h.case("two of one sort as an operator's head", &came, "malformed");
        h.said(
            "and for that",
            &words(&came).contains("both constructors of").to_string(),
            &words(&came),
            "true",
        );
        let came = w.define(("f", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru, base.bool_], at),
            )
        });
        h.case("a data type among the candidates", &came, "malformed");
        let came = w.define(("g", 0), |_, g, at| {
            (
                g.global(unit, at),
                g.constructor_ref(vec![base.zero, base.tru], at),
            )
        });
        h.case(
            "no candidate of the expected sort",
            &came,
            "rejected:ConstructorOfWrongType",
        );
        let fin = w.finish();
        h.said(
            "zero|true at Bool",
            &kernel_def(&fin, "M.b"),
            "",
            "M.Bool = M.true",
        );
        h.said(
            "zero|true at Nat",
            &kernel_def(&fin, "M.c"),
            "",
            "M.Nat = M.zero",
        );
        for name in ["M.d", "M.e"] {
            h.said(
                "two of one sort",
                &kernel_def(&fin, name),
                "",
                &format!("(the kernel holds no {name})"),
            );
        }
    }
    held("constructor_ref", test);
}

// ------------------------------------------------------------------------------ sibling

/// `double : Nat → Nat ; double zero = zero ; double (suc n) = suc (suc (double n))`, the recursive call
/// made from `call`.
fn double<'t>(
    w: &mut World<'_, 't>,
    base: Base,
    call: impl FnOnce(&mut World<'_, 't>, NameRef<'t>) -> NameRef<'t>,
) -> Came<'t> {
    let mut g = w.b.group(&[], &[]);
    let (at, own) = (w.at("double", 0), w.name("double", 0));
    let (d, c) = (g.global(base.nat, at), g.global(base.nat, at));
    let ty = arrow(&mut g, d, c, at);
    let p = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
    let body = g.constructor_ref(vec![base.zero], at);
    let lhs = |p| Lhs::Patterns {
        pats: vec![ArgPat::explicit(p)],
        head_parts: vec![at],
    };
    g.clause(lhs(p), body, Vec::new(), at);
    let n = w.var("n", 0);
    let p = g.pat_con(
        PatHead::Con(vec![base.suc]),
        vec![ArgPat::explicit(Pat::var(n))],
        at,
    );
    let called = call(w, own);
    let (f, x) = (g.sibling(called, at), g.local(n, at));
    let mut t = g.app(f, Argument::Explicit(x), at);
    for _ in 0..2 {
        let s = g.constructor_ref(vec![base.suc], at);
        t = g.app(s, Argument::Explicit(t), at);
    }
    g.clause(lhs(p), t, Vec::new(), w.at("n", 0));
    let built = g.function(own, ty);
    w.close(built)
}

#[test]
fn sibling_is_held_to_the_groups_own_names() {
    held_with_four("sibling", |h, opts, (first, second, third, fourth)| {
        let src = format!("{BASE} double n double other a b a D c D");
        let mut w = World::open(&src, opts.clone(), first);
        let base = w.base();
        let came = double(&mut w, base, |_, own| own);
        h.case("(the declaring occurrence: the control)", &came, "admitted");
        let mut w = World::open(&src, opts.clone(), second);
        let base = w.base();
        let came = double(&mut w, base, |w, _| w.name("double", 1));
        h.case("another occurrence of the same text", &came, "malformed");
        let mut w = World::open(&src, opts.clone(), third);
        let base = w.base();
        let came = double(&mut w, base, |w, _| w.name("other", 0));
        h.case("a text that the group does not declare", &came, "malformed");
        // a : a
        let mut w = World::open(&src, opts.clone(), fourth);
        let base = w.base();
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("a", 0), w.name("a", 0));
        let (ty, body) = (g.sibling(own, at), g.constructor_ref(vec![base.tru], at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "a function in its own signature",
            &came,
            "rejected:Unsupported",
        );
        // b : Bool ; b = b
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("b", 0), w.name("b", 0));
        let (ty, body) = (g.global(base.bool_, at), g.sibling(own, at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("a function as its own alias", &came, "rejected:Unsupported");
        // the same by a second name minted at the declaring one's place
        let came = w.define(("a", 1), |w, g, at| {
            let second = w.name("a", 1);
            (g.global(base.bool_, at), g.sibling(second, at))
        });
        h.case(
            "a second name minted at the declaring one's place",
            &came,
            "malformed",
        );
        // data D : D where c : D
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("D", 0), w.name("D", 0), w.name("c", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[c], ty);
        let ty = g.sibling(d, at);
        let built = g.data(d, Vec::new(), ty);
        let came = w.close(built);
        h.case(
            "a data type in its own signature",
            &came,
            "rejected:ExpectedType",
        );
    });
}

// ------------------------------------------------------------------------------ local

#[test]
fn local_is_held_to_an_enclosing_binder_and_a_place_never_binds_under_itself() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} a b c d e f x x y then l + i");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let b2b = |g: &mut Group<'t>, at| {
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            arrow(g, d, c, at)
        };
        // a : Bool → Bool ; a = λ x. y, and y is bound nowhere
        let came = w.define(("a", 0), |w, g, at| {
            let (x, y) = (w.var("x", 0), w.var("y", 0));
            let body = g.local(y, at);
            (b2b(g, at), g.lam(vec![LamBind::Name(x)], body, at))
        });
        h.case("a variable that nothing binds", &came, "malformed");
        // b : (x : Bool) → Bool ; b = λ y. x: the binder is in the group, in the signature
        let came = w.define(("b", 0), |w, g, at| {
            let (x, y) = (w.var("x", 0), w.var("y", 0));
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let ty = g.pi(vec![named(x, d)], c, at);
            let body = g.local(x, at);
            (ty, g.lam(vec![LamBind::Name(y)], body, at))
        });
        h.case(
            "a variable whose binder stands in the signature, used in the body",
            &came,
            "malformed",
        );
        // c = λ x. λ x. x with ONE occurrence for both binders
        let came = w.define(("c", 0), |w, g, at| {
            let x = w.var("x", 0);
            let body = g.local(x, at);
            let inner = g.lam(vec![LamBind::Name(x)], body, at);
            let (d, c) = (g.global(base.bool_, at), b2b(g, at));
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], inner, at))
        });
        h.case("one place bound under itself", &came, "malformed");
        // d : Bool → Nat → Bool ; d = λ x. λ x. (the OUTER x): no text can say it so
        let came = w.define(("d", 0), |w, g, at| {
            let (outer, inner) = (w.var("x", 0), w.var("x", 1));
            let body = g.local(outer, at);
            let l = g.lam(vec![LamBind::Name(inner)], body, at);
            let (n, c) = (g.global(base.nat, at), g.global(base.bool_, at));
            let cod = arrow(g, n, c, at);
            let dom = g.global(base.bool_, at);
            (
                arrow(g, dom, cod, at),
                g.lam(vec![LamBind::Name(outer)], l, at),
            )
        });
        h.case("a hidden outer binder", &came, "admitted");
        // e = λ +. +   (a sign of antt's; in a text where _+_ is in scope, an operator's part)
        let came = w.define(("e", 0), |w, g, at| {
            let x = w.var("+", 0);
            let body = g.local(x, at);
            (b2b(g, at), g.lam(vec![LamBind::Name(x)], body, at))
        });
        h.case("a binder spelled +", &came, "admitted");
        // f {l} : Bool → Bool ; f = λ l. l: a binder spelled as the group's level parameter
        let l = w.name("l", 0);
        let mut g = w.b.group(&[l], &[]);
        let (at, own) = (w.at("f", 0), w.name("f", 0));
        let x = w.var("l", 0);
        let body = g.local(x, at);
        let body = g.lam(vec![LamBind::Name(x)], body, at);
        let ty = b2b(&mut g, at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        println!(
            "VERDICT local | (a binder at the very place of the level parameter's name) | {} | {}",
            verdict(&came),
            words(&came)
        );
        let fin = w.finish();
        h.said(
            "the hidden outer binder in the kernel",
            &kernel_def(&fin, "M.d"),
            "",
            "M.Bool → M.Nat → M.Bool = λ x x'. x",
        );
    }
    held("local", test);
}

#[test]
fn a_variable_of_one_sort_used_as_another_is_refused() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c x i");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // a : Bool → Bool ; a = λ x. (x as a dimension where a term stands)
        let came = w.define(("a", 0), |w, g, at| {
            let x = w.var("x", 0);
            let body = g.dim(Dim::var(x), at);
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
        });
        h.case(
            "a term variable as a dimension, where its own type is expected",
            &came,
            "rejected:CannotInfer",
        );
        // b : (x : Bool) → [x] → Bool: a term variable as a cofibration
        let came = w.define(("b", 0), |w, g, at| {
            let x = w.var("x", 0);
            let d = g.global(base.bool_, at);
            let p = g.prf(Cof::var(x), at);
            let c = g.global(base.bool_, at);
            let ty = g.pi(
                vec![
                    named(x, d),
                    Bind::Domain {
                        kind: BinderKind::Cof,
                        ty: p,
                        marker: at,
                    },
                ],
                c,
                at,
            );
            let y = w.var("i", 0);
            let t = g.constructor_ref(vec![base.tru], at);
            (ty, g.lam(vec![LamBind::Name(y)], t, at))
        });
        h.case(
            "a term variable as a cofibration",
            &came,
            "rejected:TypeMismatch",
        );
        // c : (x : Bool) → Bool [ x = 0 ↦ true ]
        let came = w.define(("c", 0), |w, g, at| {
            let x = w.var("x", 0);
            let d = g.global(base.bool_, at);
            let c = g.global(base.bool_, at);
            let t = g.constructor_ref(vec![base.tru], at);
            let sub = g.sub(
                c,
                vec![Face {
                    cof: Cof::eq(Dim::var(x), Dim::ZERO),
                    at,
                    body: t,
                }],
                at,
            );
            let ty = g.pi(vec![named(x, d)], sub, at);
            let y = w.var("i", 0);
            let t = g.constructor_ref(vec![base.tru], at);
            (ty, g.lam(vec![LamBind::Name(y)], t, at))
        });
        h.case(
            "a term variable in a face's equation",
            &came,
            "rejected:TypeMismatch",
        );
    }
    held("local_sorts", test);
}

// ------------------------------------------------------------------------------ universe

#[test]
fn a_universe_level_is_at_most_two_to_the_24() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} a b c d e f A x");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let at_level =
            |w: &mut World<'_, 't>, word: &str, l: fn(&mut Group<'t>, Span) -> Level| -> Came<'t> {
                // word : Type l → Bool ; word = λ x. true
                w.define((word, 0), |w, g, at| {
                    let l = l(g, at);
                    let (d, c) = (g.universe(l, at), g.global(base.bool_, at));
                    let x = w.var("x", 0);
                    let t = g.constructor_ref(vec![base.tru], at);
                    (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], t, at))
                })
            };
        let came = at_level(&mut w, "a", |_, _| Level::num((1 << 24) - 1));
        h.case("Type (2^24 - 1) as a domain", &came, "admitted");
        let came = at_level(&mut w, "b", |_, _| Level::num(1 << 24));
        h.case("Type 2^24 as a domain", &came, "admitted");
        let came = at_level(&mut w, "c", |_, _| Level::num((1 << 24) + 1));
        h.case(
            "Type (2^24 + 1) as a domain",
            &came,
            "rejected:LevelTooLarge",
        );
        let came = at_level(&mut w, "d", |_, _| Level::num(u32::MAX));
        h.case("Type u32::MAX", &came, "rejected:LevelTooLarge");
        let came = at_level(&mut w, "e", |g, at| {
            g.level_plus(Level::num(u32::MAX), u64::MAX, at)
        });
        h.case(
            "Type (u32::MAX + u64::MAX)",
            &came,
            "rejected:LevelTooLarge",
        );
        let began = std::time::Instant::now();
        let came = at_level(&mut w, "f", |g, at| {
            let l = g.level_plus(Level::num(1), u64::MAX, at);
            g.level_plus(l, u64::MAX, at)
        });
        // (it took ten seconds and more while the elaborator added all of it up first)
        h.said(
            "the next is refused within two seconds",
            &(began.elapsed().as_secs() < 2).to_string(),
            "",
            "true",
        );
        h.case(
            "Type (1 + u64::MAX + u64::MAX)",
            &came,
            "rejected:LevelTooLarge",
        );
    }
    held("universe", test);
}

// ------------------------------------------------------------------------------ data, record

#[test]
fn a_data_declarations_names_are_held_to_be_fresh_and_distinct() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} D c c E k F Bool true G zero H H");
        let mut w = World::open(&src, opts, brand);
        let _ = w.base();
        let data = |w: &mut World<'_, 't>,
                    d: (&str, usize),
                    cons: &[(&str, usize)],
                    one_line: bool|
         -> Came<'t> {
            let mut g = w.b.group(&[], &[]);
            let (at, dn) = (w.at(d.0, d.1), w.name(d.0, d.1));
            let names: Vec<NameRef<'t>> = cons.iter().map(|c| w.name(c.0, c.1)).collect();
            if one_line {
                let ty = g.sibling(dn, at);
                g.constructor_decl(&names, ty);
            } else {
                for n in names {
                    let ty = g.sibling(dn, at);
                    g.constructor_decl(&[n], ty);
                }
            }
            let ty = g.universe(Level::num(0), at);
            let built = g.data(dn, Vec::new(), ty);
            w.close(built)
        };
        let came = data(&mut w, ("D", 0), &[("c", 0), ("c", 1)], false);
        println!(
            "VERDICT data | one constructor twice, two occurrences, two lines | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.case("one constructor twice, two lines", &came, "malformed");
        let came = data(&mut w, ("E", 0), &[("k", 0), ("k", 0)], true);
        println!(
            "VERDICT data | one constructor twice, one place, one line | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.case("one constructor twice, one line", &came, "malformed");
        // (the very same NameRef twice on one line)
        let mut g = w.b.group(&[], &[]);
        let (at, dn, k) = (w.at("F", 0), w.name("F", 0), w.name("k", 0));
        let ty = g.sibling(dn, at);
        g.constructor_decl(&[k, k], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(dn, Vec::new(), ty);
        let came = w.close(built);
        println!(
            "VERDICT data | one NameRef twice on one line | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
        if verdict(&came) == "panic" {
            return;
        }
        let came = data(&mut w, ("Bool", 1), &[("true", 1)], false);
        println!(
            "VERDICT data | a data type named as an earlier one | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
        let came = data(&mut w, ("G", 0), &[("zero", 1)], false);
        println!(
            "VERDICT data | a constructor named as another type's (a text may: overloading) | {} | {}",
            verdict(&came),
            words(&came)
        );
        let came = data(&mut w, ("H", 0), &[("H", 1)], false);
        println!(
            "VERDICT data | a constructor named as its own type | {} | {}",
            verdict(&came),
            words(&came)
        );
        let fin = w.finish();
        let twice: Vec<String> = (fin.exports.names.iter())
            .map(|i| i.spelling.clone())
            .collect();
        println!("VERDICT data | the export set | {twice:?} |");
        // (so that whoever imports the module has at most one constructor of a data type under a name)
        h.said(
            "a constructor declared twice is exported once",
            &twice.iter().filter(|n| *n == "c").count().to_string(),
            "",
            "1",
        );
    }
    held("data", test);
}

#[test]
fn a_records_fields_are_held_to_be_distinct_and_no_parameters() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} R f f S p p T g _ U Bool");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // record R : Type 0 where f : Bool ; f : Bool  (two occurrences)
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        for k in 0..2 {
            let (f, ty) = (w.var("f", k), g.global(base.bool_, at));
            g.field_decl(f, ty, None);
        }
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let came = w.close(built);
        println!(
            "VERDICT record | one field twice, two occurrences | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
        // record S (p : Bool) : Type 0 where p : Bool
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("S", 0), w.name("S", 0));
        let (p, pty) = (w.var("p", 0), g.global(base.bool_, at));
        let (f, ty) = (w.var("p", 1), g.global(base.bool_, at));
        g.field_decl(f, ty, None);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, vec![named(p, pty)], ty);
        let came = w.close(built);
        println!(
            "VERDICT record | a field named as a parameter | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
        // record T : Type 0 where _ : Bool
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("T", 0), w.name("T", 0));
        let blank = Blank::at(&mut w.names, place(&src, "_", 0)).unwrap();
        let ty = g.global(base.bool_, at);
        g.field_decl(blank.var(), ty, None);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let came = w.close(built);
        println!(
            "VERDICT record | a field that is a written _ | {} | {}",
            verdict(&came),
            words(&came)
        );
        // record Bool : Type 0 (a name that is not fresh)
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("Bool", 1), w.name("Bool", 1));
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let came = w.close(built);
        println!(
            "VERDICT record | a record named as an earlier data type | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
    }
    held("record", test);
}

// ------------------------------------------------------------------------------ function

#[test]
fn a_function_has_a_clause_and_one_spelling_twice_on_a_side_is_two_binders() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b x x c c _ d");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("a", 0), w.name("a", 0));
        let ty = g.global(base.bool_, at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("no clause", &came, "misuse:WrongShape");
        // b : Bool → Nat → Nat ; b x x = (the second x)
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("b", 0), w.name("b", 0));
        let (n1, n2) = (g.global(base.nat, at), g.global(base.nat, at));
        let cod = arrow(&mut g, n1, n2, at);
        let dom = g.global(base.bool_, at);
        let ty = arrow(&mut g, dom, cod, at);
        let (x0, x1) = (w.var("x", 0), w.var("x", 1));
        let body = g.local(x1, at);
        g.clause(
            Lhs::Patterns {
                pats: vec![
                    ArgPat::explicit(Pat::var(x0)),
                    ArgPat::explicit(Pat::var(x1)),
                ],
                head_parts: vec![at],
            },
            body,
            Vec::new(),
            at,
        );
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "one spelling twice on a side, two occurrences",
            &came,
            "admitted",
        );
        // c declared twice
        for (k, expected) in [(0, "admitted"), (1, "")] {
            let came = w.define(("c", k), |_, g, at| {
                (
                    g.global(base.bool_, at),
                    g.constructor_ref(vec![base.tru], at),
                )
            });
            if expected.is_empty() {
                println!(
                    "VERDICT function | a second declaration of a name | {} | {}",
                    verdict(&came),
                    words(&came)
                );
                h.said("it is not admitted", &turned_away(&came), "", "true");
            } else {
                h.case("(the first declaration of the name)", &came, expected);
            }
        }
        let fin = w.finish();
        let names: Vec<String> = (fin.exports.names.iter())
            .map(|i| i.spelling.clone())
            .collect();
        println!("VERDICT function | the export set | {names:?} |");
        println!(
            "VERDICT function | M.b in the kernel | {} |",
            kernel_def(&fin, "M.b")
        );
    }
    held("function", test);
}

// ------------------------------------------------------------------------------ names

#[test]
fn a_names_place_holds_its_text() {
    held("names", |h, _, brand| {
        let src = "alpha beta count_0 open a.b «x» where in é";
        let mut names = NameTable::new(src, brand);
        let mut try_name = |h: &mut Held, what: &str, text: &str, at: Span, expected: &str| {
            // (what is no name is refused where the name is made, and what does not stand at its place at the door)
            use antt_elab::names::Name;
            let got = (Name::read(text).or_else(|_| Name::atom(text)))
                .map_err(|e| e.at(at))
                .and_then(|name| Var::named(&mut names, &name, at));
            let (v, w) = match &got {
                Ok(_) => ("a name".to_string(), String::new()),
                Err(e) => (
                    "name-refused".to_string(),
                    e.to_string().chars().take(200).collect(),
                ),
            };
            if expected.is_empty() {
                println!("VERDICT names | {what} | {v} | {w}");
            } else {
                h.said(what, &v, &w, expected);
            }
        };
        try_name(
            h,
            "the text at its place",
            "alpha",
            place(src, "alpha", 0),
            "a name",
        );
        try_name(
            h,
            "another text at that place",
            "beta",
            place(src, "alpha", 0),
            "name-refused",
        );
        try_name(
            h,
            "a piece of the word at that place",
            "alph",
            place(src, "alpha", 0),
            "name-refused",
        );
        try_name(
            h,
            "a place past the text",
            "alpha",
            Span::new(1000, 1005),
            "name-refused",
        );
        try_name(
            h,
            "a place inside a character",
            "é",
            Span::new(src.len() - 1, src.len()),
            "name-refused",
        );
        try_name(
            h,
            "count_0, bare",
            "count_0",
            place(src, "count_0", 0),
            "a name",
        );
        try_name(h, "open, bare", "open", place(src, "open", 0), "a name");
        try_name(h, "in, bare", "in", place(src, "in", 0), "a name");
        try_name(h, "where", "where", place(src, "where", 0), "a name");
        try_name(h, "a dotted text", "a.b", place(src, "a.b", 0), "");
        try_name(
            h,
            "a text with its escape, as antt's notation writes the name",
            "«x»",
            place(src, "«x»", 0),
            "a name",
        );
    });
}

// ------------------------------------------------------------------------------ what the page does not name

#[test]
fn derived_and_open_record_are_held_to_rows_of_their_kind() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c d e f g v w Tri p q r");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let not_a_sort = World::admitted(w.define(("v", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru], at),
            )
        }))[0];
        let came = w.define(("a", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.derived(not_a_sort, Derived::NoConfusion, at),
            )
        });
        h.case(
            "derived of an ADMITTED definition that is no data type",
            &came,
            "malformed",
        );
        let came = w.define(("b", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.derived(base.bool_, Derived::Ap(base.suc), at),
            )
        });
        h.case("Bool's ap_ of Nat's constructor suc", &came, "malformed");
        // data Tri : Type 0 where p q r : Tri, and Bool's ap_ of r, the third constructor of another type
        let mut g = w.b.group(&[], &[]);
        let (at, d) = (w.at("Tri", 0), w.name("Tri", 0));
        let cons = [w.name("p", 0), w.name("q", 0), w.name("r", 0)];
        let ty = g.sibling(d, at);
        g.constructor_decl(&cons, ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let third = World::admitted(w.close(built))[3];
        let came = w.define(("e", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.derived(base.bool_, Derived::Ap(third), at),
            )
        });
        h.case(
            "Bool's ap_ of the third constructor of another type",
            &came,
            "malformed",
        );
        let came = w.define(("c", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.derived(base.nat, Derived::Tail(base.suc, 7), at),
            )
        });
        h.case("Nat's tail_suc_7", &came, "rejected:Scope");
        let came = w.define(("d", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.derived(base.tru, Derived::Diag, at),
            )
        });
        h.case("derived of a constructor's row", &came, "malformed");
        for (what, row) in [
            ("a data type", base.bool_),
            ("a definition", not_a_sort),
            ("a constructor", base.tru),
        ] {
            let mut g = w.b.group(&[], &[]);
            let (at, item) = (w.at("w", 0), w.name("w", 0));
            let openee = g.constructor_ref(vec![base.tru], at);
            let built = g.open_record(row, openee, &[item.into()]);
            let came = w.close(built);
            h.case(
                &format!("open of {what} as if a record"),
                &came,
                "malformed",
            );
        }
    }
    held("derived_open", test);
}

/// A front end opens a value that is more than a name: [`Group::open_value`], under a name that its own table
/// generates to declare by. The id comes back among `generated`; a later group projects a field from it; a value of another
/// type is refused.
#[test]
fn an_open_admits_its_value_under_a_generated_name() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} R f mk x f v w a b");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // record R : Type 0 where f : Bool
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let (f, ty) = (w.var("f", 0), g.global(base.bool_, at));
        g.field_decl(f, ty, None);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let rec = World::admitted(w.close(built))[0];
        // mk : Bool → R ; mk = λ x. record { f = x }
        let mk = World::admitted(w.define(("mk", 0), |w, g, at| {
            let (d, c) = (g.global(base.bool_, at), g.global(rec, at));
            let (x, f) = (w.var("x", 0), w.name("f", 1));
            let value = g.local(x, at);
            let body = g.record_lit(vec![(f, value)], at);
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
        }))[0];
        // open mk true use {f as v}
        let mut g = w.b.group(&[], &[]);
        let (at, name, field) = (w.at("v", 0), w.name("v", 0), w.name("f", 1));
        let hidden =
            (w.names.generated(&nm("v"), "this test", at)).unwrap_or_else(|e| panic!("{e}"));
        let (head, arg) = (g.global(mk, at), g.constructor_ref(vec![base.tru], at));
        let value = g.app(head, Argument::Explicit(arg), at);
        let came = w.close(g.open_value(rec, value, &[Opened { field, name }], hidden));
        h.case("the value is admitted", &came, "admitted");
        let Came::Back(back) = &came else {
            return;
        };
        h.said(
            "no written name is minted",
            &back.minted.len().to_string(),
            "",
            "0",
        );
        let Some(&(_, opened)) = back.generated.first() else {
            h.said("the generated name's id comes back", "none", "", "one");
            return;
        };
        // a : Bool ; a = (that definition) .f
        let came = w.define(("a", 0), |w, g, at| {
            let (value, f) = (g.global(opened, at), w.name("f", 1));
            (g.global(base.bool_, at), g.proj(value, f, at))
        });
        h.case("a later group projects from it", &came, "admitted");
        // open suc zero use {f as w}
        let mut g = w.b.group(&[], &[]);
        let (at, name, field) = (w.at("w", 0), w.name("w", 0), w.name("f", 1));
        let hidden =
            (w.names.generated(&nm("w"), "this test", at)).unwrap_or_else(|e| panic!("{e}"));
        let (head, arg) = (
            g.constructor_ref(vec![base.suc], at),
            g.constructor_ref(vec![base.zero], at),
        );
        let value = g.app(head, Argument::Explicit(arg), at);
        let came = w.close(g.open_value(rec, value, &[Opened { field, name }], hidden));
        println!(
            "VERDICT open_value | a value of another type | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
    }
    held("open_value", test);
}

/// A front end's tree may hold a hole in the value that it opens, which antt's own parser refuses. It is a hole in a body: the value's
/// type stands without it. So with the option the definition is admitted by its type alone, as a function with a hole in its body
/// is, and a later group projects from it.
#[test]
fn a_hole_in_an_opened_value_is_a_hole_in_a_body() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let opts = CheckOptions {
            allow_holes: true,
            ..opts
        };
        let src = format!("{BASE} R f mk x f v a");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // record R : Type 0 where f : Bool
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let (f, ty) = (w.var("f", 0), g.global(base.bool_, at));
        g.field_decl(f, ty, None);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let rec = World::admitted(w.close(built))[0];
        // mk : Bool → R ; mk = λ x. record { f = x }
        let mk = World::admitted(w.define(("mk", 0), |w, g, at| {
            let (d, c) = (g.global(base.bool_, at), g.global(rec, at));
            let (x, f) = (w.var("x", 0), w.name("f", 1));
            let value = g.local(x, at);
            let body = g.record_lit(vec![(f, value)], at);
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
        }))[0];
        // open mk ? use {f as v}
        let mut g = w.b.group(&[], &[]);
        let (at, name, field) = (w.at("v", 0), w.name("v", 0), w.name("f", 1));
        let hidden =
            (w.names.generated(&nm("v"), "this test", at)).unwrap_or_else(|e| panic!("{e}"));
        let (head, arg) = (g.global(mk, at), g.hole(None, None, at));
        let value = g.app(head, Argument::Explicit(arg), at);
        let came = w.close(g.open_value(rec, value, &[Opened { field, name }], hidden));
        h.case("the value has a hole", &came, "has-holes");
        let Came::Back(back) = &came else {
            return;
        };
        let Some(&(_, opened)) = back.generated.first() else {
            h.said("the generated name's id comes back", "none", "", "one");
            return;
        };
        // a : Bool ; a = (that definition) .f
        let came = w.define(("a", 0), |w, g, at| {
            let (value, f) = (g.global(opened, at), w.name("f", 1));
            (g.global(base.bool_, at), g.proj(value, f, at))
        });
        h.case("a later group projects from it", &came, "admitted");
        let fin = w.finish();
        h.said(
            "the kernel holds it by its type alone",
            &antt_elab::session::trust_but_for_idle_axioms(&fin.globals)
                .assumed
                .len()
                .to_string(),
            "",
            "1",
        );
    }
    held("open_value_with_a_hole", test);
}

#[test]
fn an_operator_application_with_other_arguments_than_holes() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} not x a b c d");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let not = World::admitted(w.define(("not", 0), |w, g, at| {
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let x = w.var("x", 0);
            let body = g.local(x, at);
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
        }))[0];
        let cases: [(&str, &str, usize, usize); 4] = [
            ("no part, no argument", "a", 0, 0),
            ("one argument", "b", 1, 0),
            ("three arguments for a function of one", "c", 3, 0),
            ("two open holes", "d", 0, 2),
        ];
        for (what, word, given, open) in cases {
            let came = w.define((word, 0), |_, g, at| {
                let mut args = Vec::new();
                for _ in 0..given {
                    args.push(Some(g.constructor_ref(vec![base.tru], at)));
                }
                args.extend((0..open).map(|_| None));
                let t = g.op_app(OpHead::Global(not), vec![at], args, at);
                (g.global(base.bool_, at), t)
            });
            println!(
                "VERDICT op_app | a plain function as an operator's head, {what} | {} | {}",
                verdict(&came),
                words(&came)
            );
            h.said(
                "no panic",
                &(verdict(&came) != "panic").to_string(),
                "",
                "true",
            );
            if verdict(&came) == "panic" {
                return;
            }
        }
    }
    held("op_app", test);
}

#[test]
fn a_pattern_head_that_is_no_constructor() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} f g x");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let with_head = |w: &mut World<'_, 't>,
                         word: &str,
                         head: fn(Base, NameRef<'t>) -> PatHead<'t>|
         -> Came<'t> {
            let mut g = w.b.group(&[], &[]);
            let (at, own) = (w.at(word, 0), w.name(word, 0));
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let ty = arrow(&mut g, d, c, at);
            let p = g.pat_con(head(base, own), Vec::new(), at);
            let body = g.constructor_ref(vec![base.tru], at);
            g.clause(
                Lhs::Patterns {
                    pats: vec![ArgPat::explicit(p)],
                    head_parts: vec![at],
                },
                body,
                Vec::new(),
                at,
            );
            let built = g.function(own, ty);
            w.close(built)
        };
        let came = with_head(&mut w, "f", |_, own| PatHead::Sibling(own));
        println!(
            "VERDICT pat_head | the function's own name as a pattern's constructor | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("no panic, no admission", &turned_away(&came), "", "true");
        if verdict(&came) == "panic" {
            return;
        }
        let came = with_head(&mut w, "g", |b, _| PatHead::Con(vec![b.bool_]));
        h.case("a data type as a pattern's constructor", &came, "malformed");
    }
    held("pat_head", test);
}

#[test]
fn module_blocks_level_counts_are_held_together() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} l1 l2 t u");
        let mut w = World::open(&src, opts, brand);
        let _ = w.base();
        let (l1, l2) = (w.name("l1", 0), w.name("l2", 0));
        let at = w.at("l1", 0);
        let m1 =
            w.b.module_group(&[l1])
                .module_header(Vec::new(), at)
                .unwrap();
        let m2 =
            w.b.module_group(&[l2])
                .module_header(Vec::new(), at)
                .unwrap();
        // the two blocks declare two level parameters between them; the group lists ONE name
        let mut g = w.b.group(&[l1], &[&m1, &m2]);
        let (at, own) = (w.at("t", 0), w.name("t", 0));
        let ty = g.universe(Level::num(1), at);
        let body = g.universe(Level::num(0), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "two blocks of one level parameter each, a group that lists one name",
            &came,
            "malformed",
        );
        // (the control: it lists both)
        let mut g = w.b.group(&[l1, l2], &[&m1, &m2]);
        let (at, own) = (w.at("u", 0), w.name("u", 0));
        let ty = g.universe(Level::num(1), at);
        let body = g.universe(Level::num(0), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("the same, and the group lists both", &came, "admitted");
    }
    held("block_levels", test);
}

/// Every builder that an entry makes has block numbers of its own, and every group is told from every
/// other, so what two of them made is told apart. (Nothing else makes a builder but
/// `testing::RecordingSession`.)
#[test]
fn two_builders_of_one_entry_give_no_number_twice() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} A n idA x own met ev od a b c d");
        let mut w = World::open(&src, opts.clone(), brand);
        let base = w.base();
        let at = w.at("A", 0);
        // the first block of the first builder: module _ (A : Type 0), and in it idA : A → A = λ x. x
        let mut hd = w.b.module_group(&[]);
        let (a, ty) = (w.var("A", 0), hd.universe(Level::num(0), at));
        let m1 = hd.module_header(vec![named(a, ty)], at).unwrap();
        let mut g = w.b.group(&[], &[&m1]);
        let own = w.name("idA", 0);
        let (d, c) = (g.local(a, at), g.local(a, at));
        let ty = arrow(&mut g, d, c, at);
        let x = w.var("x", 0);
        let body = g.local(x, at);
        let body = g.lam(vec![LamBind::Name(x)], body, at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let id_a = World::admitted(w.close(built))[0];
        // the first block of a SECOND builder: module _ (n : Nat)
        let mut b2 = w.entry.builder();
        let mut hd = b2.module_group(&[]);
        let (n, ty) = (w.var("n", 0), hd.global(base.nat, at));
        let m2 = hd.module_header(vec![named(n, ty)], at).unwrap();
        let mut g = b2.group(&[], &[&m2]);
        let own = w.name("own", 0);
        let (ty, body) = (g.global(base.nat, at), g.local(n, at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("a group in the second builder's block", &came, "admitted");
        // (were the two blocks one, `idA` would be applied to the block's parameter in silence)
        let mut g = b2.group(&[], &[&m2]);
        let own = w.name("met", 0);
        let ty = g.global(base.nat, at);
        let (f, z) = (g.global(id_a, at), g.constructor_ref(vec![base.zero], at));
        let body = g.app(f, Argument::Explicit(z), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "there, a name of the first builder's block is met from outside its block: idA zero",
            &came,
            "rejected:ConstructorOfWrongType",
        );
        // the members of one mutual block, in the two builders' first blocks
        let mut members = Vec::new();
        for (word, first) in [("ev", true), ("od", false)] {
            let mut g = match first {
                true => w.b.group(&[], &[&m1]),
                false => b2.group(&[], &[&m2]),
            };
            let own = w.name(word, 0);
            let (ty, body) = (
                g.global(base.nat, at),
                g.constructor_ref(vec![base.zero], at),
            );
            g.clause(Lhs::Alias, body, Vec::new(), at);
            members.push(g.function(own, ty).unwrap());
        }
        let came = w.close(mutual(&[], members, false));
        h.case(
            "a mutual block whose members stand in the two builders' first blocks",
            &came,
            "misuse:WrongShape",
        );
        // a node of one builder's group in the other's group made at the same turn
        let (mut g1, mut g2) = (w.b.group(&[], &[]), b2.group(&[], &[]));
        let (of_g1, _) = (
            g1.constructor_ref(vec![base.tru], at),
            g2.constructor_ref(vec![base.fls], at),
        );
        let own = w.name("a", 0);
        let ty = g2.global(base.bool_, at);
        g2.clause(Lhs::Alias, of_g1, Vec::new(), at);
        let built = g2.function(own, ty);
        let came = w.close(built);
        h.case(
            "a node of the first builder's group placed in the second's",
            &came,
            "misuse:OtherGroup",
        );
        // a recording session's builders likewise
        let stack = antt_terms::StackBudget::UNLIMITED;
        let mut fake = antt_elab::session::entry::testing::RecordingSession::on_stack(stack);
        let (mut r1, mut r2) = (fake.builder(), fake.builder());
        let (mut g1, mut g2) = (r1.group(&[], &[]), r2.group(&[], &[]));
        let of_g1 = g1.constructor_ref(vec![base.tru], at);
        let own = w.name("b", 0);
        let ty = g2.global(base.bool_, at);
        g2.clause(Lhs::Alias, of_g1, Vec::new(), at);
        let built = g2.function(own, ty);
        let came = w.close(built);
        h.case(
            "a node of a recording session's first builder's group placed in its second's",
            &came,
            "misuse:OtherGroup",
        );
        // the first 128 builders of an entry have block numbers (two are made); a later one has none,
        // and makes groups all the same
        let mut last = w.entry.builder();
        for _ in 3..128 {
            last = w.entry.builder();
        }
        for (what, word, block) in [("the 128th", "c", "true"), ("the 129th", "d", "false")] {
            let mut g = last.group(&[], &[]);
            let own = w.name(word, 0);
            let (ty, body) = (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru], at),
            );
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let built = g.function(own, ty);
            let came = w.close(built);
            h.case(&format!("a group of {what} builder"), &came, "admitted");
            let closed = last.module_group(&[]).module_header(Vec::new(), at);
            h.said(
                &format!("a block of {what} builder closes"),
                &closed.is_ok().to_string(),
                "",
                block,
            );
            last = w.entry.builder();
        }
    }
    held("two_builders", test);
}

/// The block numbers that a builder has left, as its `Debug` form shows them: the next one, and one
/// past the last.
fn numbers_of(b: &Builder<'_>) -> (u32, u32) {
    let shown = format!("{b:?}");
    let field = |name: &str| -> u32 {
        (shown.split(&format!("{name}: ")).nth(1))
            .map(|rest| rest.chars().take_while(char::is_ascii_digit).collect())
            .and_then(|digits: String| digits.parse().ok())
            .unwrap_or_else(|| panic!("no {name} in {shown}"))
    };
    (field("next_module"), field("end"))
}

#[test]
fn the_runs_of_numbers_of_an_entrys_builders_do_not_meet() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let w = World::open(BASE, opts, brand);
        let at = w.at("Bool", 0);
        let mut runs: Vec<(u32, u32)> = (std::iter::once(numbers_of(&w.b)))
            .chain((1..128).map(|_| numbers_of(&w.entry.builder())))
            .collect();
        runs.sort_unstable();
        let apart = runs.windows(2).all(|r| r[0].1 <= r[1].0);
        h.said(
            "each of the 128 ends before the next begins",
            &apart.to_string(),
            "",
            "true",
        );
        // (the last number of a run is kept for the blocks past the others, which never close)
        let some = runs.iter().all(|(next, end)| next + 1 < *end);
        h.said("each has numbers", &some.to_string(), "", "true");
        let mut late = w.entry.builder();
        let (next, end) = numbers_of(&late);
        h.said(
            "the 129th has none",
            &(next + 1 == end).to_string(),
            "",
            "true",
        );
        let last = runs.last().expect("128 runs").1;
        h.said(
            "and stands past them all",
            &(last <= next).to_string(),
            "",
            "true",
        );
        for k in 0..4 {
            let closed = late.module_group(&[]).module_header(Vec::new(), at);
            h.said(
                &format!("its block {k} closes"),
                &closed.is_ok().to_string(),
                "",
                "false",
            );
        }
    }
    held("runs", test);
}

/// What two builders of one entry made goes together, and the kernel holds what was built.
#[test]
fn parts_that_two_builders_of_one_entry_made_go_together() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} n t h go");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let (at, n) = (w.at("n", 0), w.var("n", 0));
        let mut b2 = w.entry.builder();
        // t : Nat = n, a group of the first builder in the second's block: module _ (n : Nat)
        let mut hd = b2.module_group(&[]);
        let ty = hd.global(base.nat, at);
        let m = hd.module_header(vec![named(n, ty)], at).unwrap();
        let mut g = w.b.group(&[], &[&m]);
        let own = w.name("t", 0);
        let (ty, body) = (g.global(base.nat, at), g.local(n, at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "a group of the first in a block of the second",
            &came,
            "admitted",
        );
        // h : Bool = go where go : Bool = true: go is the second builder's, h the first's
        let mut g = b2.group(&[], &[]);
        let go = w.name("go", 0);
        let (ty, body) = (
            g.global(base.bool_, at),
            g.constructor_ref(vec![base.tru], at),
        );
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let go_fn = g.where_function(go, ty).unwrap();
        let mut g = w.b.group(&[], &[]);
        let own = w.name("h", 0);
        let (ty, body) = (g.global(base.bool_, at), g.where_ref(go, at));
        g.clause(Lhs::Alias, body, vec![go_fn], at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "a clause of the first takes a where-function of the second",
            &came,
            "admitted",
        );
        let fin = w.finish();
        h.said(
            "M.t in the kernel",
            &kernel_def(&fin, "M.t"),
            "",
            "M.Nat → M.Nat = λ n. n",
        );
        h.said(
            "M.h.@where.go in the kernel",
            &kernel_def(&fin, "M.h.@where.go"),
            "",
            "M.Bool = M.true",
        );
    }
    held("parts_of_two_builders", test);
}

// ------------------------------------------------------------------------------ whose a thing is

/// A second entry that the first's name table serves, and its first builder.
struct Other<'t> {
    _entry: Entry<'t>,
    b: Builder<'t>,
}

/// Two entries over one text and one name table, each brought as far as the other: the next group of each
/// first builder is its third, and the rows of `World::base` have the same ids in both. So nothing but
/// whose it is tells what the second's builder makes from the first's own.
fn twins<'s, 't>(
    src: &'s str,
    opts: &CheckOptions,
    brand: Brand<'t>,
) -> (World<'s, 't>, Other<'t>, Base) {
    let mut w = World::open(src, opts.clone(), brand);
    let second = Entry::open(
        "M",
        &[],
        &mut MemoryModules(Default::default()),
        opts.clone(),
    )
    .expect("the entry opens");
    let b = second.builder();
    let first = (
        std::mem::replace(&mut w.entry, second),
        std::mem::replace(&mut w.b, b),
    );
    let _ = w.base();
    let other = Other {
        _entry: std::mem::replace(&mut w.entry, first.0),
        b: std::mem::replace(&mut w.b, first.1),
    };
    let base = w.base();
    (w, other, base)
}

/// `word : Bool ; word = body`, closed in `g`.
fn a_bool<'t>(
    w: &mut World<'_, 't>,
    mut g: Group<'t>,
    base: Base,
    word: &str,
    body: Node,
) -> Result<Built<'t>, Misuse> {
    let (at, own) = (w.at(word, 0), w.name(word, 0));
    let ty = g.global(base.bool_, at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.function(own, ty)
}

/// `word : Bool ; word = true`, by a group of `b`.
fn truth<'t>(
    w: &mut World<'_, 't>,
    b: &mut Builder<'t>,
    base: Base,
    word: &str,
) -> Result<Built<'t>, Misuse> {
    let mut g = b.group(&[], &[]);
    let body = g.constructor_ref(vec![base.tru], w.at(word, 0));
    a_bool(w, g, base, word, body)
}

/// A node is placed in the group that made it and in no other, also where the group in hand has a node
/// at the same place and is its entry's group of the same turn. The handle says `true`, and the node of
/// the group in hand at that place says `false`.
#[test]
fn a_node_of_another_entrys_group_is_refused() {
    held("a_node_of_another_entry", |h, opts, brand| {
        let src = format!("{BASE} a b c");
        let (mut w, mut other, base) = twins(&src, &opts, brand);
        let at = w.at("a", 0);
        let mut theirs = other.b.group(&[], &[]);
        let of_theirs = theirs.constructor_ref(vec![base.tru], at);
        let mut g = w.b.group(&[], &[]);
        let _ = g.constructor_ref(vec![base.fls], at);
        let built = a_bool(&mut w, g, base, "a", of_theirs);
        let came = w.close(built);
        h.case("while the other entry lives", &came, "misuse:OtherGroup");
        // the other entry, its builder and its group are gone, and their memory is free to be given out
        // again: only the handles are left
        let mut theirs = other.b.group(&[], &[]);
        let kept: Vec<Node> = (0..32)
            .map(|_| theirs.constructor_ref(vec![base.tru], at))
            .collect();
        drop((theirs, other));
        for (k, of_theirs) in kept.into_iter().enumerate() {
            let mut g = w.b.group(&[], &[]);
            for _ in 0..32 {
                let _ = g.constructor_ref(vec![base.fls], at);
            }
            let built = a_bool(&mut w, g, base, "b", of_theirs);
            let came = w.close(built);
            h.case(
                &format!("after the other entry is gone, handle {k}"),
                &came,
                "misuse:OtherGroup",
            );
        }
        // (the control: a group's own node)
        let mut second = w.entry.builder();
        let built = truth(&mut w, &mut second, base, "c");
        let came = w.close(built);
        h.case("a group's own node", &came, "admitted");
    });
}

/// What a builder closed is for the entry that made the builder: a group, a `mod _` block and a
/// `where`-function hold global ids, block numbers and a nesting that another entry would read as its own.
#[test]
fn what_another_entrys_builder_closed_is_refused() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} n a b c d e f g go");
        let (mut w, mut other, base) = twins(&src, &opts, brand);
        let (at, n) = (w.at("n", 0), w.var("n", 0));
        // a closed group
        let built = truth(&mut w, &mut other.b, base, "a").unwrap();
        let came = w.submit(&built);
        h.case("a closed group", &came, "malformed");
        let Came::Back(back) = &came else {
            panic!("it came back")
        };
        h.said(
            "none of its names is entered",
            &back.minted.len().to_string(),
            "",
            "0",
        );
        // module _ (n : Nat), and a group of this entry in it
        let mut hd = other.b.module_group(&[]);
        let ty = hd.global(base.nat, at);
        let block = hd.module_header(vec![named(n, ty)], at).unwrap();
        let mut g = w.b.group(&[], &[&block]);
        let body = g.constructor_ref(vec![base.tru], at);
        let built = a_bool(&mut w, g, base, "b", body);
        let came = w.close(built);
        h.case("a block", &came, "misuse:OtherEntry");
        // c : Bool = go where go : Bool = true
        let go = w.name("go", 0);
        let helper = |b: &mut Builder<'t>| {
            let mut g = b.group(&[], &[]);
            let (ty, body) = (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru], at),
            );
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.where_function(go, ty).unwrap()
        };
        let mut g = w.b.group(&[], &[]);
        let (own, ty, body) = (
            w.name("c", 0),
            g.global(base.bool_, at),
            g.where_ref(go, at),
        );
        g.clause(Lhs::Alias, body, vec![helper(&mut other.b)], at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("a where-function", &came, "misuse:OtherEntry");
        // the members of one mutual block
        let mut second = w.entry.builder();
        let members = vec![
            truth(&mut w, &mut second, base, "d").unwrap(),
            truth(&mut w, &mut other.b, base, "e").unwrap(),
        ];
        let came = w.close(mutual(&[], members, false));
        h.case(
            "a mutual block of one member of each",
            &came,
            "misuse:OtherEntry",
        );
        let members = vec![truth(&mut w, &mut other.b, base, "e").unwrap()];
        let came = w.close(mutual(&[], members, false));
        h.case("a mutual block of the other's member", &came, "malformed");
        // antt is asked to read a term of the text into the other's group
        let mut g = other.b.group(&[], &[]);
        let scope = GuestScope {
            globals: vec![Import {
                own: Default::default(),
                passes: Default::default(),
                spelling: "Bool".into(),
                global: base.bool_,
                fixity: None,
                public: true,
                unfold: true,
            }],
            ..GuestScope::default()
        };
        let place = w.at("Bool", 0);
        let read = w.entry.term(&mut w.names, &mut g, place, &scope);
        h.said(
            "a term read into the other's group",
            &read.is_ok().to_string(),
            &read.err().map_or(String::new(), |r| r.message.to_string()),
            "false",
        );
        let mut g = w.b.group(&[], &[]);
        let read = w.entry.term(&mut w.names, &mut g, place, &scope);
        h.said(
            "a term read into its own",
            &read.is_ok().to_string(),
            &read.err().map_or(String::new(), |r| r.message.to_string()),
            "true",
        );
        // a closed group, its entry gone
        let built = truth(&mut w, &mut other.b, base, "f").unwrap();
        let helpers: Vec<_> = (0..64).map(|_| helper(&mut other.b)).collect();
        drop(other);
        let came = w.submit(&built);
        h.case("a closed group whose entry is gone", &came, "malformed");
        // Each thing that was kept from that entry is refused by 64 sessions made after the entry is gone.
        // This does not show that what was kept holds a share of the entry's identity and no bare
        // address: with a bare address it passes as well. The unit test `an_identity_is_no_later_owners`
        // (src/tests/build.rs) fails with one, and pins that property.
        let mut refused = [0; 3];
        for kept in helpers {
            let mut later = RecordingSession::on_stack(opts.limits.stack);
            let mut b = later.builder();
            let of_another = |g: &Group<'t>| {
                usize::from(matches!(
                    g.misuse().map(|m| &m.kind),
                    Some(MisuseKind::OtherEntry)
                ))
            };
            let taken = Session::submit(&mut later, &w.names, &built);
            refused[0] += usize::from(taken.refused.is_some());
            refused[1] += of_another(&b.group(&[], &[&block]));
            let mut g = b.group(&[], &[]);
            let body = g.where_ref(go, at);
            g.clause(Lhs::Alias, body, vec![kept], at);
            refused[2] += of_another(&g);
        }
        h.said(
            "the closed group, the block and a where-function, in 64 later recording sessions",
            &format!("{refused:?}"),
            "",
            "[64, 64, 64]",
        );
        // an entry and a recording session that has the entry's rows, either way
        let mut fake = RecordingSession::on_stack(opts.limits.stack);
        for k in 0..w.rows() {
            let row = w.entry.global(GlobalId(k)).expect("a row");
            fake.seed(&row.name, row.kind);
        }
        let mut recording = fake.builder();
        let built = truth(&mut w, &mut recording, base, "g").unwrap();
        let came = w.submit(&built);
        h.case("a recording session's closed group", &came, "malformed");
        let taken = Session::submit(&mut fake, &w.names, &built);
        h.said(
            "the recording session takes its own",
            &taken.refused.is_none().to_string(),
            "",
            "true",
        );
        let built = truth(&mut w, &mut second, base, "g").unwrap();
        let taken = Session::submit(&mut fake, &w.names, &built);
        h.said(
            "and refuses the entry's",
            &taken.refused.is_some().to_string(),
            "",
            "true",
        );
        let came = w.submit(&built);
        h.case("which the entry takes", &came, "admitted");
    }
    held("closed_by_another_entry", test);
}

// ------------------------------------------------------------------------------ hoisting

/// A variable that is left with the group is for whoever takes it to bind. What nobody takes is dropped
/// when the group is closed, and the session refuses the use of a variable that nothing binds.
#[test]
fn a_hoisted_variable_is_bound_by_whoever_takes_it() {
    held("hoisted", |h, opts, brand| {
        let src = format!("{BASE} a b x y z");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let x = w.var("x", 0);
        let came = w.define(("a", 0), |_, g, at| {
            g.hoist(x, at);
            (g.global(base.bool_, at), g.local(x, at))
        });
        h.case("left with the group, bound by nobody", &came, "malformed");
        // b : Bool → Bool → Bool ; b = λ y z. y
        let (y, z) = (w.var("y", 0), w.var("z", 0));
        let came = w.define(("b", 0), |w, g, at| {
            let (at_y, at_z) = (w.at("y", 0), w.at("z", 0));
            let body = g.local(y, at);
            g.hoist(y, at_y);
            g.hoist(z, at_z);
            let left = g.hoisted();
            assert_eq!(left, [(y, at_y), (z, at_z)]);
            assert!(g.hoisted().is_empty());
            let binds = left.into_iter().map(|(x, _)| LamBind::Name(x)).collect();
            let lam = g.lam(binds, body, at);
            let [first, second, cod] = [(); 3].map(|()| g.global(base.bool_, at));
            let cod = arrow(g, second, cod, at);
            (arrow(g, first, cod, at), lam)
        });
        h.case("taken in the order left, and bound", &came, "admitted");
    });
}

// ------------------------------------------------------------------------------ whose a name is

/// `word : Type 1 ; word = Type 0`, its name minted in `names`.
fn a_type<'t>(names: &mut NameTable<'_, 't>, b: &mut Builder<'t>, word: &str) -> Built<'t> {
    let at = place(names.source(), word, 0);
    let own = names.name(&nm(word), at).unwrap();
    let mut g = b.group(&[], &[]);
    let (ty, body) = (g.universe(Level::num(1), at), g.universe(Level::num(0), at));
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.function(own, ty).unwrap()
}

/// One name table may serve several entries and recording sessions: the names are the table's, and each
/// entry reads them there.
#[test]
fn one_name_table_serves_many_entries() {
    held("one_table", |h, opts, brand| {
        let src = format!("{BASE} a");
        let open = || {
            Entry::open(
                "M",
                &[],
                &mut MemoryModules(Default::default()),
                opts.clone(),
            )
            .expect("the entry opens")
        };
        let mut names = NameTable::new(&src, brand);
        let (mut one, mut two) = (open(), open());
        for (what, entry) in [("one entry", &mut one), ("a second entry", &mut two)] {
            let built = a_type(&mut names, &mut entry.builder(), "a");
            h.case(what, &Came::Back(entry.submit(&names, &built)), "admitted");
        }
        let mut fake = RecordingSession::on_stack(opts.limits.stack);
        let built = a_type(&mut names, &mut fake.builder(), "a");
        h.said(
            "a recording session",
            &(Session::submit(&mut fake, &names, &built).refused.is_none()).to_string(),
            "",
            "true",
        );
    });
}

#[test]
fn a_hole_is_not_admitted_without_the_option() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let came = w.define(("a", 0), |_, g, at| {
            (g.global(base.bool_, at), g.hole(None, None, at))
        });
        h.case("a hole as the body", &came, "has-holes");
        let a = World::first_id(&came);
        let came = w.define(("b", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(a, at))
        });
        h.case("a use of it", &came, "skipped:DependsOnUnadmitted");
        let fin = w.finish();
        h.said(
            "the kernel holds nothing by its type alone",
            &antt_elab::session::trust_but_for_idle_axioms(&fin.globals)
                .assumed
                .len()
                .to_string(),
            "",
            "0",
        );
        h.said(
            "the kernel does not hold it",
            &kernel_def(&fin, "M.a"),
            "",
            "(the kernel holds no M.a)",
        );
    }
    held("hole", test);
}

#[test]
fn one_built_submitted_twice() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} same");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("same", 0), w.name("same", 0));
        let ty = g.global(base.bool_, at);
        let body = g.constructor_ref(vec![base.tru], at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty).unwrap();
        let came = w.submit(&built);
        h.case("the first submission", &came, "admitted");
        let came = w.submit(&built);
        h.case(
            "the same Built submitted again",
            &came,
            "rejected:DuplicateDefinition",
        );
    }
    held("twice", test);
}

/// The names of the kernel's definitions that begin with `prefix`, in the order of their ids.
fn kernel_names(fin: &Finished, prefix: &str) -> String {
    (fin.globals.defs().iter().flatten())
        .filter(|d| d.name.starts_with(prefix))
        .map(|d| &*d.name)
        .collect::<Vec<_>>()
        .join(" ")
}

/// `name : Bool ; name = go where go : Bool = true`, or with `go : Bool` as the body of `name : Nat`, which
/// the kernel refuses after it has taken `go`.
fn with_a_helper<'t>(w: &mut World<'_, 't>, base: Base, nth: usize, well_typed: bool) -> Built<'t> {
    let (at, own, go) = (w.at("h", nth), w.name("h", nth), w.name("go", nth));
    let mut g = w.b.group(&[], &[]);
    let (ty, body) = (
        g.global(base.bool_, at),
        g.constructor_ref(vec![base.tru], at),
    );
    g.clause(Lhs::Alias, body, Vec::new(), at);
    let go_fn = g.where_function(go, ty).unwrap();
    let mut g = w.b.group(&[], &[]);
    let ty = g.global(if well_typed { base.bool_ } else { base.nat }, at);
    let body = g.where_ref(go, at);
    g.clause(Lhs::Alias, body, vec![go_fn], at);
    g.function(own, ty).unwrap()
}

/// A group goes into the kernel whole or not at all. Submitted a second time it is
/// rejected for its name, and its helper is not admitted again under another name.
#[test]
fn a_group_submitted_twice_leaves_its_helper_once() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} h go");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let built = with_a_helper(&mut w, base, 0, true);
        let came = w.submit(&built);
        h.case("the first submission", &came, "admitted");
        let came = w.submit(&built);
        h.case("the second", &came, "rejected:DuplicateDefinition");
        let fin = w.finish();
        h.said(
            "what the kernel holds of it",
            &kernel_names(&fin, "M.h"),
            "",
            "M.h.@where.go M.h",
        );
    }
    held("twice_with_a_helper", test);
}

/// A rejected group leaves nothing in the kernel, so the same names can be submitted again, mended.
#[test]
fn a_rejected_group_leaves_nothing_and_can_be_submitted_again() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} h go h go");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let ill = with_a_helper(&mut w, base, 0, false);
        let came = w.submit(&ill);
        h.said(
            "the ill-typed group",
            &turned_away(&came),
            &words(&came),
            "true",
        );
        let mended = with_a_helper(&mut w, base, 1, true);
        let came = w.submit(&mended);
        h.case("the same names, mended", &came, "admitted");
        let fin = w.finish();
        h.said(
            "what the kernel holds of them",
            &kernel_names(&fin, "M.h"),
            "",
            "M.h.@where.go M.h",
        );
    }
    held("rejected_then_mended", test);
}

#[test]
fn a_mutual_block_of_nothing_or_of_a_record() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} R");
        let mut w = World::open(&src, opts, brand);
        let _ = w.base();
        let came = w.close(mutual(&[], Vec::new(), false));
        println!(
            "VERDICT mutual | no member | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said(
            "no panic",
            &(verdict(&came) != "panic").to_string(),
            "",
            "true",
        );
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let ty = g.universe(Level::num(0), at);
        let rec = g.record(r, Vec::new(), ty).unwrap();
        let came = w.close(mutual(&[], vec![rec], false));
        h.case("a record as a member", &came, "malformed");
    }
    held("mutual", test);
}

// ------------------------------------------------------------------------------ records

/// One run that records: Bool, then `f` twice (the second is refused by the kernel, its row unadmitted),
/// a use of a private and of a lifted row of Prim.Axiom's, and `use = f`, by the first or the second id.
fn recorded<'t>(
    brand: Brand<'t>,
    opts: CheckOptions,
    earlier: &[&[u8]],
    second_f: bool,
) -> (Vec<String>, Vec<Vec<u8>>) {
    let src = format!("{BASE} f f private use");
    let mut lib = MemoryModules(Default::default());
    let records = Records { earlier };
    let entry = Entry::open_recording("M", &[], &mut lib, opts, records).expect("the entry opens");
    let mut w = World::over(&src, entry, brand);
    let base = w.base();
    let mut out = Vec::new();
    let mut fs = Vec::new();
    for k in 0..2 {
        let came = w.define(("f", k), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru], at),
            )
        });
        fs.push(World::first_id(&came));
        out.push(format!("f#{k}={}", verdict(&came)));
    }
    let empty = w.row("Empty", |e| e.site.file == AXIOM_FILE);
    let came = w.define(("private", 0), |_, g, at| {
        (g.universe(Level::num(0), at), g.global(empty, at))
    });
    let reused = |c: &Came<'t>| match c {
        Came::Back(s) => s.reports.iter().all(|r| r.reused),
        _ => false,
    };
    out.push(format!(
        "private={} reused={}",
        verdict(&came),
        reused(&came)
    ));
    let f = fs[usize::from(second_f)];
    let came = w.define(("use", 0), |_, g, at| {
        (g.global(base.bool_, at), g.global(f, at))
    });
    out.push(format!("use={} reused={}", verdict(&came), reused(&came)));
    let fin = w.finish();
    let packs = (fin.records.into_iter())
        .map(|r| r.bytes.expect("the pack reads back"))
        .collect();
    (out, packs)
}

#[test]
fn a_use_of_an_unadmitted_row_is_skipped_with_and_without_the_records_of_its_admitted_namesake() {
    held("records", |h, opts, _| {
        let (first, packs) = branded(|brand| recorded(brand, opts.clone(), &[], false));
        println!("VERDICT records | run 1, no records, use = the FIRST f | {first:?} |");
        h.said(
            "run 1: the use of the first f",
            &first[3],
            "",
            "use=admitted reused=false",
        );
        let slices: Vec<&[u8]> = packs.iter().map(|p| &p[..]).collect();
        let (again, _) = branded(|brand| recorded(brand, opts.clone(), &slices, false));
        println!("VERDICT records | run 2, run 1's records, the same groups | {again:?} |");
        let (fresh, _) = branded(|brand| recorded(brand, opts.clone(), &[], true));
        println!("VERDICT records | no records, use = the SECOND f (unadmitted) | {fresh:?} |");
        let (other, _) = branded(|brand| recorded(brand, opts, &slices, true));
        println!(
            "VERDICT records | run 1's records, use = the SECOND f (unadmitted) | {other:?} |"
        );
        h.said(
            "a use of a private row is installed from its record",
            &again[2],
            "",
            "private=admitted reused=true",
        );
        for (what, run) in [("without records", &fresh), ("with run 1's", &other)] {
            h.said(
                &format!("the use of the second f, {what}"),
                &run[3],
                "",
                "use=skipped:DependsOnUnadmitted reused=false",
            );
        }
    });
}

/// Declared names are scoped to the module: two modules of one entry each declare `six`, a data type
/// `Inv` and its constructor `mk`, and a third module uses all of them by their ids.
#[test]
fn two_modules_of_one_entry_each_declare_the_same_names() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = "six Inv mk six Inv mk a b c d e six";
        let mut lib = MemoryModules(Default::default());
        let entry = Entry::open("F.Facts", &[], &mut lib, opts).expect("the entry opens");
        let mut w = World::over(src, entry, brand);
        let mut ids = Vec::new();
        for (nth, module) in ["F.Facts", "G.Facts"].iter().enumerate() {
            if nth > 0 {
                w.entry.next_module(module).unwrap();
            }
            // six : Type (1 + nth) ; six = Type nth
            let up = nth as u32;
            let came = w.define(("six", nth), |_, g, at| {
                (
                    g.universe(Level::num(1 + up), at),
                    g.universe(Level::num(up), at),
                )
            });
            h.case(&format!("{module}: six"), &came, "admitted");
            if let Came::Back(s) = &came {
                h.said("its report names it", &s.reports[0].name, "", "six");
            }
            let six = World::first_id(&came);
            // data Inv : Type 0 where mk : Inv
            let mut g = w.b.group(&[], &[]);
            let (at, d, c) = (w.at("Inv", nth), w.name("Inv", nth), w.name("mk", nth));
            let ty = g.sibling(d, at);
            g.constructor_decl(&[c], ty);
            let ty = g.universe(Level::num(0), at);
            let built = g.data(d, Vec::new(), ty);
            let came = w.close(built);
            h.case(&format!("{module}: data Inv, mk"), &came, "admitted");
            let made = World::admitted(came);
            ids.push((six, made[0], made[1]));
        }
        // (the control: a second `six` in the module that has one)
        let came = w.define(("six", 2), |_, g, at| {
            (g.universe(Level::num(1), at), g.universe(Level::num(0), at))
        });
        h.case(
            "G.Facts: a second six",
            &came,
            "rejected:DuplicateDefinition",
        );
        h.said(
            "a module begun before cannot be begun again",
            &w.entry.next_module("F.Facts").is_err().to_string(),
            "",
            "true",
        );
        w.entry.next_module("Use").unwrap();
        let ((six_f, inv_f, mk_f), (six_g, inv_g, mk_g)) = (ids[0], ids[1]);
        for (word, ty, body, expected) in [
            ("a", 1, six_f, "admitted"),
            ("b", 2, six_g, "admitted"),
            ("c", 1, six_g, "rejected:TypeMismatch"),
        ] {
            let came = w.define((word, 0), |_, g, at| {
                (g.universe(Level::num(ty), at), g.global(body, at))
            });
            h.case(&format!("Use: {word}"), &came, expected);
        }
        for (word, ty, con, expected) in [
            ("d", inv_f, mk_f, "admitted"),
            ("e", inv_g, mk_f, "rejected:ConstructorOfWrongType"),
        ] {
            let came = w.define((word, 0), |_, g, at| {
                (g.global(ty, at), g.constructor_ref(vec![con], at))
            });
            h.case(&format!("Use: {word}"), &came, expected);
        }
        // one set of both constructors: the expected type picks
        let came = w.define(("e", 0), |_, g, at| {
            (g.global(inv_g, at), g.constructor_ref(vec![mk_f, mk_g], at))
        });
        h.case("Use: e again, both mk as candidates", &came, "admitted");
        let fin = w.finish();
        for (name, expected) in [
            ("F.Facts.six", "Type 1 = Type 0"),
            ("G.Facts.six", "Type 2 = Type 1"),
            ("Use.a", "Type 1 = F.Facts.six"),
            ("Use.b", "Type 2 = G.Facts.six"),
            ("Use.d", "F.Facts.Inv = F.Facts.mk"),
            ("Use.e", "G.Facts.Inv = G.Facts.mk"),
        ] {
            h.said(
                &format!("the kernel holds {name}"),
                &kernel_def(&fin, name),
                "",
                expected,
            );
        }
    }
    held("module_names", test);
}

/// One run that records, over several modules of one entry, begun in the order given. `A`, `B` and `C`
/// each declare one definition. `D`, always the last, declares `use = a` and `too = c`. With `other_a`
/// the module named `A` is another file: its `a` has another type and body. With `one_module` no second
/// module is begun: all are the first module's own definitions. Says how `D`'s two fared.
fn recorded_join(
    brand: Brand<'_>,
    opts: CheckOptions,
    earlier: &[&[u8]],
    before_d: &[&str],
    other_a: bool,
    one_module: bool,
) -> (String, Vec<Vec<u8>>) {
    let records = Records { earlier };
    recorded_join_importing(brand, opts, records, &[], before_d, other_a, one_module)
}

/// [`recorded_join`] by an entry opened with import lines for `imports`, each a module of one
/// definition that nothing here mentions.
fn recorded_join_importing(
    brand: Brand<'_>,
    opts: CheckOptions,
    records: Records<'_>,
    imports: &[&str],
    before_d: &[&str],
    other_a: bool,
    one_module: bool,
) -> (String, Vec<Vec<u8>>) {
    let src = "a b c use too";
    let text = |m: &&str| {
        (
            m.to_string(),
            "abbrev far : Type 1\nfar = Type 0\n".to_string(),
        )
    };
    let mut lib = MemoryModules(imports.iter().map(text).collect());
    let lines: Vec<ImportLine> = (imports.iter())
        .map(|m| ImportLine {
            module: m.to_string(),
            at: Span::new(0, 1),
        })
        .collect();
    let first = if one_module { "M" } else { before_d[0] };
    let entry =
        Entry::open_recording(first, &lines, &mut lib, opts, records).expect("the entry opens");
    let mut w = World::over(src, entry, brand);
    let mut ids = std::collections::BTreeMap::new();
    for (k, module) in before_d.iter().enumerate() {
        if k > 0 && !one_module {
            w.entry.next_module(module).unwrap();
        }
        let word = module.to_lowercase();
        let up = u32::from(other_a && *module == "A");
        let came = w.define((&word, 0), |_, g, at| {
            (
                g.universe(Level::num(1 + up), at),
                g.universe(Level::num(up), at),
            )
        });
        ids.insert(*module, World::admitted(came)[0]);
    }
    if !one_module {
        w.entry.next_module("D").unwrap();
    }
    let mut fared = Vec::new();
    for (word, of) in [("use", "A"), ("too", "C")] {
        let id = ids[of];
        let came = w.define((word, 0), |_, g, at| {
            (g.universe(Level::num(1), at), g.global(id, at))
        });
        let reused = match &came {
            Came::Back(s) => s.reports.iter().all(|r| r.reused),
            _ => false,
        };
        fared.push(format!("{word} {} reused={reused}", verdict(&came)));
    }
    let packs = (w.finish().records.into_iter())
        .map(|r| r.bytes.expect("the pack reads back"))
        .collect();
    (fared.join(", "), packs)
}

/// A later module's records, handed to a run whose text joins other modules before it. A module that
/// the recording run did not have constrains nothing. Nor do two that it had, in the other order,
/// where nothing compared their definitions. Another file under a module's name is an edit of that module: what read it is
/// elaborated again.
#[test]
fn a_later_modules_records_in_another_join() {
    held("records_join", |h, opts, _| {
        let (first, packs) =
            branded(|brand| recorded_join(brand, opts.clone(), &[], &["A", "C"], false, false));
        let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
        h.said(
            "A, C, D, no records",
            &first,
            "",
            "use admitted reused=false, too admitted reused=false",
        );
        for (what, before_d, other_a, expected) in [
            (
                "the same join, its records",
                &["A", "C"][..],
                false,
                "use admitted reused=true, too admitted reused=true",
            ),
            (
                "A, B, C, D: a module more between the two",
                &["A", "B", "C"][..],
                false,
                "use admitted reused=true, too admitted reused=true",
            ),
            (
                "B, A, C, D: a module more above the two",
                &["B", "A", "C"][..],
                false,
                "use admitted reused=true, too admitted reused=true",
            ),
            (
                "C, A, D: the two have changed places",
                &["C", "A"][..],
                false,
                "use admitted reused=true, too admitted reused=true",
            ),
            (
                "A, C, D, another file under the name A",
                &["A", "C"][..],
                true,
                "use rejected:TypeMismatch reused=false, too admitted reused=true",
            ),
        ] {
            let (fared, _) = branded(|brand| {
                recorded_join(brand, opts.clone(), &packs, before_d, other_a, false)
            });
            h.said(what, &fared, "", expected);
        }
        // the same of one module's own definitions
        let (_, packs) =
            branded(|brand| recorded_join(brand, opts.clone(), &[], &["A", "C"], false, true));
        let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
        for (what, above, expected) in [
            (
                "one module: a, c, use, too, its records",
                &["A", "C"][..],
                "use admitted reused=true, too admitted reused=true",
            ),
            (
                "one module: a, b, c, use, too: a definition more between the two",
                &["A", "B", "C"][..],
                "use admitted reused=true, too admitted reused=true",
            ),
            (
                "one module: c, a, use, too: the two have changed places",
                &["C", "A"][..],
                "use admitted reused=true, too admitted reused=true",
            ),
        ] {
            let (fared, _) =
                branded(|brand| recorded_join(brand, opts.clone(), &packs, above, false, true));
            h.said(what, &fared, "", expected);
        }
    });
}

/// An entry's import lines are in no key. Records made with no line serve an entry
/// that imports, and the other way round, and so do records made under the same lines in another order: conversion takes
/// the imported modules' definitions by the modules' numbers. Opened as
/// Rattle opened: several modules and `allow_holes`.
#[test]
fn a_joins_records_under_other_import_lines() {
    held("records_imports", |h, opts, _| {
        let opts = CheckOptions {
            allow_holes: true,
            ..opts
        };
        let yes = "use admitted reused=true, too admitted reused=true";
        for (made_under, read_under, expected) in [
            (&[][..], &["Far"][..], yes),
            (&["Far"], &[], yes),
            (&["Far"], &["Far", "Farther"], yes),
            (&["Far", "Farther"], &["Far"], yes),
            (&["Far", "Farther"], &["Farther", "Far"], yes),
        ] as [(&[&str], &[&str], &str); 5]
        {
            let run = |earlier: &[&[u8]], lines| {
                let records = Records { earlier };
                branded(|brand| {
                    recorded_join_importing(
                        brand,
                        opts.clone(),
                        records,
                        lines,
                        &["A", "C"],
                        false,
                        false,
                    )
                })
            };
            let (_, packs) = run(&[], made_under);
            let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
            let ((fared, warm), (_, fresh)) = (run(&packs, read_under), run(&[], read_under));
            let what = format!("made under {made_under:?}, read under {read_under:?}");
            h.said(&what, &fared, "", expected);
            h.said(
                &format!("{what}: the packs given back are a fresh run's"),
                &(warm == fresh).to_string(),
                "",
                "true",
            );
        }
    });
}

/// A pattern's candidate set is held as a term's is.
#[test]
fn a_pattern_of_two_candidates_of_one_sort() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} f");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // f : Bool → Nat ; f (true|false) = zero ; f (false|true) = suc zero
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("f", 0), w.name("f", 0));
        let (d, c) = (g.global(base.bool_, at), g.global(base.nat, at));
        let ty = arrow(&mut g, d, c, at);
        for cands in [vec![base.tru, base.fls], vec![base.fls, base.tru]] {
            let first = cands[0];
            let p = g.pat_con(PatHead::Con(cands), Vec::new(), at);
            let mut body = g.constructor_ref(vec![base.zero], at);
            if first == base.fls {
                let s = g.constructor_ref(vec![base.suc], at);
                body = g.app(s, Argument::Explicit(body), at);
            }
            g.clause(
                Lhs::Patterns {
                    pats: vec![ArgPat::explicit(p)],
                    head_parts: vec![at],
                },
                body,
                Vec::new(),
                at,
            );
        }
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("two clauses, true|false and false|true", &came, "malformed");
        let fin = w.finish();
        h.said(
            "M.f in the kernel",
            &kernel_def(&fin, "M.f"),
            "",
            "(the kernel holds no M.f)",
        );
    }
    held("pat_candidates", test);
}

/// No front end declares an item by a written `_`, as no text does. It is shut by the types: a front end comes by a
/// written `_` as a `Blank` alone (`NameTable::underscore` is not public), a `Blank` gives a binder, and that binder has no occurrence to declare by. A record's field
/// takes a binder: there a `_` is a misuse.
#[test]
fn nothing_is_declared_by_a_written_underscore() {
    held("underscore", |h, opts, brand| {
        let src = format!("{BASE} _ R");
        let mut w = World::open(&src, opts.clone(), brand);
        let _ = w.base();
        let at = w.at("_", 0);
        let blank = Blank::at(&mut w.names, at).unwrap();
        h.said(
            "the binder of a written _ has an occurrence to declare by",
            &blank.var().name().is_some().to_string(),
            "",
            "false",
        );
        let mut g = w.b.group(&[], &[]);
        let ty = g.universe(Level::num(0), at);
        g.field_decl(blank.var(), ty, None);
        let (ty, r) = (g.universe(Level::num(1), at), w.name("R", 0));
        let built = g.record(r, Vec::new(), ty);
        let came = w.close(built);
        h.case(
            "a record whose field is a written _",
            &came,
            "misuse:WrongShape",
        );
        // what a text makes of the same
        let checked = antt_elab::session::check_file_with("_ : Type 1\n_ = Type 0\n", opts);
        h.said(
            "the text _ : Type 1 ; _ = Type 0",
            &(checked.stopped.as_ref())
                .map_or("not stopped".to_string(), |e| e.kind.name().to_string()),
            "",
            "Parse",
        );
    });
}

/// A record type with no name, its value and its projection, said through the builder: `record { x : Bool ; y : Nat }`. What the kernel holds is what it
/// holds for the text. A later field's type cites an earlier field by its binder. A field's name is its label: a generated name, or a written `_`, is a misuse.
#[test]
fn a_record_type_with_no_name_is_said_through_the_builder() {
    fn the_type<'t>(w: &mut World<'_, 't>, g: &mut Group<'t>, base: Base, at: Span) -> Node {
        let (x, y) = (w.var("x", 0), w.var("y", 0));
        let fields = vec![(x, g.global(base.bool_, at)), (y, g.global(base.nat, at))];
        g.record_type(fields, at)
    }
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} T x y v x y p r A a D _ U W");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let came = w.define(("T", 0), |w, g, at| {
            (g.universe(Level::num(0), at), the_type(w, g, base, at))
        });
        h.case(
            "T : Type 0 ; T = record { x : Bool ; y : Nat }",
            &came,
            "admitted",
        );
        // the fields in the other order
        let came = w.define(("v", 0), |w, g, at| {
            let (x, y) = (w.name("x", 1), w.name("y", 1));
            let fields = vec![
                (y, g.constructor_ref(vec![base.zero], at)),
                (x, g.constructor_ref(vec![base.tru], at)),
            ];
            (the_type(w, g, base, at), g.record_lit(fields, at))
        });
        h.case("v = record { y = zero ; x = true }", &came, "admitted");
        let v = World::first_id(&came);
        let came = w.define(("p", 0), |w, g, at| {
            let (label, e) = (w.name("y", 1), g.global(v, at));
            (g.global(base.nat, at), g.proj(e, label, at))
        });
        h.case("p : Nat ; p = v.y", &came, "admitted");
        let came = w.define(("r", 0), |_, g, at| {
            let e = g.global(v, at);
            (g.global(base.bool_, at), g.proj_n(e, 0, at))
        });
        h.said(
            "r : Bool ; r = v.0 is turned away",
            &turned_away(&came),
            &words(&came),
            "true",
        );
        // a later field's type cites an earlier field
        let came = w.define(("D", 0), |w, g, at| {
            let (ty, a) = (w.var("A", 0), w.var("a", 0));
            let fields = vec![(ty, g.universe(Level::num(0), at)), (a, g.local(ty, at))];
            (g.universe(Level::num(1), at), g.record_type(fields, at))
        });
        h.case(
            "D : Type 1 ; D = record { A : Type 0 ; a : A }",
            &came,
            "admitted",
        );
        // no field: the unit type
        let came = w.define(("U", 0), |_, g, at| {
            (g.universe(Level::num(0), at), g.record_type(Vec::new(), at))
        });
        h.case("U : Type 0 ; U = record {}", &came, "admitted");
        // a label is a written or a given name
        let came = w.define(("W", 0), |w, g, at| {
            let place = w.at("_", 0);
            let blank = Blank::at(&mut w.names, place).unwrap();
            let ty = g.universe(Level::num(0), at);
            let fields = vec![(blank.var(), ty)];
            (g.universe(Level::num(1), at), g.record_type(fields, at))
        });
        h.case(
            "a field whose label is a written _",
            &came,
            "misuse:WrongShape",
        );
        let fin = w.finish();
        for (name, text) in [
            ("M.T", "Type 0 = {x : M.Bool; y : M.Nat}"),
            ("M.D", "Type 1 = {A : Type 0; a : A}"),
            ("M.U", "Type 0 = {}"),
        ] {
            h.said(name, &kernel_def(&fin, name), "", text);
        }
    }
    held("record_type", test);
}

/// A record's pattern said through the builder: `λ record { y = b ; x = a }. a` at `record { x : Bool ; y : Nat } → Bool`. One label twice, which the scope
/// checker refuses of a text, is the elaborator's to refuse here.
#[test]
fn a_records_pattern_is_said_through_the_builder() {
    fn the_type<'t>(w: &mut World<'_, 't>, g: &mut Group<'t>, base: Base, at: Span) -> Node {
        let (x, y) = (w.var("x", 0), w.var("y", 0));
        let fields = vec![(x, g.global(base.bool_, at)), (y, g.global(base.nat, at))];
        let (dom, cod) = (g.record_type(fields, at), g.global(base.bool_, at));
        arrow(g, dom, cod, at)
    }
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} f x y x y a b c g k m");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // (the last part is `a`, which the body gives back; those before it are `b` and `c`)
        let with = |w: &mut World<'_, 't>, name: &str, labels: &[&str]| -> Came<'t> {
            w.define((name, 0), |w, g, at| {
                let (a, b, c) = (w.var("a", 0), w.var("b", 0), w.var("c", 0));
                let others = [b, c];
                let parts = others[..labels.len() - 1].iter().chain([&a]);
                let fields: Vec<_> = (labels.iter().zip(parts))
                    .map(|(label, part)| (w.name(label, 1), TuplePattern::name(*part)))
                    .collect();
                let body = g.local(a, at);
                (
                    the_type(w, g, base, at),
                    g.lam(vec![LamBind::Record(fields.into())], body, at),
                )
            })
        };
        let came = with(&mut w, "f", &["y", "x"]);
        h.case("f = λ record { y = b ; x = a }. a", &came, "admitted");
        // (every field is there, none is unknown and the body fits, so only the check for a repeated label can refuse this)
        let came = with(&mut w, "g", &["y", "x", "x"]);
        h.said(
            "one label twice is turned away, in words that say so",
            &(turned_away(&came) == "true" && words(&came).contains("stands twice")).to_string(),
            &words(&came),
            "true",
        );
        // (and on the left of a clause)
        let (mut g, at) = (w.b.group(&[], &[]), w.at("m", 0));
        let [a, b, c] = ["a", "b", "c"].map(|x| w.var(x, 0));
        let labels = ["x", "y", "x"].map(|x| w.name(x, 1));
        let whole = g.pat_record(
            Vec::from_iter(labels.into_iter().zip([a, b, c].map(Pat::var))).into(),
            at,
        );
        let lhs = Lhs::Patterns {
            pats: vec![ArgPat::explicit(whole)],
            head_parts: vec![at],
        };
        let (ty, body) = (the_type(&mut w, &mut g, base, at), g.local(a, at));
        g.clause(lhs, body, Vec::new(), at);
        let built = g.function(w.name("m", 0), ty);
        let came = w.close(built);
        h.said(
            "so is one label twice in a clause",
            &(turned_away(&came) == "true" && words(&came).contains("stands twice")).to_string(),
            &words(&came),
            "true",
        );
        let came = with(&mut w, "k", &["x", "y"]);
        h.said(
            "a : Nat where a Bool is wanted is turned away",
            &turned_away(&came),
            &words(&came),
            "true",
        );
    }
    held("record_pattern", test);
}

#[test]
fn a_constructor_of_a_data_type_that_was_not_admitted() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} D c a");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // data D : Bool where c : D  (rejected: its type is no universe)
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("D", 0), w.name("D", 0), w.name("c", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[c], ty);
        let ty = g.global(base.bool_, at);
        let built = g.data(d, Vec::new(), ty);
        let came = w.close(built);
        h.case(
            "(the data type that is rejected)",
            &came,
            "rejected:ExpectedType",
        );
        let Came::Back(s) = &came else { unreachable!() };
        let con = s.minted[1].1;
        let came = w.define(("a", 0), |_, g, at| {
            (g.global(base.bool_, at), g.constructor_ref(vec![con], at))
        });
        h.case(
            "its constructor, alone in the set, where a Bool is expected",
            &came,
            "rejected:ConstructorOfWrongType",
        );
    }
    held("constructor_unadmitted", test);
}

#[test]
fn one_block_whose_level_the_group_does_not_list_is_refused() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} l1 t");
        let mut w = World::open(&src, opts, brand);
        let _ = w.base();
        let (l1, at) = (w.name("l1", 0), w.at("l1", 0));
        let m1 =
            w.b.module_group(&[l1])
                .module_header(Vec::new(), at)
                .unwrap();
        let mut g = w.b.group(&[], &[&m1]);
        let (at, own) = (w.at("t", 0), w.name("t", 0));
        let (ty, body) = (g.universe(Level::num(1), at), g.universe(Level::num(0), at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "one block of one level parameter, a group that lists none",
            &came,
            "malformed",
        );
    }
    held("block_levels_control", test);
}

/// One run that records `double`, its recursive call made from the declaring occurrence or from a second
/// `NameRef` minted at the very same place.
fn recorded_double(
    brand: Brand<'_>,
    opts: CheckOptions,
    earlier: &[&[u8]],
    second: bool,
) -> (String, Vec<Vec<u8>>) {
    let src = format!("{BASE} double n");
    let mut lib = MemoryModules(Default::default());
    let records = Records { earlier };
    let entry = Entry::open_recording("M", &[], &mut lib, opts, records).expect("the entry opens");
    let mut w = World::over(&src, entry, brand);
    let base = w.base();
    let came = double(&mut w, base, |w, own| match second {
        true => w.name("double", 0),
        false => own,
    });
    let fared = verdict(&came);
    let fin = w.finish();
    let packs = (fin.records.into_iter())
        .map(|r| r.bytes.expect("the pack reads back"))
        .collect();
    (fared, packs)
}

/// The elaborator finds a sibling by its TOKEN. (A group's key held it by its TEXT alone.)
#[test]
fn a_sibling_by_another_token_fares_alike_with_and_without_records() {
    held("records_sibling", |h, opts, _| {
        let (fared, packs) = branded(|brand| recorded_double(brand, opts.clone(), &[], false));
        h.said(
            "run 1, no records, the declaring occurrence",
            &fared,
            "",
            "admitted",
        );
        let slices: Vec<&[u8]> = packs.iter().map(|p| &p[..]).collect();
        let (fresh, _) = branded(|brand| recorded_double(brand, opts.clone(), &[], true));
        h.said(
            "no records, a second token at the same place",
            &fresh,
            "",
            "malformed",
        );
        let (with, _) = branded(|brand| recorded_double(brand, opts, &slices, true));
        h.said(
            "run 1's records, a second token at the same place",
            &with,
            "",
            "malformed",
        );
    });
}

/// No check reads the text under a use of a local variable: a clause whose whole body is `elim y [ ]`
/// on one of its own pattern variables is admitted whatever word stands at `y`'s place.
#[test]
fn an_empty_elim_on_a_pattern_variable_whose_use_stands_at_another_place() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} f y g z z _ _");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let bottom = w.entry.prelude().named("⊥")[0].global;
        for (what, word, var, use_at) in [
            (
                "the use at a place that holds the variable's name",
                "g",
                "z",
                ("z", 1),
            ),
            (
                "the use at a place that holds another word",
                "f",
                "y",
                ("f", 0),
            ),
        ] {
            // word : Bool → ⊥ → Bool ; word true var = elim var [ ] ; word false _ = true
            let mut g = w.b.group(&[], &[]);
            let (at, own) = (w.at(word, 0), w.name(word, 0));
            let (d, c) = (g.global(bottom, at), g.global(base.bool_, at));
            let cod = arrow(&mut g, d, c, at);
            let dom = g.global(base.bool_, at);
            let ty = arrow(&mut g, dom, cod, at);
            let y = w.var(var, 0);
            let scrut = g.local(y, w.at(use_at.0, use_at.1));
            let body = g.elim(Some(scrut), Vec::new(), Vec::new(), at);
            let t = g.pat_con(PatHead::Con(vec![base.tru]), Vec::new(), at);
            g.clause(
                Lhs::Patterns {
                    pats: vec![ArgPat::explicit(t), ArgPat::explicit(Pat::var(y))],
                    head_parts: vec![at],
                },
                body,
                Vec::new(),
                at,
            );
            let f = g.pat_con(PatHead::Con(vec![base.fls]), Vec::new(), at);
            let blank =
                Blank::at(&mut w.names, place(&src, "_", usize::from(word == "f"))).unwrap();
            let body = g.constructor_ref(vec![base.tru], at);
            g.clause(
                Lhs::Patterns {
                    pats: vec![ArgPat::explicit(f), ArgPat::explicit(Pat::anon(blank))],
                    head_parts: vec![at],
                },
                body,
                Vec::new(),
                at,
            );
            let built = g.function(own, ty);
            let came = w.close(built);
            h.case(what, &came, "admitted");
            if verdict(&came) == "panic" {
                return;
            }
        }
    }
    held("empty_elim", test);
}

#[test]
fn binders_of_one_spelling_in_one_telescope_and_a_misplaced_implicit() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c d x x y y A");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // a : (x : Bool) (x : Nat) → Nat ; a = λ y y. (the second y)
        let came = w.define(("a", 0), |w, g, at| {
            let (x0, x1, y0, y1) = (w.var("x", 0), w.var("x", 1), w.var("y", 0), w.var("y", 1));
            let (b, n, c) = (
                g.global(base.bool_, at),
                g.global(base.nat, at),
                g.global(base.nat, at),
            );
            let ty = g.pi(vec![named(x0, b), named(x1, n)], c, at);
            let body = g.local(y1, at);
            (
                ty,
                g.lam(vec![LamBind::Name(y0), LamBind::Name(y1)], body, at),
            )
        });
        h.case(
            "one spelling twice in a telescope and in a λ",
            &came,
            "admitted",
        );
        // b : ({A : Type 0} → Bool) → Bool
        let came = w.define(("b", 0), |w, g, at| {
            let a = w.var("A", 0);
            let (u, c) = (g.universe(Level::num(0), at), g.global(base.bool_, at));
            let inner = g.pi(
                vec![Bind::Named {
                    name: a,
                    kind: BinderKind::Implicit,
                    ty: u,
                }],
                c,
                at,
            );
            let c = g.global(base.bool_, at);
            let ty = arrow(g, inner, c, at);
            let x = w.var("x", 0);
            let t = g.constructor_ref(vec![base.tru], at);
            (ty, g.lam(vec![LamBind::Name(x)], t, at))
        });
        h.case(
            "an implicit binder inside a domain",
            &came,
            "rejected:Unsupported",
        );
        // c : Bool ; c = absurd {y = Bool}: a label that is no implicit of the head
        let absurd = w.entry.prelude().named("absurd")[0].global;
        let came = w.define(("c", 0), |w, g, at| {
            let label = w.name("y", 0);
            let (f, b) = (g.global(absurd, at), g.global(base.bool_, at));
            let t = g.app(f, Argument::Named(label, b), at);
            (g.global(base.bool_, at), t)
        });
        println!(
            "VERDICT telescopes | a label that is no implicit of the head | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is turned away", &turned_away(&came), "", "true");
    }
    held("telescopes", test);
}

#[test]
fn labels_of_a_record_literal_and_of_a_projection_are_the_elaborators_to_refuse() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} P fst a b c d snd fst p");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // record P : Type 0 where fst : Bool
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("P", 0), w.name("P", 0));
        let (f, ty) = (w.var("fst", 0), g.global(base.bool_, at));
        g.field_decl(f, ty, None);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let p = World::admitted(w.close(built))[0];
        let lit = |w: &mut World<'_, 't>, word: &str, labels: &[(&str, usize)]| -> Came<'t> {
            let labels: Vec<NameRef<'t>> = labels.iter().map(|l| w.name(l.0, l.1)).collect();
            w.define((word, 0), |_, g, at| {
                let mut fields = Vec::new();
                for l in labels {
                    fields.push((l, g.constructor_ref(vec![base.tru], at)));
                }
                (g.global(p, at), g.record_lit(fields, at))
            })
        };
        let came = lit(&mut w, "a", &[("fst", 1)]);
        h.case("(the record's own label: the control)", &came, "admitted");
        let whole = World::first_id(&came);
        let came = lit(&mut w, "b", &[("snd", 0)]);
        println!(
            "VERDICT labels | a label that is no field | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is turned away", &turned_away(&came), "", "true");
        let came = lit(&mut w, "c", &[("fst", 1), ("fst", 1)]);
        println!(
            "VERDICT labels | one label twice | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is turned away", &turned_away(&came), "", "true");
        let came = w.define(("d", 0), |w, g, at| {
            let label = w.name("snd", 0);
            let e = g.global(whole, at);
            (g.global(base.bool_, at), g.proj(e, label, at))
        });
        println!(
            "VERDICT labels | a projection by a label that is no field | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is turned away", &turned_away(&came), "", "true");
    }
    held("labels", test);
}

#[test]
fn a_sort_named_by_another_token_in_a_constructors_type() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} D c");
        let mut w = World::open(&src, opts, brand);
        let _ = w.base();
        // data D : Type 0 where c : D, the D of c's type a second token minted at the same place
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("D", 0), w.name("D", 0), w.name("c", 0));
        let again = w.name("D", 0);
        let ty = g.sibling(again, at);
        g.constructor_decl(&[c], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let came = w.close(built);
        h.case("the sort by a second token", &came, "malformed");
    }
    held("sibling_sort", test);
}

#[test]
fn the_kernels_own_kan_definitions_have_no_row() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let w = World::open("x", opts, brand);
        let rows: Vec<String> = (0..w.rows())
            .map(|k| w.entry.global(GlobalId(k)).unwrap().name.clone())
            .collect();
        h.said(
            "rows whose name holds a colon",
            &rows.iter().filter(|n| n.contains(':')).count().to_string(),
            "",
            "0",
        );
        h.said(
            "rows named Fiber, IsContr or Equiv",
            &(rows.iter())
                .filter(|n| ["Fiber", "IsContr", "Equiv"].contains(&n.as_str()))
                .count()
                .to_string(),
            "",
            "3",
        );
        let fin = w.finish();
        let own: Vec<String> = (fin.globals.defs().iter().flatten())
            .map(|d| d.name.to_string())
            .filter(|n| n.contains(':'))
            .collect();
        h.said(
            "the kernel's definitions whose name holds a colon",
            &own.len().to_string(),
            &format!("{own:?}"),
            "4",
        );
    }
    held("kernel_four", test);
}

// ------------------------------------------------------------------------------ two declared names of one text
//
// Two of a group's declared names can share a text: `go` under two clauses, or twice in one `where`
// block. The elaborator tells them apart by their tokens, so a group's key does too. Each test here
// builds two trees over one text that differ only in which token a mention is by, and holds that
// the second fares with the first's records as it fares without.

/// `own : Nat → Nat ; own zero = zero ; own (suc v) = call v`, as a `where`-function.
fn where_go<'t>(
    w: &mut World<'_, 't>,
    base: Base,
    own: NameRef<'t>,
    call: NameRef<'t>,
    v: Var<'t>,
    at: Span,
) -> antt_elab::build::WhereFunction<'t> {
    let mut g = w.b.group(&[], &[]);
    let (d, c) = (g.global(base.nat, at), g.global(base.nat, at));
    let ty = arrow(&mut g, d, c, at);
    let lhs = |p| Lhs::Patterns {
        pats: vec![ArgPat::explicit(p)],
        head_parts: vec![at],
    };
    let p = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
    let body = g.constructor_ref(vec![base.zero], at);
    g.clause(lhs(p), body, Vec::new(), at);
    let p = g.pat_con(
        PatHead::Con(vec![base.suc]),
        vec![ArgPat::explicit(Pat::var(v))],
        at,
    );
    let (f, x) = (g.sibling(call, at), g.local(v, at));
    let t = g.app(f, Argument::Explicit(x), at);
    g.clause(lhs(p), t, Vec::new(), at);
    g.where_function(own, ty).unwrap()
}

/// What a recording run over `src` gives: how the one group that `build` makes fared, with the kernel's
/// definition `M.<name>` if there is one, and the run's packs.
fn recorded_group<'t>(
    brand: Brand<'t>,
    opts: CheckOptions,
    earlier: &[&[u8]],
    src: &str,
    name: &str,
    build: impl FnOnce(&mut World<'_, 't>, Base) -> Result<Built<'t>, Misuse>,
) -> (String, Vec<Vec<u8>>) {
    let mut lib = MemoryModules(Default::default());
    let records = Records { earlier };
    let entry = Entry::open_recording("M", &[], &mut lib, opts, records).expect("the entry opens");
    let mut w = World::over(src, entry, brand);
    let base = w.base();
    let built = build(&mut w, base);
    let came = w.close(built);
    let fared = verdict(&came);
    let fin = w.finish();
    let held = kernel_def(&fin, &format!("M.{name}"));
    let packs = (fin.records.into_iter())
        .map(|r| r.bytes.expect("the pack reads back"))
        .collect();
    (format!("{fared}; {held}"), packs)
}

/// `f zero = go zero where go … ; f (suc m) = go m where go …`: the second `go` calls itself, or
/// (`crossed`) the first clause's.
fn two_gos<'t>(w: &mut World<'_, 't>, base: Base, crossed: bool) -> Result<Built<'t>, Misuse> {
    let (go0, go1) = (w.name("go", 0), w.name("go", 1));
    let (n, k, m) = (w.var("n", 0), w.var("k", 0), w.var("m", 0));
    let (a0, a1) = (w.at("go", 0), w.at("go", 1));
    let w0 = where_go(w, base, go0, go0, n, a0);
    let w1 = where_go(w, base, go1, if crossed { go0 } else { go1 }, k, a1);
    let mut g = w.b.group(&[], &[]);
    let (at, own) = (w.at("f", 0), w.name("f", 0));
    let (d, c) = (g.global(base.nat, at), g.global(base.nat, at));
    let ty = arrow(&mut g, d, c, at);
    let lhs = |p| Lhs::Patterns {
        pats: vec![ArgPat::explicit(p)],
        head_parts: vec![at],
    };
    let p = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
    let (f, x) = (g.where_ref(go0, a0), g.constructor_ref(vec![base.zero], a0));
    let body = g.app(f, Argument::Explicit(x), a0);
    g.clause(lhs(p), body, vec![w0], w.at("c1", 0));
    let p = g.pat_con(
        PatHead::Con(vec![base.suc]),
        vec![ArgPat::explicit(Pat::var(m))],
        at,
    );
    let (f, x) = (g.where_ref(go1, a1), g.local(m, a1));
    let body = g.app(f, Argument::Explicit(x), a1);
    g.clause(lhs(p), body, vec![w1], w.at("c2", 0));
    g.function(own, ty)
}

#[test]
fn a_where_function_called_by_the_token_of_another_of_its_text() {
    held("two_gos", |h, opts, _| {
        let src = format!("{BASE} f m go n go k c1 c2");
        let run = |earlier: &[&[u8]], crossed| {
            branded(|brand| {
                recorded_group(brand, opts.clone(), earlier, &src, "f", |w, base| {
                    two_gos(w, base, crossed)
                })
            })
        };
        let (honest, packs) = run(&[], false);
        let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
        h.said(
            "each go calls itself: admitted",
            &honest.starts_with("admitted;").to_string(),
            &honest,
            "true",
        );
        let (without, _) = run(&[], true);
        h.said(
            "the second go calls the first clause's: refused as malformed",
            &without.starts_with("malformed;").to_string(),
            &without,
            "true",
        );
        h.said(
            "the same with the first run's records",
            &run(&packs, true).0,
            "",
            &without,
        );
        h.said(
            "(the first tree with its own records)",
            &run(&packs, false).0,
            "",
            &honest,
        );
    });
}

/// A group's declared names are its `where`-functions' at ANY depth.
#[test]
fn a_where_function_of_a_where_function_calls_itself() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} h go inner n");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let (inner, go, own) = (w.name("inner", 0), w.name("go", 0), w.name("h", 0));
        let (n, at) = (w.var("n", 0), w.at("h", 0));
        let inner_fn = where_go(&mut w, base, inner, inner, n, at);
        let mut wheres = vec![inner_fn];
        // go : Nat → Nat = inner where inner … ; then h : Nat → Nat = go where go …
        for (name, mention) in [(Some(go), inner), (None, go)] {
            let mut g = w.b.group(&[], &[]);
            let (d, c) = (g.global(base.nat, at), g.global(base.nat, at));
            let ty = arrow(&mut g, d, c, at);
            let body = g.where_ref(mention, at);
            g.clause(Lhs::Alias, body, std::mem::take(&mut wheres), at);
            match name {
                Some(name) => wheres.push(g.where_function(name, ty).unwrap()),
                None => {
                    let built = g.function(own, ty);
                    let came = w.close(built);
                    h.case(
                        "h = go where go = inner where inner calls itself",
                        &came,
                        "admitted",
                    );
                }
            }
        }
    }
    held("nested_where", test);
}

/// `h = go where go : Nat = zero ; go : Nat = suc zero`: the body names the first or the second.
fn twin_wheres<'t>(w: &mut World<'_, 't>, base: Base, second: bool) -> Result<Built<'t>, Misuse> {
    let (go0, go1) = (w.name("go", 0), w.name("go", 1));
    let (a0, a1) = (w.at("go", 0), w.at("go", 1));
    let mut g0 = w.b.group(&[], &[]);
    let (ty, body) = (
        g0.global(base.nat, a0),
        g0.constructor_ref(vec![base.zero], a0),
    );
    g0.clause(Lhs::Alias, body, Vec::new(), a0);
    let w0 = g0.where_function(go0, ty).unwrap();
    let mut g1 = w.b.group(&[], &[]);
    let ty = g1.global(base.nat, a1);
    let (s, z) = (
        g1.constructor_ref(vec![base.suc], a1),
        g1.constructor_ref(vec![base.zero], a1),
    );
    let body = g1.app(s, Argument::Explicit(z), a1);
    g1.clause(Lhs::Alias, body, Vec::new(), a1);
    let w1 = g1.where_function(go1, ty).unwrap();
    let mut g = w.b.group(&[], &[]);
    let (at, own) = (w.at("h", 0), w.name("h", 0));
    let ty = g.global(base.nat, at);
    let body = g.where_ref(if second { go1 } else { go0 }, at);
    g.clause(Lhs::Alias, body, vec![w0, w1], at);
    g.function(own, ty)
}

#[test]
fn two_where_functions_of_one_text_in_one_clause() {
    held("twin_wheres", |h, opts, _| {
        let src = format!("{BASE} h go go");
        let run = |earlier: &[&[u8]], second| {
            branded(|brand| {
                recorded_group(brand, opts.clone(), earlier, &src, "h", |w, base| {
                    twin_wheres(w, base, second)
                })
            })
        };
        let (first, packs) = run(&[], false);
        let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
        let (second, _) = run(&[], true);
        h.said(
            "the body names the first",
            &first,
            "",
            "admitted; M.Nat = M.h.@where.go",
        );
        h.said(
            "the body names the second",
            &second,
            "",
            "admitted; M.Nat = M.h.@where.go.@again-2",
        );
        h.said(
            "the second, with the first run's records",
            &run(&packs, true).0,
            "",
            &second,
        );
    });
}

/// `h = go where go … ; go …`, each `go` recursive. Mode 0: ONE `NameRef` declares both and makes every
/// mention. Mode 1: two, and every mention is by the first's. Mode 2: two, every mention by the second's.
fn one_name_ref_twice<'t>(
    w: &mut World<'_, 't>,
    base: Base,
    mode: u8,
) -> Result<Built<'t>, Misuse> {
    let t0 = w.name("go", 0);
    let t1 = if mode == 0 { t0 } else { w.name("go", 1) };
    let mention = if mode == 2 { t1 } else { t0 };
    let (n, k) = (w.var("n", 0), w.var("k", 0));
    let at = w.at("go", 0);
    let w0 = where_go(w, base, t0, mention, n, at);
    let w1 = where_go(w, base, t1, mention, k, at);
    let mut g = w.b.group(&[], &[]);
    let (ah, own) = (w.at("h", 0), w.name("h", 0));
    let (d, c) = (g.global(base.nat, ah), g.global(base.nat, ah));
    let ty = arrow(&mut g, d, c, ah);
    let body = g.where_ref(mention, at);
    let whole = Span::new(ah.start as usize, w.at("zz", 0).end as usize);
    g.clause(Lhs::Alias, body, vec![w0, w1], whole);
    g.function(own, ty)
}

#[test]
fn one_name_ref_that_declares_two_where_functions() {
    held("one_name_ref_twice", |h, opts, _| {
        let src = format!("{BASE} h go go n k zz");
        let run = |earlier: &[&[u8]], mode| {
            branded(|brand| {
                recorded_group(brand, opts.clone(), earlier, &src, "h", |w, base| {
                    one_name_ref_twice(w, base, mode)
                })
            })
        };
        let (one, packs) = run(&[], 0);
        println!("VERDICT one_name_ref_twice | one NameRef for both | {one} |");
        let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
        for mode in [1, 2] {
            let (without, _) = run(&[], mode);
            h.said(
                &format!(
                    "two NameRefs, mode {mode}, with the one-NameRef run's records as without"
                ),
                &run(&packs, mode).0,
                "",
                &without,
            );
        }
    });
}

// ------------------------------------------------------------------------------ what becomes of a written reference

/// What becomes of a reference that a front end writes in one place and nowhere else.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Fate {
    /// It is in the kernel's term: the declaration's `depends_on_holes` names this hole.
    Kept(&'static str),
    /// It was compared, or passed over, and is not in the kernel's term: the list is empty.
    Dropped,
    /// The declaration is refused for it, so there is no term.
    Refused,
}

/// `a : Bool = ?` and `T : Type 0 = ?`, and over each a name that COMPUTES to something clean:
/// `Bool' = first Bool T` is `Bool`, and `idh x = pick x a` is `x`. So either can be written wherever
/// `Bool`, or the argument itself, would do, and only a term that KEEPS it rests on the hole.
#[derive(Clone, Copy)]
struct OverHoles {
    base: Base,
    first: GlobalId,
    a: GlobalId,
    t: GlobalId,
    bool2: GlobalId,
    idh: GlobalId,
}

fn two_vars<'t>(w: &mut World<'_, 't>, x: &str, y: &str, at: Span) -> (Lhs<'t>, Var<'t>) {
    let (x, y) = (w.var(x, 0), w.var(y, 0));
    let pats = vec![ArgPat::explicit(Pat::var(x)), ArgPat::explicit(Pat::var(y))];
    (
        Lhs::Patterns {
            pats,
            head_parts: vec![at],
        },
        x,
    )
}

fn over_holes<'t>(w: &mut World<'_, 't>) -> OverHoles {
    let base = w.base();
    // pick : Bool → Bool → Bool ; pick x y = x      first : Type 0 → Type 0 → Type 0 ; first A B = A
    let mut ids = Vec::new();
    for (name, x, y, of_types) in [("pick", "px", "py", false), ("first", "fA", "fB", true)] {
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at(name, 0), w.name(name, 0));
        let part = |g: &mut Group<'t>| match of_types {
            true => g.universe(Level::num(0), at),
            false => g.global(base.bool_, at),
        };
        let (d1, d2, c) = (part(&mut g), part(&mut g), part(&mut g));
        let inner = arrow(&mut g, d2, c, at);
        let ty = arrow(&mut g, d1, inner, at);
        let (lhs, x) = two_vars(w, x, y, at);
        let body = g.local(x, at);
        g.clause(lhs, body, Vec::new(), at);
        let built = g.function(own, ty);
        ids.push(World::admitted(w.close(built))[0]);
    }
    let (pick, first) = (ids[0], ids[1]);
    let a = World::first_id(&w.define(("a", 0), |_, g, at| {
        (g.global(base.bool_, at), g.hole(None, None, at))
    }));
    let t = World::first_id(&w.define(("T", 0), |_, g, at| {
        (g.universe(Level::num(0), at), g.hole(None, None, at))
    }));
    let bool2 = World::first_id(&w.define(("Bool'", 0), |_, g, at| {
        let (f, x, y) = (
            g.global(first, at),
            g.global(base.bool_, at),
            g.global(t, at),
        );
        let fx = g.app(f, Argument::Explicit(x), at);
        (
            g.universe(Level::num(0), at),
            g.app(fx, Argument::Explicit(y), at),
        )
    }));
    // idh : Bool → Bool ; idh x = pick x a
    let mut g = w.b.group(&[], &[]);
    let (at, own) = (w.at("idh", 0), w.name("idh", 0));
    let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
    let ty = arrow(&mut g, d, c, at);
    let x = w.var("ix", 0);
    let (f, x1, y1) = (g.global(pick, at), g.local(x, at), g.global(a, at));
    let fx = g.app(f, Argument::Explicit(x1), at);
    let body = g.app(fx, Argument::Explicit(y1), at);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(Pat::var(x))],
        head_parts: vec![at],
    };
    g.clause(lhs, body, Vec::new(), at);
    let built = g.function(own, ty);
    let idh = World::first_id(&w.close(built));
    OverHoles {
        base,
        first,
        a,
        t,
        bool2,
        idh,
    }
}

/// The report of `name` in what came back, held to `want`. One line is printed for each case.
fn fate<'t>(
    seen: &mut Seen,
    entry: &Entry<'t>,
    case: &str,
    came: &Came<'t>,
    name: &str,
    want: Fate,
) {
    let unlike = &mut seen.unlike;
    let Came::Back(s) = came else {
        unlike.push(format!(
            "{case}: nothing came back: {} {}",
            verdict(came),
            words(came)
        ));
        return;
    };
    let Some(d) = s.reports.iter().find(|d| d.name == name) else {
        unlike.push(format!(
            "{case}: no report of {name}: {} {}",
            verdict(came),
            words(came)
        ));
        return;
    };
    let is = match want {
        Fate::Kept(hole) => d.depends_on_holes == [hole],
        Fate::Dropped => d.depends_on_holes.is_empty(),
        Fate::Refused => matches!(d.status, antt_elab::session::Status::Rejected),
    };
    println!(
        "VERDICT kept | {case} | {name}: {:?}, rests on {:?} | wanted {want:?}",
        d.status, d.depends_on_holes
    );
    let stands = matches!(d.status, antt_elab::session::Status::Admitted) || d.assumed;
    if !is || (!stands && want != Fate::Refused) {
        unlike.push(format!(
            "{case}: {name} is {:?} with {:?}, wanted {want:?}: {}",
            d.status,
            d.depends_on_holes,
            words(came)
        ));
    }
    seen.views
        .extend(entry.kernel_views(&s.reports).into_iter().flatten());
}

/// What [`fate`] gathers: the cases that came out otherwise than wanted, and the kernel's view of
/// each case's reports ([`Entry::kernel_views`], asked right after the case's `submit`).
#[derive(Default)]
struct Seen {
    unlike: Vec<String>,
    views: Vec<antt_elab::report::KernelView>,
}

/// RATTLE'S MAINTAINERS ARE TOLD BEFORE THIS TEST HAS TO CHANGE, with the form and the text. Its words are in
/// what the kernel holds, item by item.
#[test]
fn a_reference_written_in_one_place_alone_is_kept_or_is_known_to_be_dropped() {
    fn test<'t>(_: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let words: Vec<String> = (0..40)
            .flat_map(|k| [format!("t{k}"), format!("x{k}"), format!("y{k}")])
            .collect();
        let src = format!(
            "{BASE} pick px py first fA fB a T Bool' idh ix const cx cy P p q p q p mk L A lx nil A Vx vc Wx wc R rx rf S sf D dx dc E ec In i0 i1 iy Out o o2 D1 z1 D2 z2 w2 _ List lnil lcons lA t19A t19x t19xs t20A t20x t20xs t21y t22f t22fn t22t t22tn Bx bx pickN pn pm Vc vnil vcons vk t24n t24k t24x t24xs EqN rflN ex t25zm t25zn t25sm t25sn t25k f go {}",
            words.join(" ")
        );
        let mut w = World::open(
            &src,
            CheckOptions {
                allow_holes: true,
                ..opts
            },
            brand,
        );
        let k = over_holes(&mut w);
        let base = k.base;
        let mut seen = Seen::default();
        let u = &mut seen;
        let idh_true = |g: &mut Group<'t>, at: Span| {
            let (f, x) = (g.global(k.idh, at), g.constructor_ref(vec![base.tru], at));
            g.app(f, Argument::Explicit(x), at)
        };
        // ---- a definition's declared type, and its body
        let came = w.define(("t0", 0), |_, g, at| {
            (g.global(k.bool2, at), g.constructor_ref(vec![base.tru], at))
        });
        fate(
            u,
            &w.entry,
            "a definition's declared type",
            &came,
            "t0",
            Fate::Kept("T"),
        );
        let came = w.define(("t1", 0), |_, g, at| {
            (g.global(base.bool_, at), idh_true(g, at))
        });
        fate(
            u,
            &w.entry,
            "global, as the head of an application in a body",
            &came,
            "t1",
            Fate::Kept("a"),
        );
        // ---- app: an explicit argument that the function throws away
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("const", 0), w.name("const", 0));
        let (d1, d2, c) = (
            g.global(base.bool_, at),
            g.global(base.bool_, at),
            g.global(base.bool_, at),
        );
        let inner = arrow(&mut g, d2, c, at);
        let ty = arrow(&mut g, d1, inner, at);
        let (lhs, x) = two_vars(&mut w, "cx", "cy", at);
        let body = g.local(x, at);
        g.clause(lhs, body, Vec::new(), at);
        let built = g.function(own, ty);
        let konst = World::admitted(w.close(built))[0];
        let came = w.define(("t2", 0), |_, g, at| {
            let (f, x) = (g.global(konst, at), g.constructor_ref(vec![base.tru], at));
            let fx = g.app(f, Argument::Explicit(x), at);
            let y = idh_true(g, at);
            (
                g.global(base.bool_, at),
                g.app(fx, Argument::Explicit(y), at),
            )
        });
        fate(
            u,
            &w.entry,
            "app: an explicit argument",
            &came,
            "t2",
            Fate::Kept("a"),
        );
        // ---- app: a named argument.  data L {A : Type 0} (lx : A) : Type 0 where nil : L lx
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("L", 0), w.name("L", 0), w.name("nil", 0));
        let (pa, px) = (w.var("A", 0), w.var("lx", 0));
        let (head, arg) = (g.sibling(d, at), g.local(px, at));
        let ty = g.app(head, Argument::Explicit(arg), at);
        g.constructor_decl(&[c], ty);
        let (ta, tx) = (g.universe(Level::num(0), at), g.local(pa, at));
        let params = vec![
            Bind::Named {
                name: pa,
                kind: BinderKind::Implicit,
                ty: ta,
            },
            named(px, tx),
        ];
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, params, ty);
        let l = World::admitted(w.close(built))[0];
        let label = w.name("A", 1);
        let came = w.define(("t3", 0), |_, g, at| {
            let (f, x) = (g.global(l, at), g.global(k.bool2, at));
            let fx = g.app(f, Argument::Named(label, x), at);
            let y = g.constructor_ref(vec![base.tru], at);
            (
                g.universe(Level::num(0), at),
                g.app(fx, Argument::Explicit(y), at),
            )
        });
        fate(
            u,
            &w.entry,
            "app: a named argument",
            &came,
            "t3",
            Fate::Kept("T"),
        );
        // ---- pi: a named and an unnamed domain, and the codomain
        let x = w.var("x4", 0);
        let came = w.define(("t4", 0), |_, g, at| {
            let (d, c) = (g.global(k.bool2, at), g.global(base.bool_, at));
            (
                g.universe(Level::num(0), at),
                g.pi(vec![named(x, d)], c, at),
            )
        });
        fate(
            u,
            &w.entry,
            "pi: a named domain",
            &came,
            "t4",
            Fate::Kept("T"),
        );
        let came = w.define(("t5", 0), |_, g, at| {
            let (d, c) = (g.global(k.bool2, at), g.global(base.bool_, at));
            (g.universe(Level::num(0), at), arrow(g, d, c, at))
        });
        fate(
            u,
            &w.entry,
            "pi: an unnamed domain",
            &came,
            "t5",
            Fate::Kept("T"),
        );
        let came = w.define(("t6", 0), |_, g, at| {
            let (d, c) = (g.global(base.bool_, at), g.global(k.bool2, at));
            (g.universe(Level::num(0), at), arrow(g, d, c, at))
        });
        fate(
            u,
            &w.entry,
            "pi: the codomain",
            &came,
            "t6",
            Fate::Kept("T"),
        );
        // ---- record P : Type 0 where p q : Bool ; a literal's field ; what a projection is taken of
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("P", 0), w.name("P", 0));
        for f in ["p", "q"] {
            let (f, ty) = (w.var(f, 0), g.global(base.bool_, at));
            g.field_decl(f, ty, None);
        }
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let p = World::admitted(w.close(built))[0];
        let (lp, lq) = (w.name("p", 1), w.name("q", 1));
        let came = w.define(("mk", 0), |_, g, at| {
            let fields = vec![
                (lp, g.constructor_ref(vec![base.tru], at)),
                (lq, idh_true(g, at)),
            ];
            (g.global(p, at), g.record_lit(fields, at))
        });
        fate(
            u,
            &w.entry,
            "record_lit: a field's value",
            &came,
            "mk",
            Fate::Kept("a"),
        );
        let mk = World::first_id(&came);
        let lp = w.name("p", 2);
        let came = w.define(("t7", 0), |_, g, at| {
            let e = g.global(mk, at);
            (g.global(base.bool_, at), g.proj(e, lp, at))
        });
        fate(
            u,
            &w.entry,
            "proj: what the projection is taken of (the other field rests on the hole)",
            &came,
            "t7",
            Fate::Kept("a"),
        );
        // ---- lam
        let to_bool = |g: &mut Group<'t>, at: Span| {
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            arrow(g, d, c, at)
        };
        let x = w.var("x8", 0);
        let came = w.define(("t8", 0), |_, g, at| {
            let (f, v) = (g.global(k.idh, at), g.local(x, at));
            let body = g.app(f, Argument::Explicit(v), at);
            (to_bool(g, at), g.lam(vec![LamBind::Name(x)], body, at))
        });
        fate(
            u,
            &w.entry,
            "lam, Name: the body",
            &came,
            "t8",
            Fate::Kept("a"),
        );
        let blank = Blank::at(&mut w.names, place(&src, "_", 0)).unwrap();
        let came = w.define(("t9", 0), |_, g, at| {
            let body = idh_true(g, at);
            (to_bool(g, at), g.lam(vec![LamBind::Anon(blank)], body, at))
        });
        fate(
            u,
            &w.entry,
            "lam, Anon: the body",
            &came,
            "t9",
            Fate::Kept("a"),
        );
        let x = w.var("x10", 0);
        let came = w.define(("t10", 0), |_, g, at| {
            let (ann, body) = (g.global(k.bool2, at), g.local(x, at));
            (
                to_bool(g, at),
                g.lam(vec![LamBind::Typed { name: x, ty: ann }], body, at),
            )
        });
        fate(
            u,
            &w.entry,
            "lam, Typed: the binder's type, in a body (kept)",
            &came,
            "t10",
            Fate::Kept("T"),
        );
        let (x, y) = (w.var("x11", 0), w.var("y11", 0));
        let came = w.define(("t11", 0), |_, g, at| {
            let (ann, body) = (g.global(k.bool2, at), g.local(y, at));
            let inner = to_bool(g, at);
            let d = g.global(base.bool_, at);
            let ty = arrow(g, d, inner, at);
            (
                ty,
                g.lam(
                    vec![
                        LamBind::Typed { name: x, ty: ann },
                        LamBind::TypedAgain { name: y },
                    ],
                    body,
                    at,
                ),
            )
        });
        fate(
            u,
            &w.entry,
            "lam, Typed and TypedAgain: the binders' type, in a body",
            &came,
            "t11",
            Fate::Kept("T"),
        );
        // ---- a hole as the whole body: the declared type is what the kernel holds
        let came = w.define(("t12", 0), |_, g, at| {
            (g.global(k.bool2, at), g.hole(None, None, at))
        });
        fate(
            u,
            &w.entry,
            "a hole as the whole body: the declared type",
            &came,
            "t12",
            Fate::Kept("T"),
        );
        // ---- written clauses: a clause's body ; t13 true = idh true ; t13 false = false
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("t13", 0), w.name("t13", 0));
        let ty = to_bool(&mut g, at);
        let lhs = |p| Lhs::Patterns {
            pats: vec![ArgPat::explicit(p)],
            head_parts: vec![at],
        };
        let pt = g.pat_con(PatHead::Con(vec![base.tru]), Vec::new(), at);
        let body = idh_true(&mut g, at);
        g.clause(lhs(pt), body, Vec::new(), at);
        let pf = g.pat_con(PatHead::Con(vec![base.fls]), Vec::new(), at);
        let body = g.constructor_ref(vec![base.fls], at);
        g.clause(lhs(pf), body, Vec::new(), w.at("x13", 0));
        let built = g.function(own, ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "a clause's body, under a constructor pattern",
            &came,
            "t13",
            Fate::Kept("a"),
        );
        // ---- sibling: t14 zero = idh true ; t14 (suc n) = t14 n
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("t14", 0), w.name("t14", 0));
        let (d, c) = (g.global(base.nat, at), g.global(base.bool_, at));
        let ty = arrow(&mut g, d, c, at);
        let pz = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
        let body = idh_true(&mut g, at);
        g.clause(lhs(pz), body, Vec::new(), at);
        let n = w.var("x14", 0);
        let ps = g.pat_con(
            PatHead::Con(vec![base.suc]),
            vec![ArgPat::explicit(Pat::var(n))],
            at,
        );
        let (f, v) = (g.sibling(own, at), g.local(n, at));
        let body = g.app(f, Argument::Explicit(v), at);
        g.clause(lhs(ps), body, Vec::new(), w.at("y14", 0));
        let built = g.function(own, ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "sibling: a recursive function whose other clause names it",
            &came,
            "t14",
            Fate::Kept("a"),
        );
        // ---- data: a parameter's type, a constructor's field type, an index in a constructor's result type, an index's type
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("D", 0), w.name("D", 0), w.name("dc", 0));
        let px = w.var("dx", 0);
        let (head, arg) = (g.sibling(d, at), g.local(px, at));
        let ty = g.app(head, Argument::Explicit(arg), at);
        g.constructor_decl(&[c], ty);
        let tx = g.global(k.bool2, at);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, vec![named(px, tx)], ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "data: a parameter's type",
            &came,
            "D",
            Fate::Kept("T"),
        );
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("E", 0), w.name("E", 0), w.name("ec", 0));
        let (dom, cod) = (g.global(k.bool2, at), g.sibling(d, at));
        let ty = arrow(&mut g, dom, cod, at);
        g.constructor_decl(&[c], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "data: a constructor's field type",
            &came,
            "E",
            Fate::Kept("T"),
        );
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("Vx", 0), w.name("Vx", 0), w.name("vc", 0));
        let (head, arg) = (g.sibling(d, at), idh_true(&mut g, at));
        let ty = g.app(head, Argument::Explicit(arg), at);
        g.constructor_decl(&[c], ty);
        let (dom, cod) = (g.global(base.bool_, at), g.universe(Level::num(0), at));
        let ty = arrow(&mut g, dom, cod, at);
        let built = g.data(d, Vec::new(), ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "data: an index in a constructor's result type",
            &came,
            "Vx",
            Fate::Kept("a"),
        );
        // data Wx : Bool' → Type 0 where wc : Wx true
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("Wx", 0), w.name("Wx", 0), w.name("wc", 0));
        let (head, arg) = (g.sibling(d, at), g.constructor_ref(vec![base.tru], at));
        let ty = g.app(head, Argument::Explicit(arg), at);
        g.constructor_decl(&[c], ty);
        let (dom, cod) = (g.global(k.bool2, at), g.universe(Level::num(0), at));
        let ty = arrow(&mut g, dom, cod, at);
        let built = g.data(d, Vec::new(), ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "data: an index's type, in the type after the colon",
            &came,
            "Wx",
            Fate::Kept("T"),
        );
        // ---- record: a parameter's type, a field's type
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let (px, f) = (w.var("rx", 0), w.var("rf", 0));
        let ty = g.global(base.bool_, at);
        g.field_decl(f, ty, None);
        let tx = g.global(k.bool2, at);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, vec![named(px, tx)], ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "record: a parameter's type",
            &came,
            "R",
            Fate::Kept("T"),
        );
        let mut g = w.b.group(&[], &[]);
        let (at, r, f) = (w.at("S", 0), w.name("S", 0), w.var("sf", 0));
        let ty = g.global(k.bool2, at);
        g.field_decl(f, ty, None);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "record: a field's type",
            &came,
            "S",
            Fate::Kept("T"),
        );
        // ---- a constructor named only in a NESTED PATTERN.  In = i0 | i1 : Bool' → In ; Out = o : In → Out | o2
        let mut g = w.b.group(&[], &[]);
        let (at, d) = (w.at("In", 0), w.name("In", 0));
        let (c0, c1) = (w.name("i0", 0), w.name("i1", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[c0], ty);
        let (dom, cod) = (g.global(k.bool2, at), g.sibling(d, at));
        let ty = arrow(&mut g, dom, cod, at);
        g.constructor_decl(&[c1], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let ins = World::admitted(w.close(built));
        let mut g = w.b.group(&[], &[]);
        let (at, d) = (w.at("Out", 0), w.name("Out", 0));
        let (c0, c1) = (w.name("o", 0), w.name("o2", 0));
        let (dom, cod) = (g.global(ins[0], at), g.sibling(d, at));
        let ty = arrow(&mut g, dom, cod, at);
        g.constructor_decl(&[c0], ty);
        let ty = g.sibling(d, at);
        g.constructor_decl(&[c1], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let outs = World::admitted(w.close(built));
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("t15", 0), w.name("t15", 0));
        let (dm, cd) = (g.global(outs[0], at), g.global(base.bool_, at));
        let ty = arrow(&mut g, dm, cd, at);
        let inner = g.pat_con(PatHead::Con(vec![ins[1]]), Vec::new(), at);
        let p1 = g.pat_con(
            PatHead::Con(vec![outs[1]]),
            vec![ArgPat::explicit(inner)],
            at,
        );
        let b1 = g.constructor_ref(vec![base.tru], at);
        g.clause(lhs(p1), b1, Vec::new(), at);
        let iy = w.var("iy", 0);
        let inner = g.pat_con(
            PatHead::Con(vec![ins[2]]),
            vec![ArgPat::explicit(Pat::var(iy))],
            at,
        );
        let p2 = g.pat_con(
            PatHead::Con(vec![outs[1]]),
            vec![ArgPat::explicit(inner)],
            at,
        );
        let b2 = g.constructor_ref(vec![base.fls], at);
        g.clause(lhs(p2), b2, Vec::new(), w.at("x15", 0));
        let p3 = g.pat_con(PatHead::Con(vec![outs[2]]), Vec::new(), at);
        let b3 = g.constructor_ref(vec![base.tru], at);
        g.clause(lhs(p3), b3, Vec::new(), w.at("y15", 0));
        let built = g.function(own, ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "a constructor named only in a nested pattern (held by the DIRECT list below: the declared type rests on the hole too)",
            &came,
            "t15",
            Fate::Kept("T"),
        );
        // ---- candidates: D1 = z1 ; D2 = z2 | w2 : T → D2.  The one picked is kept, THE OTHERS ARE NOT
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("D1", 0), w.name("D1", 0), w.name("z1", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[c], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let d1 = World::admitted(w.close(built));
        let mut g = w.b.group(&[], &[]);
        let (at, d) = (w.at("D2", 0), w.name("D2", 0));
        let (c0, c1) = (w.name("z2", 0), w.name("w2", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[c0], ty);
        let (dom, cod) = (g.global(k.t, at), g.sibling(d, at));
        let ty = arrow(&mut g, dom, cod, at);
        g.constructor_decl(&[c1], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let d2 = World::admitted(w.close(built));
        let came = w.define(("t16", 0), |_, g, at| {
            (
                g.global(d1[0], at),
                g.constructor_ref(vec![d1[1], d2[1]], at),
            )
        });
        fate(
            u,
            &w.entry,
            "constructor_ref: A CANDIDATE THAT IS NOT PICKED",
            &came,
            "t16",
            Fate::Dropped,
        );
        let came = w.define(("t17", 0), |_, g, at| {
            (
                g.global(d2[0], at),
                g.constructor_ref(vec![d1[1], d2[1]], at),
            )
        });
        fate(
            u,
            &w.entry,
            "constructor_ref: the candidate picked (the case above's control: its declared type rests on the hole too)",
            &came,
            "t17",
            Fate::Kept("T"),
        );
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("t18", 0), w.name("t18", 0));
        let (dm, cd) = (g.global(d1[0], at), g.global(base.bool_, at));
        let ty = arrow(&mut g, dm, cd, at);
        let p1 = g.pat_con(PatHead::Con(vec![d1[1], d2[1]]), Vec::new(), at);
        let b1 = g.constructor_ref(vec![base.tru], at);
        g.clause(lhs(p1), b1, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "a pattern's head: A CANDIDATE THAT IS NOT PICKED",
            &came,
            "t18",
            Fate::Dropped,
        );
        // ---- a recursive call's arguments.  data List (A : Type 0) = lnil | lcons : A → List A → List A
        let mut g = w.b.group(&[], &[]);
        let (at, d) = (w.at("List", 0), w.name("List", 0));
        let (c0, c1, pa) = (w.name("lnil", 0), w.name("lcons", 0), w.var("lA", 0));
        let list_a = |g: &mut Group<'t>| {
            let (h, x) = (g.sibling(d, at), g.local(pa, at));
            g.app(h, Argument::Explicit(x), at)
        };
        let ty = list_a(&mut g);
        g.constructor_decl(&[c0], ty);
        let (d2_, c2_) = (list_a(&mut g), list_a(&mut g));
        let inner = arrow(&mut g, d2_, c2_, at);
        let d1_ = g.local(pa, at);
        let ty = arrow(&mut g, d1_, inner, at);
        g.constructor_decl(&[c1], ty);
        let (ta, ty) = (g.universe(Level::num(0), at), g.universe(Level::num(0), at));
        let built = g.data(d, vec![named(pa, ta)], ty);
        let list = World::admitted(w.close(built));
        // t19 : (A : Type 0) → List A → Nat ; t19 A lnil = zero ; t19 A (lcons x xs) = suc (t19 (first A T) xs)
        // (whether a call repeats an argument is read off its text: this one passes something else than `A`, on which the matched type hangs)
        for (name, by_name, want) in [("t19", true, Fate::Refused), ("t20", false, Fate::Dropped)] {
            let mut g = w.b.group(&[], &[]);
            let (at, own) = (w.at(name, 0), w.name(name, 0));
            let sig_a = w.var(&format!("x{}", &name[1..]), 0);
            let (h, x) = (g.global(list[0], at), g.local(sig_a, at));
            let dom = g.app(h, Argument::Explicit(x), at);
            let cod = g.global(base.nat, at);
            let inner = arrow(&mut g, dom, cod, at);
            let ta = g.universe(Level::num(0), at);
            let ty = g.pi(vec![named(sig_a, ta)], inner, at);
            let lhs2 = |a: Var<'t>, p| Lhs::Patterns {
                pats: vec![ArgPat::explicit(Pat::var(a)), ArgPat::explicit(p)],
                head_parts: vec![at],
            };
            let a1 = w.var(&format!("y{}", &name[1..]), 0);
            let p = g.pat_con(PatHead::Con(vec![list[1]]), Vec::new(), at);
            let body = g.constructor_ref(vec![base.zero], at);
            g.clause(lhs2(a1, p), body, Vec::new(), at);
            let (a2, x, xs) = (
                w.var(&format!("{name}A"), 0),
                w.var(&format!("{name}x"), 0),
                w.var(&format!("{name}xs"), 0),
            );
            let p = g.pat_con(
                PatHead::Con(vec![list[2]]),
                vec![
                    ArgPat::explicit(Pat::var(x)),
                    ArgPat::explicit(Pat::var(xs)),
                ],
                at,
            );
            let param = if by_name {
                let (f, v, t) = (g.global(k.first, at), g.local(a2, at), g.global(k.t, at));
                let fv = g.app(f, Argument::Explicit(v), at);
                g.app(fv, Argument::Explicit(t), at)
            } else {
                g.local(a2, at)
            };
            let (f, tail) = (g.sibling(own, at), g.local(xs, at));
            let fa = g.app(f, Argument::Explicit(param), at);
            let call = g.app(fa, Argument::Explicit(tail), at);
            let s = g.constructor_ref(vec![base.suc], at);
            let body = g.app(s, Argument::Explicit(call), at);
            g.clause(lhs2(a2, p), body, Vec::new(), w.at(&format!("{name}A"), 0));
            let built = g.function(own, ty);
            let came = w.close(built);
            let case = if by_name {
                "a recursive call: another text than the variable at the matched type's parameter"
            } else {
                "(its twin, with the parameter itself written: nothing to keep)"
            };
            fate(u, &w.entry, case, &came, name, want);
        }
        // t21 : Nat → Bool → Bool ; t21 zero y = y ; t21 (suc n) y = t21 n (idh y)
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("t21", 0), w.name("t21", 0));
        let inner = to_bool(&mut g, at);
        let dom = g.global(base.nat, at);
        let ty = arrow(&mut g, dom, inner, at);
        let lhs2 = |p, y: Var<'t>| Lhs::Patterns {
            pats: vec![ArgPat::explicit(p), ArgPat::explicit(Pat::var(y))],
            head_parts: vec![at],
        };
        let y1 = w.var("y21", 0);
        let p = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
        let body = g.local(y1, at);
        g.clause(lhs2(p, y1), body, Vec::new(), at);
        let (n, y2) = (w.var("x21", 0), w.var("t21y", 0));
        let p = g.pat_con(
            PatHead::Con(vec![base.suc]),
            vec![ArgPat::explicit(Pat::var(n))],
            at,
        );
        let (f, vn, h, vy) = (
            g.sibling(own, at),
            g.local(n, at),
            g.global(k.idh, at),
            g.local(y2, at),
        );
        let hy = g.app(h, Argument::Explicit(vy), at);
        let fnn = g.app(f, Argument::Explicit(vn), at);
        let body = g.app(fnn, Argument::Explicit(hy), at);
        g.clause(lhs2(p, y2), body, Vec::new(), w.at("t21y", 0));
        let built = g.function(own, ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "a recursive call: an argument that the hypothesis takes",
            &came,
            "t21",
            Fate::Kept("a"),
        );
        // t22 : Bool → Nat → Bool ; t22 false zero = false ; t22 false (suc n) = t22 (idh false) n ; and the like at true
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("t22", 0), w.name("t22", 0));
        let (d2_, c_) = (g.global(base.nat, at), g.global(base.bool_, at));
        let inner = arrow(&mut g, d2_, c_, at);
        let d1_ = g.global(base.bool_, at);
        let ty = arrow(&mut g, d1_, inner, at);
        let lhs2 = |p, q| Lhs::Patterns {
            pats: vec![ArgPat::explicit(p), ArgPat::explicit(q)],
            head_parts: vec![at],
        };
        for (b, word, by_name) in [(base.fls, "t22f", true), (base.tru, "t22t", false)] {
            let (p, q) = (
                g.pat_con(PatHead::Con(vec![b]), Vec::new(), at),
                g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at),
            );
            let body = g.constructor_ref(vec![b], at);
            g.clause(lhs2(p, q), body, Vec::new(), w.at(word, 0));
            let n = w.var(&format!("{word}n"), 0);
            let p = g.pat_con(PatHead::Con(vec![b]), Vec::new(), at);
            let q = g.pat_con(
                PatHead::Con(vec![base.suc]),
                vec![ArgPat::explicit(Pat::var(n))],
                at,
            );
            let mut first_arg = g.constructor_ref(vec![b], at);
            if by_name {
                let h = g.global(k.idh, at);
                first_arg = g.app(h, Argument::Explicit(first_arg), at);
            }
            let (f, vn) = (g.sibling(own, at), g.local(n, at));
            let fa = g.app(f, Argument::Explicit(first_arg), at);
            let body = g.app(fa, Argument::Explicit(vn), at);
            g.clause(lhs2(p, q), body, Vec::new(), w.at(&format!("{word}n"), 0));
        }
        let built = g.function(own, ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "a recursive call: an argument already refined by a pattern",
            &came,
            "t22",
            Fate::Kept("a"),
        );
        // ---- app on a constructor: a field's value.  data Bx = bx : Bool → Bx ; t23 = bx (idh true)
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("Bx", 0), w.name("Bx", 0), w.name("bx", 0));
        let (dom, cod) = (g.global(base.bool_, at), g.sibling(d, at));
        let ty = arrow(&mut g, dom, cod, at);
        g.constructor_decl(&[c], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let bx = World::admitted(w.close(built));
        let came = w.define(("t23", 0), |_, g, at| {
            let (c, x) = (g.constructor_ref(vec![bx[1]], at), idh_true(g, at));
            (g.global(bx[0], at), g.app(c, Argument::Explicit(x), at))
        });
        fate(
            u,
            &w.entry,
            "app on a constructor: a field's value",
            &came,
            "t23",
            Fate::Kept("a"),
        );
        // ---- a recursive call's argument at an INDEX.
        // pickN : Nat → Bool → Nat ; pickN n y = n
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("pickN", 0), w.name("pickN", 0));
        let (d2_, c_) = (g.global(base.bool_, at), g.global(base.nat, at));
        let inner = arrow(&mut g, d2_, c_, at);
        let d1_ = g.global(base.nat, at);
        let ty = arrow(&mut g, d1_, inner, at);
        let (lhs_, x) = two_vars(&mut w, "pn", "pm", at);
        let body = g.local(x, at);
        g.clause(lhs_, body, Vec::new(), at);
        let built = g.function(own, ty);
        let pick_n = World::admitted(w.close(built))[0];
        // data Vc : Nat → Type 0 where vnil : Vc zero ; vcons : (k : Nat) → Bool → Vc k → Vc (suc k)
        let mut g = w.b.group(&[], &[]);
        let (at, d) = (w.at("Vc", 0), w.name("Vc", 0));
        let (c0, c1, kf) = (w.name("vnil", 0), w.name("vcons", 0), w.var("vk", 0));
        let (h, z) = (g.sibling(d, at), g.constructor_ref(vec![base.zero], at));
        let ty = g.app(h, Argument::Explicit(z), at);
        g.constructor_decl(&[c0], ty);
        let (h1, k1) = (g.sibling(d, at), g.local(kf, at));
        let tail = g.app(h1, Argument::Explicit(k1), at);
        let (h2, s2, k2) = (
            g.sibling(d, at),
            g.constructor_ref(vec![base.suc], at),
            g.local(kf, at),
        );
        let sk = g.app(s2, Argument::Explicit(k2), at);
        let res = g.app(h2, Argument::Explicit(sk), at);
        let inner = arrow(&mut g, tail, res, at);
        let b_ = g.global(base.bool_, at);
        let inner = arrow(&mut g, b_, inner, at);
        let n_ = g.global(base.nat, at);
        let ty = g.pi(vec![named(kf, n_)], inner, at);
        g.constructor_decl(&[c1], ty);
        let (dom, cod) = (g.global(base.nat, at), g.universe(Level::num(0), at));
        let ty = arrow(&mut g, dom, cod, at);
        let built = g.data(d, Vec::new(), ty);
        let vc = World::admitted(w.close(built));
        // t24 : (n : Nat) → Vc n → Nat ; t24 n vnil = zero ; t24 n (vcons k x xs) = suc (t24 (pickN k a) xs)
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("t24", 0), w.name("t24", 0));
        let sn = w.var("x24", 0);
        let (h, v) = (g.global(vc[0], at), g.local(sn, at));
        let dom = g.app(h, Argument::Explicit(v), at);
        let cod = g.global(base.nat, at);
        let inner = arrow(&mut g, dom, cod, at);
        let n_ = g.global(base.nat, at);
        let ty = g.pi(vec![named(sn, n_)], inner, at);
        let lhs2 = |n: Var<'t>, p| Lhs::Patterns {
            pats: vec![ArgPat::explicit(Pat::var(n)), ArgPat::explicit(p)],
            head_parts: vec![at],
        };
        let n1 = w.var("y24", 0);
        let p = g.pat_con(PatHead::Con(vec![vc[1]]), Vec::new(), at);
        let body = g.constructor_ref(vec![base.zero], at);
        g.clause(lhs2(n1, p), body, Vec::new(), at);
        let (n2, kk, x, xs) = (
            w.var("t24n", 0),
            w.var("t24k", 0),
            w.var("t24x", 0),
            w.var("t24xs", 0),
        );
        let pats = [kk, x, xs]
            .map(|v| ArgPat::explicit(Pat::var(v)))
            .into_iter()
            .collect();
        let p = g.pat_con(PatHead::Con(vec![vc[2]]), pats, at);
        let (pf, pk, pa_) = (g.global(pick_n, at), g.local(kk, at), g.global(k.a, at));
        let pfk = g.app(pf, Argument::Explicit(pk), at);
        let index = g.app(pfk, Argument::Explicit(pa_), at);
        let (f, tail) = (g.sibling(own, at), g.local(xs, at));
        let fi = g.app(f, Argument::Explicit(index), at);
        let call = g.app(fi, Argument::Explicit(tail), at);
        let s = g.constructor_ref(vec![base.suc], at);
        let body = g.app(s, Argument::Explicit(call), at);
        g.clause(lhs2(n2, p), body, Vec::new(), w.at("t24n", 0));
        let built = g.function(own, ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "a recursive call: an argument at the matched type's index",
            &came,
            "t24",
            Fate::Kept("a"),
        );
        // ---- a recursive call's argument at a position that a match above has SOLVED: its own pattern is a variable.
        // data EqN (ex : Nat) : Nat → Type 0 where rflN : EqN ex ex
        let mut g = w.b.group(&[], &[]);
        let (at, d, c, px) = (
            w.at("EqN", 0),
            w.name("EqN", 0),
            w.name("rflN", 0),
            w.var("ex", 0),
        );
        let (h, x1, x2) = (g.sibling(d, at), g.local(px, at), g.local(px, at));
        let hx = g.app(h, Argument::Explicit(x1), at);
        let ty = g.app(hx, Argument::Explicit(x2), at);
        g.constructor_decl(&[c], ty);
        let (dom, cod) = (g.global(base.nat, at), g.universe(Level::num(0), at));
        let ty = arrow(&mut g, dom, cod, at);
        let tx = g.global(base.nat, at);
        let built = g.data(d, vec![named(px, tx)], ty);
        let eq = World::admitted(w.close(built));
        // t25 : (m n : Nat) → EqN m n → Nat → Bool ; t25 m n rflN zero = true ; t25 m n rflN (suc k) = t25 m (pickN m a) rflN k
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("t25", 0), w.name("t25", 0));
        let (sm, sn) = (w.var("x25", 0), w.var("y25", 0));
        let (h, vm, vn) = (g.global(eq[0], at), g.local(sm, at), g.local(sn, at));
        let hm = g.app(h, Argument::Explicit(vm), at);
        let e_ty = g.app(hm, Argument::Explicit(vn), at);
        let (d3, c3) = (g.global(base.nat, at), g.global(base.bool_, at));
        let inner = arrow(&mut g, d3, c3, at);
        let inner = arrow(&mut g, e_ty, inner, at);
        let n_ = g.global(base.nat, at);
        let ty = g.pi(vec![named(sm, n_), Bind::Again { name: sn }], inner, at);
        for (word, rec) in [("t25z", false), ("t25s", true)] {
            let (m, n) = (w.var(&format!("{word}m"), 0), w.var(&format!("{word}n"), 0));
            let r = g.pat_con(PatHead::Con(vec![eq[1]]), Vec::new(), at);
            let (last, body) = if rec {
                let kk = w.var("t25k", 0);
                let p = g.pat_con(
                    PatHead::Con(vec![base.suc]),
                    vec![ArgPat::explicit(Pat::var(kk))],
                    at,
                );
                let (pf, pm, pa_) = (g.global(pick_n, at), g.local(m, at), g.global(k.a, at));
                let pfm = g.app(pf, Argument::Explicit(pm), at);
                let solved = g.app(pfm, Argument::Explicit(pa_), at);
                let args = [
                    g.local(m, at),
                    solved,
                    g.constructor_ref(vec![eq[1]], at),
                    g.local(kk, at),
                ];
                let mut call = g.sibling(own, at);
                for x in args {
                    call = g.app(call, Argument::Explicit(x), at);
                }
                (p, call)
            } else {
                (
                    g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at),
                    g.constructor_ref(vec![base.tru], at),
                )
            };
            let pats = vec![
                ArgPat::explicit(Pat::var(m)),
                ArgPat::explicit(Pat::var(n)),
                ArgPat::explicit(r),
                ArgPat::explicit(last),
            ];
            g.clause(
                Lhs::Patterns {
                    pats,
                    head_parts: vec![at],
                },
                body,
                Vec::new(),
                w.at(&format!("{word}m"), 0),
            );
        }
        let built = g.function(own, ty);
        let came = w.close(built);
        fate(
            u,
            &w.entry,
            "a recursive call: an argument that a match above has solved (its pattern is a variable)",
            &came,
            "t25",
            Fate::Kept("a"),
        );
        assert!(seen.unlike.is_empty(), "{}", seen.unlike.join("\n"));
        // ---- the kernel's DIRECT mentions, as `Entry::kernel_views` gave them after each case's `submit` …
        let direct = |name: &str| -> Vec<String> {
            let v = seen.views.iter().find(|v| v.name == name);
            v.unwrap_or_else(|| panic!("no view of {name}"))
                .depends_on
                .clone()
        };
        assert_eq!(
            direct("M.t10"),
            ["M.Bool", "M.Bool'"],
            "a λ binder's type, in a body"
        );
        assert_eq!(
            direct("M.t15"),
            ["M.Bool", "M.In", "M.Out"],
            "a constructor named only in a nested pattern"
        );
        assert_eq!(direct("M.t16"), ["M.D1"], "a candidate that is not picked");
        assert_eq!(
            direct("M.t20"),
            ["M.List", "M.Nat"],
            "a recursive call's argument at a parameter"
        );
        assert_eq!(
            direct("M.t21"),
            ["M.Bool", "M.Nat", "M.idh"],
            "one that the hypothesis takes"
        );
        assert_eq!(direct("M.D"), ["M.Bool'"], "a data declaration");
        // f : Bool ; f = go where go : Bool ; go = a. The body names only the helper: what the helper
        // mentions is folded in, and the helper itself is left out
        let (go, at) = (w.name("go", 0), w.at("go", 0));
        let mut gw = w.b.group(&[], &[]);
        let (ty, body) = (gw.global(base.bool_, at), gw.global(k.a, at));
        gw.clause(Lhs::Alias, body, Vec::new(), at);
        let helper = gw.where_function(go, ty).unwrap();
        let mut g = w.b.group(&[], &[]);
        let (ah, own) = (w.at("f", 0), w.name("f", 0));
        let (ty, body) = (g.global(base.bool_, ah), g.where_ref(go, at));
        g.clause(
            Lhs::Alias,
            body,
            vec![helper],
            Span::new(ah.start as usize, at.end as usize),
        );
        let built = g.function(own, ty);
        let Came::Back(s) = w.close(built) else {
            panic!("nothing came back")
        };
        let view = w
            .entry
            .kernel_views(&s.reports)
            .remove(0)
            .expect("the kernel holds f");
        let helpers: Vec<&str> = view.auxiliaries.iter().map(|a| a.0.as_str()).collect();
        assert_eq!(
            (helpers, view.depends_on),
            (
                vec!["M.f.@where.go"],
                vec!["M.Bool".to_string(), "M.a".to_string()]
            )
        );
        assert_eq!(direct("M.R"), ["M.Bool", "M.Bool'"], "a record");
        // … are the lists that the finished module's kernel session holds, read by the calls from which
        // antt's own report is worked out: `Globals::def`, `data`, `record` and the public field `mentions`
        use antt_terms::globals::{DataName, ItemRef};
        let fin = w.finish();
        let kg = &fin.globals;
        let name_of = |r: &ItemRef| match *r {
            ItemRef::Def(id) => kg.def(id).map(|d| d.name.to_string()),
            ItemRef::Data(id) => kg
                .data(id)
                .and_then(|d| d.sorts.first().map(|s| s.name.to_string())),
            ItemRef::Record(id) => kg.record(id).map(|r| r.name.to_string()),
        };
        for v in seen.views.iter().filter(|v| v.auxiliaries.is_empty()) {
            let held = match v.item {
                "def" => {
                    &kg.def(kg.lookup(&v.name).expect("a definition"))
                        .expect("held")
                        .mentions
                }
                _ => match kg.lookup_data(&v.name).expect("a data type or a record") {
                    DataName::Sort(s) => &kg.data(s.data).expect("held").mentions,
                    DataName::Record(r) => &kg.record(r).expect("held").mentions,
                },
            };
            let mut held: Vec<String> = held.iter().filter_map(name_of).collect();
            held.sort();
            assert_eq!(v.depends_on, held, "{}", v.name);
        }
    }
    held("kept", test);
}

// ------------------------------------------------------------------------------ mutual blocks and holes

/// A report as [`mutual_blocks`] holds it: name, `assumed`, `depends_on_holes`.
type Row = (String, bool, Vec<String>);

/// The reports of what came back go onto `rows`; the ids minted come back.
fn rows_of(rows: &mut Vec<Row>, case: &str, came: &Came<'_>) -> Vec<GlobalId> {
    match came {
        Came::Back(s) => {
            assert!(s.refused.is_none(), "{case}: refused: {}", words(came));
            for d in &s.reports {
                let stands = matches!(d.status, antt_elab::session::Status::Admitted) || d.assumed;
                assert!(
                    stands,
                    "{case}: {} is {:?}: {}",
                    d.name,
                    d.status,
                    words(came)
                );
                rows.push((d.name.clone(), d.assumed, d.depends_on_holes.clone()));
            }
            s.minted.iter().map(|(_, g)| *g).collect()
        }
        _ => panic!(
            "{case}: nothing came back: {} {}",
            verdict(came),
            words(came)
        ),
    }
}

/// Two mutual blocks of data types and one of functions, made by the builder's own formers, with what
/// uses each member. `k : Nat` and `T : Type 0` are holes. `E` and `O` are clean; `dE : E → Nat` and
/// `dO : O → Nat` call each other. Only `B`'s constructor names `T`, in the block of `A` and `B`.
/// `hole_in`: 0 = `dE`'s first clause is a hole; 1 = `dO`'s clause is; 2 = the block has no hole, and
/// `dE`'s first clause is `k`. Every report comes back, in order.
fn mutual_blocks<'t>(brand: Brand<'t>, hole_in: u8, opts: CheckOptions) -> Vec<Row> {
    let mut rows = Vec::new();
    let rows = &mut rows;
    let case = [
        "hole in the first member",
        "hole in the second member",
        "over a holed definition",
    ][hole_in as usize];
    let src =
        format!("{BASE} E O e0 es os dE dO o e useE useO far T A B a0 ab bt overA overB va k");
    let mut w = World::open(
        &src,
        CheckOptions {
            allow_holes: true,
            ..opts
        },
        brand,
    );
    let base = w.base();
    // k : Nat ; k = ?      T : Type 0 ; T = ?
    let came = w.define(("k", 0), |_, g, at| {
        (g.global(base.nat, at), g.hole(None, None, at))
    });
    let k = rows_of(rows, case, &came)[0];
    let came = w.define(("T", 0), |_, g, at| {
        (g.universe(Level::num(0), at), g.hole(None, None, at))
    });
    let t = rows_of(rows, case, &came)[0];
    // mutual data E = e0 | es : O → E ; data O = os : E → O
    let (ne, no) = (w.name("E", 0), w.name("O", 0));
    let (at_e, at_o) = (w.at("E", 0), w.at("O", 0));
    let mut g = w.b.group(&[], &[]);
    let (c0, cs) = (w.name("e0", 0), w.name("es", 0));
    let ty = g.sibling(ne, at_e);
    g.constructor_decl(&[c0], ty);
    let (d, c) = (g.sibling(no, at_e), g.sibling(ne, at_e));
    let ty = arrow(&mut g, d, c, at_e);
    g.constructor_decl(&[cs], ty);
    let ty = g.universe(Level::num(0), at_e);
    let m1 = g.data(ne, Vec::new(), ty).unwrap();
    let mut g = w.b.group(&[], &[]);
    let co = w.name("os", 0);
    let (d, c) = (g.sibling(ne, at_o), g.sibling(no, at_o));
    let ty = arrow(&mut g, d, c, at_o);
    g.constructor_decl(&[co], ty);
    let ty = g.universe(Level::num(0), at_o);
    let m2 = g.data(no, Vec::new(), ty).unwrap();
    let came = w.close(mutual(&[], vec![m1, m2], false));
    let ids = rows_of(rows, case, &came);
    assert_eq!(ids.len(), 5, "{case}: the data block's names");
    let find = |w: &World<'_, 't>, n: &str| w.row(n, |_| true);
    let (e_ty, o_ty, e0, es, os) = (
        find(&w, "E"),
        find(&w, "O"),
        find(&w, "e0"),
        find(&w, "es"),
        find(&w, "os"),
    );
    // mutual dE : E → Nat ; dE e0 = … ; dE (es o) = suc (dO o) ; dO : O → Nat ; dO (os e) = …
    let (nde, ndo) = (w.name("dE", 0), w.name("dO", 0));
    let (at1, at2) = (w.at("dE", 0), w.at("dO", 0));
    let lhs = |p, at| Lhs::Patterns {
        pats: vec![ArgPat::explicit(p)],
        head_parts: vec![at],
    };
    let mut g = w.b.group(&[], &[]);
    let (d, c) = (g.global(e_ty, at1), g.global(base.nat, at1));
    let ty = arrow(&mut g, d, c, at1);
    let p = g.pat_con(PatHead::Con(vec![e0]), Vec::new(), at1);
    let body = match hole_in {
        0 => g.hole(None, None, at1),
        2 => g.global(k, at1),
        _ => g.constructor_ref(vec![base.zero], at1),
    };
    g.clause(lhs(p, at1), body, Vec::new(), at1);
    let o = w.var("o", 0);
    let p = g.pat_con(
        PatHead::Con(vec![es]),
        vec![ArgPat::explicit(Pat::var(o))],
        at1,
    );
    let (f, x) = (g.sibling(ndo, at1), g.local(o, at1));
    let call = g.app(f, Argument::Explicit(x), at1);
    let s = g.constructor_ref(vec![base.suc], at1);
    let body = g.app(s, Argument::Explicit(call), at1);
    g.clause(lhs(p, at1), body, Vec::new(), w.at("o", 0));
    let f1 = g.function(nde, ty).unwrap();
    let mut g = w.b.group(&[], &[]);
    let (d, c) = (g.global(o_ty, at2), g.global(base.nat, at2));
    let ty = arrow(&mut g, d, c, at2);
    let e = w.var("e", 0);
    let p = g.pat_con(
        PatHead::Con(vec![os]),
        vec![ArgPat::explicit(Pat::var(e))],
        at2,
    );
    let body = if hole_in == 1 {
        g.hole(None, None, at2)
    } else {
        let (f, x) = (g.sibling(nde, at2), g.local(e, at2));
        let call = g.app(f, Argument::Explicit(x), at2);
        let s = g.constructor_ref(vec![base.suc], at2);
        g.app(s, Argument::Explicit(call), at2)
    };
    g.clause(lhs(p, at2), body, Vec::new(), w.at("e", 0));
    let f2 = g.function(ndo, ty).unwrap();
    let came = w.close(mutual(&[], vec![f1, f2], false));
    rows_of(rows, case, &came);
    let (de, d_o) = (find(&w, "dE"), find(&w, "dO"));
    // useE = dE e0 ; useO = dO (os e0) ; far = useO
    let came = w.define(("useE", 0), |_, g, at| {
        let (f, x) = (g.global(de, at), g.constructor_ref(vec![e0], at));
        (g.global(base.nat, at), g.app(f, Argument::Explicit(x), at))
    });
    rows_of(rows, case, &came);
    let came = w.define(("useO", 0), |_, g, at| {
        let (c, x) = (
            g.constructor_ref(vec![os], at),
            g.constructor_ref(vec![e0], at),
        );
        let arg = g.app(c, Argument::Explicit(x), at);
        let f = g.global(d_o, at);
        (
            g.global(base.nat, at),
            g.app(f, Argument::Explicit(arg), at),
        )
    });
    let use_o = rows_of(rows, case, &came)[0];
    let came = w.define(("far", 0), |_, g, at| {
        (g.global(base.nat, at), g.global(use_o, at))
    });
    rows_of(rows, case, &came);
    // mutual data A = a0 | ab : B → A ; data B = bt : T → A → B   (T is holed, and only B's constructor names it)
    let (na, nb) = (w.name("A", 0), w.name("B", 0));
    let (at_a, at_b) = (w.at("A", 0), w.at("B", 0));
    let mut g = w.b.group(&[], &[]);
    let (c0, c1) = (w.name("a0", 0), w.name("ab", 0));
    let ty = g.sibling(na, at_a);
    g.constructor_decl(&[c0], ty);
    let (d, c) = (g.sibling(nb, at_a), g.sibling(na, at_a));
    let ty = arrow(&mut g, d, c, at_a);
    g.constructor_decl(&[c1], ty);
    let ty = g.universe(Level::num(0), at_a);
    let m1 = g.data(na, Vec::new(), ty).unwrap();
    let mut g = w.b.group(&[], &[]);
    let c2 = w.name("bt", 0);
    let (d, c) = (g.sibling(na, at_b), g.sibling(nb, at_b));
    let inner = arrow(&mut g, d, c, at_b);
    let d = g.global(t, at_b);
    let ty = arrow(&mut g, d, inner, at_b);
    g.constructor_decl(&[c2], ty);
    let ty = g.universe(Level::num(0), at_b);
    let m2 = g.data(nb, Vec::new(), ty).unwrap();
    let came = w.close(mutual(&[], vec![m1, m2], false));
    rows_of(rows, case, &came);
    let (a_ty, b_ty, a0) = (find(&w, "A"), find(&w, "B"), find(&w, "a0"));
    let came = w.define(("overA", 0), |_, g, at| {
        (g.universe(Level::num(0), at), g.global(a_ty, at))
    });
    rows_of(rows, case, &came);
    let came = w.define(("overB", 0), |_, g, at| {
        (g.universe(Level::num(0), at), g.global(b_ty, at))
    });
    rows_of(rows, case, &came);
    let came = w.define(("va", 0), |_, g, at| {
        (g.global(a_ty, at), g.constructor_ref(vec![a0], at))
    });
    rows_of(rows, case, &came);
    std::mem::take(rows)
}

/// What rests on a hole in or under a `mutual` block, for blocks that a front end of its own makes.
///
/// A block of data types is ONE item of the kernel's: both members, and whatever uses either, list what
/// only one member names. A block of functions is a definition for each member, and they do not name
/// each other. With a hole in one member EVERY member is admitted by its signature alone, so what uses
/// only the hole-free sibling lists THAT SIBLING and not the member where the hole is written. With no
/// hole in the block both members hold both members' cases, so both list what only one clause names.
#[test]
fn mutual_blocks_made_by_the_formers_say_what_rests_on_their_holes() {
    held("mutual_holes", |_, opts, _| {
        let row = |n: &str, assumed: bool, on: &[&str]| -> Row {
            (
                n.to_string(),
                assumed,
                on.iter().map(|s| s.to_string()).collect(),
            )
        };
        for hole_in in 0..3 {
            let holed = hole_in < 2;
            // (what the functions and their users rest on)
            let (de, d_o): (&[&str], &[&str]) = if holed {
                (&["dE"], &["dO"])
            } else {
                (&["k"], &["k"])
            };
            let own: &[&str] = if holed { &[] } else { &["k"] };
            let want = vec![
                row("k", true, &[]),
                row("T", true, &[]),
                row("E", false, &[]),
                row("O", false, &[]),
                row("dE", holed, own),
                row("dO", holed, own),
                row("useE", false, de),
                row("useO", false, d_o),
                row("far", false, d_o),
                row("A", false, &["T"]),
                row("B", false, &["T"]),
                row("overA", false, &["T"]),
                row("overB", false, &["T"]),
                row("va", false, &["T"]),
            ];
            assert_eq!(
                branded(|brand| mutual_blocks(brand, hole_in, opts.clone())),
                want,
                "hole_in = {hole_in}"
            );
        }
    });
}

// ------------------------------------------------------------------------------ every item of the kernel's

use std::collections::BTreeSet;

/// The names of the definitions with no body that `from` rests on, `from` itself left out: what a
/// front end's own guard works out. `step` gives an item's direct mentions and, if it is a
/// definition with no body, its name.
fn bodiless_under<K: Copy + Ord>(
    from: K,
    step: &dyn Fn(K) -> (Vec<K>, Option<String>),
) -> BTreeSet<String> {
    let (mut seen, mut found, mut todo) = (BTreeSet::from([from]), BTreeSet::new(), step(from).0);
    while let Some(k) = todo.pop() {
        if seen.insert(k) {
            let (mentions, bodiless) = step(k);
            found.extend(bodiless);
            todo.extend(mentions);
        }
    }
    found
}

/// A front end that walks EVERY item by [`KernelItems`], closes over the mentions and finds the
/// definitions with no body gets what a walk over the kernel's own structs gets, and what
/// `depends_on_holes` and `depends_on_axioms` say between them: on every surface fixture that is one file and in which the kernel comes
/// to hold a definition with no body, for a hole or for an axiom.
#[test]
fn a_walk_over_the_item_views_finds_what_a_walk_over_the_kernels_structs_finds() {
    use antt_elab::items::{ItemKind, KernelItems};
    use antt_terms::globals::ItemRef;
    use std::sync::Arc;
    held("item_views", |_, opts, _| {
        let mut dirs = vec![std::path::PathBuf::from(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../fixtures/surface"
        ))];
        let mut files = Vec::new();
        while let Some(dir) = dirs.pop() {
            for e in std::fs::read_dir(dir).unwrap() {
                let p = e.unwrap().path();
                if p.is_dir() {
                    dirs.push(p)
                } else {
                    files.push(p)
                }
            }
        }
        files.sort();
        let (mut texts, mut items, mut resting, mut lists, mut on_axioms) = (0, 0, 0, 0, 0);
        for path in files
            .iter()
            .filter(|p| p.extension().is_some_and(|x| x == "antt"))
        {
            let src = std::fs::read_to_string(path).unwrap();
            // (a `?` or the word `axiom` is looked for first, since most texts have neither and a check takes its time)
            if !(src.contains('?') || src.contains("axiom "))
                || path.to_string_lossy().ends_with(".core.antt")
                || (src.lines()).any(|l| {
                    let unmarked = (l.trim_start_matches("unfoldable ")).trim_start_matches("pub ");
                    unmarked.starts_with("use ")
                        || (unmarked.starts_with("from ") && unmarked.contains(" use"))
                        || (unmarked.starts_with("mod ") && !unmarked.starts_with("mod _"))
                        || (l.starts_with("module ") && !l.starts_with("module _"))
                })
            {
                continue;
            }
            let checked = antt_elab::session::check_file_with(
                &src,
                CheckOptions {
                    allow_holes: true,
                    ..opts.clone()
                },
            );
            let checked = internal::none_in(path, checked);
            let (g, kernel) = (&checked.globals, KernelItems::of(&checked.globals));
            if !g.defs().iter().flatten().any(|d| d.body.is_assumed()) {
                continue;
            }
            texts += 1;
            // the kernel's own structs
            let refs = g.item_refs();
            let by_structs = |r: ItemRef| match r {
                ItemRef::Def(d) => {
                    let d = g.def(d).unwrap();
                    (
                        d.mentions.clone(),
                        d.body.is_assumed().then(|| d.name.to_string()),
                    )
                }
                ItemRef::Data(d) => (g.data(d).unwrap().mentions.clone(), None),
                ItemRef::Record(r) => (g.record(r).unwrap().mentions.clone(), None),
            };
            // the views, each found by its name: every name that a view mentions finds a view
            let by_views = |name: &Arc<str>| {
                let v = kernel
                    .named(name)
                    .unwrap_or_else(|| panic!("{}: no item {name}", path.display()));
                let bodiless = v.kind == ItemKind::Definition { has_body: false };
                (v.mentions, bodiless.then(|| v.name.to_string()))
            };
            let under = |name: &Arc<str>| {
                let (mut seen, mut found, mut todo) = (
                    BTreeSet::from([name.clone()]),
                    BTreeSet::new(),
                    by_views(name).0,
                );
                while let Some(k) = todo.pop() {
                    if seen.insert(k.clone()) {
                        let (mentions, bodiless) = by_views(&k);
                        found.extend(bodiless);
                        todo.extend(mentions);
                    }
                }
                found
            };
            let views: Vec<_> = kernel.all().collect();
            assert_eq!(views.len(), g.item_refs().count());
            let names: BTreeSet<&Arc<str>> = views.iter().map(|v| &v.name).collect();
            assert_eq!(
                names.len(),
                views.len(),
                "{}: two items of one name",
                path.display()
            );
            for (v, r) in views.iter().zip(refs) {
                assert_eq!(
                    under(&v.name),
                    bodiless_under(r, &by_structs),
                    "{}: {}",
                    path.display(),
                    v.name
                );
                assert_eq!(kernel.named(&v.name).as_ref(), Some(v));
                // (each list is the struct's own, as names)
                let name_of = |r: &ItemRef| match *r {
                    ItemRef::Def(d) => g.def(d).unwrap().name.clone(),
                    ItemRef::Data(d) => g.data(d).unwrap().sorts[0].name.clone(),
                    ItemRef::Record(r) => g.record(r).unwrap().name.clone(),
                };
                let theirs: Vec<Arc<str>> = by_structs(r).0.iter().map(name_of).collect();
                assert_eq!(v.mentions, theirs, "{}: {}", path.display(), v.name);
                items += 1;
                resting += usize::from(!under(&v.name).is_empty());
            }
            // and antt's own report
            for d in checked
                .decls
                .iter()
                .filter(|d| matches!(d.status, antt_elab::session::Status::Admitted) || d.assumed)
                // (a `ruleset` is a name for a list: the kernel holds no item for it)
                .filter(|d| d.kind != antt_elab::report::DeclKind::Set)
            {
                let mut want = BTreeSet::new();
                // (a report's own name is as declared; an auxiliary's is the kernel's)
                let declared = own_item(&d.name);
                for name in std::iter::once(&*declared).chain(d.auxiliary.iter().map(|a| &*a.name))
                {
                    let name = kernel
                        .named(name)
                        .unwrap_or_else(|| panic!("{}: no item {name}", path.display()))
                        .name;
                    want.extend(under(&name));
                    want.extend(by_views(&name).1);
                }
                // (and its list writes the module's own items bare)
                let bare = |name: String| match name.strip_prefix(&own_item("")) {
                    Some(bare) => bare.to_string(),
                    None => name,
                };
                let mut want: BTreeSet<String> = want.into_iter().map(bare).collect();
                want.remove(&d.name);
                let said: BTreeSet<String> = (d.depends_on_holes.iter())
                    .chain(&d.depends_on_axioms)
                    .cloned()
                    .collect();
                assert_eq!(said, want, "{}: {}", path.display(), d.name);
                // (on which of the two lists a name stands goes by its own report)
                let is_an_axiom = |name: &String| {
                    let axiom = antt_elab::session::Status::Axiom;
                    (checked.decls.iter()).any(|r| r.name == *name && r.status == axiom)
                };
                assert!(
                    d.depends_on_axioms.iter().all(is_an_axiom)
                        && !d.depends_on_holes.iter().any(is_an_axiom),
                    "{}: {}: on holes {:?}, on axioms {:?}",
                    path.display(),
                    d.name,
                    d.depends_on_holes,
                    d.depends_on_axioms
                );
                lists += usize::from(!said.is_empty());
                on_axioms += usize::from(!d.depends_on_axioms.is_empty());
            }
        }
        println!(
            "item views: {texts} texts, {items} items, {resting} of them over a hole or an axiom, {lists} lists that are not empty, {on_axioms} of them with an axiom"
        );
        assert!(
            texts >= 40 && resting >= 80 && lists >= 50 && on_axioms >= 20,
            "{texts} {resting} {lists} {on_axioms}: the fixtures have gone?"
        );
    });
}

/// What a name finds, through the entry and after its end: any sort of a `mutual` block finds the block,
/// under its first sort's name; a constructor's name finds nothing; a name is asked of the session at
/// hand, so another session answers for its own item of the name, or has none.
#[test]
fn an_items_identity_is_its_kernel_name() {
    use antt_elab::items::ItemKind;
    held_with_four("item_names", |_, opts, (brand, another, ..)| {
        let block = "mutual\n  data Ev : Type 0 where\n    ez : Ev\n    es : Od → Ev\n  data Od : Type 0 where\n    os : Ev → Od\n";
        let checked = antt_elab::session::check_file_with(block, opts.clone());
        let kernel = antt_elab::items::KernelItems::of(&checked.globals);
        let (first, later) = (
            kernel.named(&own_item("Ev")).expect("held"),
            kernel.named(&own_item("Od")).expect("held"),
        );
        assert_eq!(
            (&*first.name, first.kind),
            (own_item("Ev").as_str(), ItemKind::Data)
        );
        assert_eq!(
            later, first,
            "a later sort finds the block, under its first sort's name"
        );
        assert_eq!(
            (
                kernel.named(&own_item("ez")),
                kernel.named(&own_item("os")),
                kernel.named("Ev"),
                kernel.named("")
            ),
            (None, None, None, None)
        );
        let src = format!("{BASE} good");
        let mut w = World::open(
            &src,
            CheckOptions {
                allow_holes: true,
                ..opts.clone()
            },
            brand,
        );
        let base = w.base();
        w.define(("good", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru], at),
            )
        });
        let early = w.entry.kernel().named("M.good").expect("held");
        assert_eq!(
            (early.kind, &early.mentions[..]),
            (
                ItemKind::Definition { has_body: true },
                &["M.Bool".into()][..]
            )
        );
        assert_eq!(
            w.entry.kernel().named("M.Bool").expect("held").kind,
            ItemKind::Data
        );
        assert_eq!(w.entry.kernel().named("M.true"), None, "a constructor");
        assert_eq!(
            w.entry.kernel().named("good"),
            None,
            "the declared name is not the kernel's"
        );
        let fin = w.finish();
        assert_eq!(
            fin.kernel().named(&early.name),
            Some(early.clone()),
            "after the module's end"
        );
        // another session, in which `good` is a hole
        let mut w = World::open(
            &src,
            CheckOptions {
                allow_holes: true,
                ..opts
            },
            another,
        );
        let base = w.base();
        assert_eq!(
            w.entry.kernel().named(&early.name),
            None,
            "not yet declared there"
        );
        w.define(("good", 0), |_, g, at| {
            (g.global(base.bool_, at), g.hole(None, None, at))
        });
        let theirs = w.entry.kernel().named(&early.name).expect("held");
        assert_eq!(theirs.kind, ItemKind::Definition { has_body: false });
    });
}

/// A front end gives two declaring names ONE place, in two modules or by submitting one group twice. The refused
/// name's row does not hide the admitted one's, and the refused name's report is not given the admitted one's item.
#[test]
fn a_refused_name_at_an_admitted_names_place_does_not_hide_it() {
    held_with_four("one_place", |_, opts, (_, second, ..)| {
        // two ADMITTED names at one place, in two modules of one entry: the later row answers, which is
        // right for the group just submitted
        for over_a_hole_first in [true, false] {
            branded(|brand| {
                let src = format!("{BASE} T x");
                let mut w = World::open(
                    &src,
                    CheckOptions {
                        allow_holes: true,
                        ..opts.clone()
                    },
                    brand,
                );
                let base = w.base();
                let came = w.define(("T", 0), |_, g, at| {
                    (g.universe(Level::num(0), at), g.hole(None, None, at))
                });
                let t = World::first_id(&came);
                let (one, two) = if over_a_hole_first {
                    (t, base.bool_)
                } else {
                    (base.bool_, t)
                };
                let list = |came: &Came<'_>| match came {
                    Came::Back(s) => s.reports[0].depends_on_holes.clone(),
                    _ => panic!("nothing came back"),
                };
                let came = w.define(("x", 0), |_, g, at| {
                    (g.universe(Level::num(0), at), g.global(one, at))
                });
                assert_eq!(!list(&came).is_empty(), over_a_hole_first, "M.x");
                w.entry.next_module("N").expect("begins");
                let came = w.define(("x", 0), |_, g, at| {
                    (g.universe(Level::num(0), at), g.global(two, at))
                });
                assert_eq!(list(&came).is_empty(), over_a_hole_first, "N.x");
            });
        }
        // a REJECTED data type whose type the kernel holds (a generated definition of its was refused)
        // has one row, an admitted one, and keeps its view
        let big = include_str!(
            "../../../../fixtures/surface/reject/signatures/DataAtTheLargestWrittenLevel.antt"
        );
        let checked = antt_elab::session::check_file_with(big, opts.clone());
        let at = (checked.decls.iter())
            .position(|d| d.name == "Big")
            .expect("declared");
        assert_eq!(
            checked.decls[at].status,
            antt_elab::session::Status::Rejected
        );
        let view = antt_elab::report::kernel_views(&checked)
            .remove(at)
            .expect("the kernel holds Big");
        assert_eq!(
            (view.item, view.name.as_str()),
            ("data", own_item("Big").as_str())
        );
        // T : Type 0 ; T = ?, and b : Type 0 ; b = T, each submitted twice
        let src = format!("{BASE} T b");
        let mut w = World::open(
            &src,
            CheckOptions {
                allow_holes: true,
                ..opts
            },
            second,
        );
        w.base();
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("T", 0), w.name("T", 0));
        let (ty, body) = (g.universe(Level::num(0), at), g.hole(None, None, at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty).unwrap();
        let (came, Came::Back(again)) = (w.submit(&built), w.submit(&built)) else {
            panic!("nothing came back")
        };
        let t = World::first_id(&came);
        let Came::Back(holed) = came else {
            panic!("nothing came back")
        };
        assert!(holed.reports[0].assumed && !again.reports[0].assumed);
        // (the first report stands by its signature alone, and still finds its item)
        assert!(w.entry.kernel_views(&holed.reports)[0].is_some());
        assert_eq!(w.entry.kernel_views(&again.reports), [None]);
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("b", 0), w.name("b", 0));
        let (ty, body) = (g.universe(Level::num(0), at), g.global(t, at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty).unwrap();
        let (Came::Back(first), Came::Back(second)) = (w.submit(&built), w.submit(&built)) else {
            panic!("nothing came back")
        };
        assert_eq!(first.reports[0].depends_on_holes, ["T"]);
        assert_eq!(
            second.reports[0].status,
            antt_elab::session::Status::Rejected
        );
        assert!(second.reports[0].depends_on_holes.is_empty());
        assert_eq!(w.entry.kernel_views(&second.reports), [None]);
        // (asked again after the second submit, the first report still finds its item)
        assert!(w.entry.kernel_views(&first.reports)[0].is_some());
    });
}
