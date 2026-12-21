// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a plug-in looks at in other modules is recorded, so that no stale cached file is taken: the rows of the session's
//! table of globals that it asks for, what it asks about the inside of an item, what antt looked at on the way to a refusal that the
//! plug-in then drops, and the tables that it reaches through rows that denote modules.
//!
//! Each case runs four checks, with a made-up plug-in that builds `z` or `s z` by what it sees: the first texts over an empty cache; the same
//! again (the control: the watched module is loaded from its file); the edited texts over that cache; the edited texts over an empty cache.
//! The last two must tell the same. (That the edit moves the answer at all is asserted too: else the case would see nothing.)
//!
//! And no more than it looks at is recorded. A second made-up plug-in asks the tables by name. After an edit to what it did
//! not ask for, the watched module's file is taken, and a check from scratch writes that file again byte for byte ([`kept`]).

use super::nm;
use crate::build::{Argument, Group, Level, Lhs, Node, mutual_with};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::scope::{GlobalKind, Sealing};
use crate::session::entry::GuestScope;
use crate::session::{Cache, CheckOptions, MemoryModules, ModuleOrigin, check_modules};
use crate::span::Span;
use std::sync::Arc;

const NAT: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n";
const DROP: &str = "x = R.b r | z";

fn place(src: &str, what: &str) -> Span {
    let at = src.find(what).expect("in the text");
    Span::new(at, at + what.len())
}

struct Looker;

impl Plugin for Looker {
    fn root(&self) -> &str {
        "Sample"
    }
    fn describe(&self) -> String {
        "a plug-in that looks".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(
            [
                "Sample.Field",
                "Sample.Pub",
                "Sample.Site",
                "Sample.Has",
                "Sample.Sort",
                "Sample.NoRow",
                "Sample.Words",
                "Sample.Order",
                "Sample.Drop",
                "Sample.Syn",
                "Sample.Syn2",
            ],
            name,
        ))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = |text: &str| {
            Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    text,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "M".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            })
        };
        let (built, syntax) = match name {
            "Sample.Field" | "Sample.Pub" | "Sample.Site" | "Sample.Has" | "Sample.Sort"
            | "Sample.NoRow" | "Sample.Words" | "Sample.Order" => (built("x"), Vec::new()),
            "Sample.Drop" => (built(DROP), Vec::new()),
            "Sample.Syn" => (None, vec!["⟦◌⟧".into()]),
            "Sample.Syn2" => (None, vec!["⟦◌⟧".into()]),
            _ => return Err("no such module".into()),
        };
        Ok(PluginModule {
            built,
            syntax,
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let text = at.text();
        let number = |cx: &mut Scope<'_, '_, '_>, yes: bool| {
            let (z, s) = (cx.export("M", &nm("z")), cx.export("M", &nm("s")));
            let g = cx.group();
            let mut n = g.constructor_ref(z, at.whole);
            if yes {
                let s = g.constructor_ref(s, at.whole);
                n = g.app(s, Argument::Explicit(n), at.whole);
            }
            n
        };
        match text.trim() {
            // through a row that denotes a module, of a table that the exporter's text, or the text in hand, imports
            "sub" => {
                let lib = cx.exports("Lib").expect("the exporter's text imports it");
                let yes = (lib.module_named(&antt_text::atoms::Unmarked::of("Deep")))
                    .is_some_and(|row| !row.table.named("foo").is_empty());
                Ok(number(cx, yes))
            }
            // the control for it: the reach set itself
            "lib" => {
                let yes = !cx.export("Lib", &nm("foo")).is_empty();
                Ok(number(cx, yes))
            }
            // a look that the whole view holds
            "whole" => {
                let m = cx.exports("M").expect("the text imports it");
                let yes = !m.named("foo").is_empty();
                Ok(number(cx, yes))
            }
            // a row's site
            "site" => {
                let r = cx.export("M", &nm("R"))[0];
                let yes = cx.global(r).expect("a row").site.span.start as usize
                    != NAT.len() + "pub record ".len();
                Ok(number(cx, yes))
            }
            // a constructor's own data type
            "sort" => {
                let c = cx.export("M", &nm("c"))[0];
                let Some(GlobalKind::Con { sort }) = cx.global(c).map(|e| e.kind) else {
                    panic!("a constructor")
                };
                let yes = cx.global(sort).expect("a row").name == "B";
                Ok(number(cx, yes))
            }
            // two terms: the second if the first is refused
            _ => {
                let bar = text.find('|').expect("two terms");
                let from = at.body.start as usize;
                let first = Span::new(from, from + bar);
                let second = Span::new(from + bar + 1, at.body.end as usize);
                match cx.term(first) {
                    Ok(n) => Ok(n),
                    Err(_) => cx.term(second),
                }
            }
        }
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let table = std::sync::Arc::clone(m.import("M").expect("stated").as_ref().expect("loaded"));
        let id = |n: &str| table.named(n)[0].global;
        let at = Span::new(0, 1);
        let mut g = m.builder().group(&[], &[]);
        let ty = g.global(id("N"), at);
        let body = if name == "Sample.Drop" {
            let scope = GuestScope {
                uses: super::leaves(&["M.{R, r, z}"]),
                ..Default::default()
            };
            match m.term(&mut names, &mut g, place(DROP, "R.b r"), &scope) {
                Ok(n) => n,
                Err(_) => m.term(&mut names, &mut g, place(DROP, "z"), &scope)?,
            }
        } else {
            let yes = match name {
                "Sample.Field" => m.field(id("R"), &nm("b")).is_some(),
                "Sample.Pub" => matches!(
                    m.field(id("R"), &nm("a"))
                        .and_then(|f| m.global(f))
                        .map(|e| e.kind),
                    Some(GlobalKind::Field { public: true, .. })
                ),
                "Sample.Site" => {
                    m.global(id("R")).expect("a row").site.span.start as usize
                        != NAT.len() + "pub record ".len()
                }
                "Sample.Sort" => {
                    let Some(GlobalKind::Con { sort }) = m.global(id("c")).map(|e| e.kind) else {
                        panic!("a constructor")
                    };
                    m.global(sort).expect("a row").name == "B"
                }
                // an id that is no row: nothing is inside it
                "Sample.NoRow" => {
                    let none = crate::ast::GlobalId(u32::MAX - 7);
                    m.field(none, &nm("a")).is_some()
                        || m.global(none).is_some()
                        || !table.named("foo").is_empty()
                }
                // the control: a look that the whole view holds
                "Sample.Has" => !table.named("foo").is_empty(),
                // the order of two ids
                "Sample.Order" => id("a").0 < id("b").0,
                // the words of a refusal that the plug-in drops
                "Sample.Words" => {
                    let scope = GuestScope {
                        uses: super::leaves(&["M.{foo}"]),
                        ..Default::default()
                    };
                    match m.term(&mut names, &mut g, place("x", "x"), &scope) {
                        Ok(_) => false,
                        Err(r) => format!("{:?}", r.message).contains("private"),
                    }
                }
                _ => unreachable!(),
            };
            let mut n = g.constructor_ref(vec![id("z")], at);
            if yes {
                let s = g.constructor_ref(vec![id("s")], at);
                n = g.app(s, Argument::Explicit(n), at);
            }
            n
        };
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let x = names.name(&nm("x"), at)?;
        m.submit(&names, &g.function(x, ty)?);
        Ok(())
    }
}

/// A plug-in that learns of other modules' tables only what it asks for by name ([`Filling::named`], [`Scope::export`]) and what the terms tell that
/// antt reads for it, but for `Ask.Own`. `edited`: its own sources are the edited ones, as in the third check of a case and the fourth.
struct Asker {
    edited: bool,
}

const FOO_OR_Z: &str = "x foo z";
const OWN: &str = "x ⟦foo⟧";
const INFIX: &str = "x z ⊕ z ⊕ z";
const BASE: &str = "b c d e";
/// Each of these: the name that is declared, its type, and in the last word its body.
const PROVES: &str = "x Id N c z refl";
const TOP: &str = "x Id N m z refl";
const LEMMA: &str = "q Id N c z refl";
const BY_LEMMA: &str = "x Id N c z q";
const CON: &str = "x U.u";
const BY_PATH: &str = "x M.K.U M.K.k";
const PROJECTS: &str = "x M.N M.r.b";

impl Plugin for Asker {
    fn root(&self) -> &str {
        "Ask"
    }
    fn describe(&self) -> String {
        "a plug-in that asks by name".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(
            [
                "Ask.Name",
                "Ask.Mark",
                "Ask.Implicit",
                "Ask.Levels",
                "Ask.Instance",
                "Ask.Term",
                "Ask.Hint",
                "Ask.Handed",
                "Ask.Shared",
                "Ask.Idle",
                "Ask.Infix",
                "Ask.Own",
                "Ask.Syn",
                "Ask.Walk",
                "Ask.Uses",
                "Ask.All",
                "Ask.Base",
                "Ask.Over",
                "Ask.Proves",
                "Ask.Calls",
                "Ask.CallsE",
                "Ask.Top",
                "Ask.Lemma",
                "Ask.ByLemma",
                "Ask.Mid",
                "Ask.Cites",
                "Ask.Kept",
                "Ask.CitesKept",
                "Ask.Unasked",
                "Ask.Shut",
                "Ask.Leaves",
                "Ask.Hidden",
                "Ask.Block",
                "Ask.Far",
                "Ask.Field",
                "Ask.Con",
                "Ask.Outer",
                "Ask.Inner",
                "Ask.Bottom",
                "Ask.FarOwn",
                "Ask.Keeps",
                "Ask.Keeps.Below",
                "Ask.ByPath",
                "Ask.BothWays",
                "Ask.Projects",
                "Ask.Holds",
                "Ask.Holds.Below",
                "Ask.Home",
                "Ask.Home.Below",
                "Ask.Home.Syn",
                "Ask.Beside",
                "Ask.NthU",
                "Ask.Nthu",
                "Ask.NthR",
                "Ask.NthP",
                "Ask.Unfh",
                "Ask.Unfk",
                "Ask.UnfPast",
                "Ask.UnfNowhere",
                "Ask.Home.Unfolds",
                "Ask.BesideUnfolds",
                "Ask.BesideBlock",
            ],
            name,
        ))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = |text: &str, imports: &[&str]| {
            Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    text,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: (imports.iter())
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.to_string(),
                        at: crate::span::Handle(1).into(),
                    })
                    .collect(),
                ..BuiltModule::default()
            })
        };
        let module = match name {
            "Ask.Name" | "Ask.Mark" | "Ask.Implicit" | "Ask.Levels" | "Ask.Instance" => {
                built("x", &["M"])
            }
            "Ask.Term" => built(FOO_OR_Z, &["M"]),
            "Ask.Handed" => built(FOO_OR_Z, &["M", "D", "K1", "K2"]),
            "Ask.Shared" | "Ask.Idle" => built("x z", &["M"]),
            "Ask.Infix" => built(INFIX, &["M"]),
            "Ask.Own" => built(OWN, &["M"]),
            "Ask.Syn" | "Ask.Walk" => built("", &[]),
            "Ask.Uses" => built(OWN, &["M", "Ask.Walk"]),
            "Ask.All" => built("x", &["M"]),
            "Ask.Base" => built(BASE, &["M"]),
            "Ask.Over" => built("x", &["M", "Ask.Base"]),
            "Ask.Proves" => built(PROVES, &["M", "Ask.Base"]),
            "Ask.Calls" | "Ask.CallsE" => built("m", &["M", "Ask.Base"]),
            "Ask.Top" => built(TOP, &["M", "Ask.Calls"]),
            "Ask.Lemma" => built(LEMMA, &["M", "Ask.Base"]),
            "Ask.ByLemma" => built(BY_LEMMA, &["M", "Ask.Base", "Ask.Lemma"]),
            // (a text: [`texts`])
            "Ask.Mid" => None,
            "Ask.Cites" => built("x", &["M", "Ask.Mid"]),
            "Ask.Kept" => None,
            "Ask.CitesKept" => built("x", &["M", "Ask.Kept"]),
            "Ask.Unasked" | "Ask.Far" | "Ask.Field" | "Ask.Hint" => built("x", &["M"]),
            "Ask.Shut" | "Ask.Leaves" | "Ask.Hidden" | "Ask.Block" => built("x", &["D", "M"]),
            "Ask.Con" => built(CON, &["M"]),
            "Ask.ByPath" => built(BY_PATH, &["M"]),
            "Ask.BothWays" => built(BY_PATH, &["M", "Ask.Mid"]),
            "Ask.Projects" => built(PROJECTS, &["M"]),
            // (the module that it brings is for itself and the modules below it)
            "Ask.Holds" => None,
            "Ask.Holds.Below" => built("x", &["M", "Ask.Holds"]),
            // (three modules of the plug-in's own: the first passes on what the second passes on, which the third declares)
            "Ask.Outer" => None,
            "Ask.Inner" => None,
            "Ask.Bottom" => None,
            "Ask.FarOwn" => built("x", &["M", "Ask.Outer"]),
            // (what it brings is for itself and the modules below it, and is declared in no module that its own text imports)
            "Ask.Keeps" => None,
            "Ask.Keeps.Below" => built("x", &["M", "Ask.Keeps"]),
            // (a text with a private definition `p`. A module below it and one beside it cite that by number, and a module below it exports syntax)
            "Ask.Home" => None,
            "Ask.Home.Below" | "Ask.Beside" => built("x", &["M", "Ask.Home"]),
            "Ask.Home.Syn" => built("", &[]),
            // (each cites, by number, the item that its name ends in)
            "Ask.NthU" | "Ask.Nthu" | "Ask.NthR" | "Ask.NthP" => built("x", &["M"]),
            // (each has on its `unfolding` list a definition that it finds by number: [`unfolded`])
            "Ask.Unfh" | "Ask.Unfk" | "Ask.UnfPast" | "Ask.UnfNowhere" => built("x", &["M"]),
            "Ask.Home.Unfolds" | "Ask.BesideUnfolds" | "Ask.BesideBlock" => {
                built("x", &["M", "Ask.Home"])
            }
            _ => return Err("no such module".into()),
        };
        Ok(PluginModule {
            built: module,
            syntax: match name {
                "Ask.Own" | "Ask.Syn" | "Ask.Walk" | "Ask.Home.Syn" => vec!["⟦◌⟧".into()],
                _ => Vec::new(),
            },
            // (of what is generated, only these of `Ask.Base` move with the edit: `c`'s body, that of the helper which `d` calls, `e`'s type)
            identity: match (name, self.edited) {
                ("Ask.Base", true) => "edited".into(),
                _ => "first".into(),
            },
            keeps_its_imports: self.edited && name == "Ask.Kept",
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        // (`⟦cite-p⟧`: the last global that is named `p`, found by going through the numbers)
        if let Some(name) = at.text().strip_prefix("cite-") {
            let rows = (0..1 << 16)
                .chain(
                    (0..16u32)
                        .flat_map(|lane| (0..1 << 12).map(move |n| (1 << 31) + (lane << 23) + n)),
                )
                .map(crate::ast::GlobalId);
            let rows = rows.filter_map(|g| Some((g, cx.global(g)?.name == name)));
            let (g, _) = Vec::from_iter(rows.filter(|(_, named)| *named))
                .pop()
                .expect("declared");
            return Ok(cx.group().global(g, at.whole));
        }
        let yes = match at.module {
            // it goes through a table that it is handed: that of an import that is stated for the module whose own syntax this is, or of a
            // module that the text in hand imports
            "Ask.Own" | "Ask.Walk" => {
                let m = cx.exports("M").expect("stated, or imported");
                m.names.iter().any(|row| row.spelling == at.text())
            }
            // by name, of a module that the text in hand imports and the exporter does not
            // (what stands in the bracket need be no name: then `M` exports nothing under it)
            _ => crate::names::Name::read(at.text())
                .is_ok_and(|name| !cx.export("M", &name).is_empty()),
        };
        let (z, s) = (cx.export("M", &nm("z")), cx.export("M", &nm("s")));
        Ok(number(cx.group(), (z, s), yes, at.whole))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        if ["Ask.Syn", "Ask.Walk", "Ask.Home.Syn"].contains(&name) {
            return Ok(());
        }
        let id = |m: &mut Filling<'_, 't>, module: &str, n: &str| m.named(module, &nm(n))[0].global;
        let numerals = (vec![id(&mut m, "M", "z")], vec![id(&mut m, "M", "s")]);
        let at = Span::new(0, 1);
        // `x : Type 0`, `x = U`; or `x : U`, `x = u`, the constructor's node made first
        if let Some(cited) = name.strip_prefix("Ask.Nth") {
            let mut g = m.builder().group(&[], &[]);
            let (body, ty) = match cited {
                "u" => (
                    g.constructor_ref(vec![by_number(&m, cited)], at),
                    g.global(by_number(&m, "U"), at),
                ),
                _ => (
                    g.global(by_number(&m, cited), at),
                    g.universe(Level::num(0), at),
                ),
            };
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let x = names.name(&nm("x"), at)?;
            m.submit(&names, &g.function(x, ty)?);
            return Ok(());
        }
        // `x : N`, `x = z`, under the line `unfolding d`, which is the function's own or that of a `mutual` block around it
        if let Some(d) = unfolded(name) {
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let body = g.constructor_ref(numerals.0, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let listed = match name {
                // (a number that the session has no global for; a place past the end of the module's text)
                "Ask.UnfPast" => (at, crate::ast::GlobalId(u32::MAX)),
                "Ask.UnfNowhere" => (Span::new(7, 9), by_number(&m, d)),
                _ => (at, by_number(&m, d)),
            };
            let x = names.name(&nm("x"), at)?;
            if name == "Ask.BesideBlock" {
                let sealing = Sealing {
                    unfolding: vec![listed],
                    ..Default::default()
                };
                let block = mutual_with(&[], vec![g.function(x, ty)?], false, sealing)?;
                m.submit(&names, &block);
            } else {
                g.unfold(listed.1, listed.0);
                m.submit(&names, &g.function(x, ty)?);
            }
            return Ok(());
        }
        let brings = |trees: &[&str]| GuestScope {
            uses: super::leaves(trees),
            ..Default::default()
        };
        // of a module that holds a proof: where its text has the statement and the proof, and the trees under which antt reads them
        let trees: &[&str] = match name {
            "Ask.Proves" | "Ask.Lemma" => &["Ask.Base.{c}", "M.{N, z}"],
            "Ask.Top" => &["Ask.Calls.{m}", "M.{N, z}"],
            "Ask.ByLemma" => &["Ask.Base.{c}", "Ask.Lemma.{q}", "M.{N, z}"],
            "Ask.ByPath" | "Ask.BothWays" | "Ask.Projects" => &["M"],
            _ => &[],
        };
        let proof = (!trees.is_empty()).then(|| {
            let last = m.written(0).rfind(' ').expect("words");
            let scope = brings(trees);
            let (stated, proved) = (Span::new(2, last), Span::new(last + 1, m.written(0).len()));
            (stated, proved, scope)
        });
        let mut g = m.builder().group(&[], &[]);
        let ty = match (&proof, name) {
            (Some((stated, _, scope)), _) => m.term(&mut names, &mut g, *stated, scope)?,
            (
                None,
                "Ask.Cites" | "Ask.CitesKept" | "Ask.Unasked" | "Ask.Shut" | "Ask.Holds.Below",
            ) => g.global(by_number(&m, "U"), at),
            (None, "Ask.Far" | "Ask.Leaves" | "Ask.Con" | "Ask.Field") => {
                g.global(id(&mut m, "M", "U"), at)
            }
            (None, "Ask.FarOwn") => g.global(id(&mut m, "Ask.Outer", "U"), at),
            (None, "Ask.Keeps.Below") => g.global(id(&mut m, "Ask.Keeps", "U"), at),
            (None, _) => g.global(id(&mut m, "M", "N"), at),
        };
        let body = match name {
            _ if proof.is_some() => {
                let (_, proved, scope) = proof.as_ref().expect("just asked");
                m.term(&mut names, &mut g, *proved, scope)?
            }
            "Ask.Name" => {
                let yes = !m.named("M", &nm("foo")).is_empty();
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.Hidden" | "Ask.Block" => {
                let of = if name == "Ask.Block" { "D.B" } else { "D" };
                let yes = !m.named(of, &nm("foo")).is_empty();
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.All" => {
                let mut tables = m.imports().iter().filter_map(|(_, t)| t.as_ref().ok());
                let yes = tables.any(|t| t.names.iter().any(|row| row.spelling == "foo"));
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.Mark" => {
                let yes = m.named("M", &nm("foo"))[0].unfold;
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.Implicit" => {
                let f = id(&mut m, "M", "f");
                let told = m.implicit_arguments(f);
                let yes = told == Some(&[Some(crate::ast::ImplicitBinder::in_braces("n"))]);
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.Levels" => {
                let f = id(&mut m, "M", "f");
                let yes = m.level_names(f) == Some(&["a".to_string()]);
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.Instance" => {
                let f = id(&mut m, "M", "f");
                let yes = m.is_an_instance(f);
                number(&mut g, numerals.clone(), yes, at)
            }
            // by the advice of a refusal that it drops
            "Ask.Hint" => {
                let read = m.term(&mut names, &mut g, at, &brings(&["M.{K-foo}"]));
                let yes = read.is_err_and(|it| it.message.to_string().contains("K.foo"));
                number(&mut g, numerals.clone(), yes, at)
            }
            // `foo` under a line that brings it; if antt refuses that, `z`
            "Ask.Term" | "Ask.Handed" => {
                let foo = brings(&["M.{foo}"]);
                match m.term(&mut names, &mut g, place(FOO_OR_Z, "foo"), &foo) {
                    Ok(n) => n,
                    Err(_) => {
                        let z = brings(&["M.{z}"]);
                        m.term(&mut names, &mut g, place(FOO_OR_Z, "z"), &z)?
                    }
                }
            }
            "Ask.Shared" => {
                let z = brings(&["M.{z}"]);
                m.term(&mut names, &mut g, place("x z", "z"), &z)?
            }
            // `z` under a line that also brings `foo`, which nothing uses
            "Ask.Idle" => {
                let scope = brings(&["M.{z, foo}"]);
                m.term(&mut names, &mut g, place("x z", "z"), &scope)?
            }
            "Ask.Infix" => {
                let scope = brings(&["M.{z, ◌⊕◌}"]);
                m.term(&mut names, &mut g, place(INFIX, "z ⊕ z ⊕ z"), &scope)?
            }
            "Ask.Own" => {
                let own = brings(&["Ask.Own.{syntax ⟦◌⟧}"]);
                m.term(&mut names, &mut g, place(OWN, "⟦foo⟧"), &own)?
            }
            // (the syntax is another module's, and the leaf for `M` brings no item: it lets the use be handed `M`'s table)
            "Ask.Uses" => {
                let scope = brings(&["Ask.Walk.{syntax ⟦◌⟧}", "M"]);
                m.term(&mut names, &mut g, place(OWN, "⟦foo⟧"), &scope)?
            }
            "Ask.Base" => number(&mut g, numerals.clone(), false, at),
            "Ask.Over" => g.global(id(&mut m, "Ask.Base", "b"), at),
            "Ask.Calls" => g.global(id(&mut m, "Ask.Base", "c"), at),
            "Ask.CallsE" => g.global(id(&mut m, "Ask.Base", "e"), at),
            // (`K` declares `k`: no import that is stated)
            "Ask.Cites" | "Ask.CitesKept" | "Ask.Unasked" | "Ask.Shut" | "Ask.Holds.Below" => {
                g.global(by_number(&m, "k"), at)
            }
            "Ask.Far" | "Ask.Leaves" => g.global(id(&mut m, "M", "k"), at),
            "Ask.FarOwn" => g.global(id(&mut m, "Ask.Outer", "k"), at),
            "Ask.Keeps.Below" => g.global(id(&mut m, "Ask.Keeps", "k"), at),
            "Ask.Home.Below" | "Ask.Beside" => g.global(by_number(&m, "p"), at),
            // (a constructor and a field have no rows in the table of a module that passes their type on)
            "Ask.Con" => {
                let u = brings(&["M.{U}"]);
                m.term(&mut names, &mut g, place(CON, "U.u"), &u)?
            }
            "Ask.Field" => {
                let record = id(&mut m, "M", "R");
                let a = m.field(record, &nm("a")).expect("a field");
                let (a, r) = (g.global(a, at), g.global(id(&mut m, "M", "r"), at));
                g.app(a, Argument::Explicit(r), at)
            }
            _ => unreachable!(),
        };
        g.clause(Lhs::Alias, body, Vec::new(), at);
        if name == "Ask.Lemma" {
            g.set_abstract();
        }
        let x = names.name(&nm(&m.written(0)[..1]), at)?;
        m.submit(&names, &g.function(x, ty)?);
        if name == "Ask.Base" {
            let at = place(BASE, "c");
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let body = number(&mut g, numerals.clone(), self.edited, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let c = names.name(&nm("c"), at)?;
            m.submit(&names, &g.function(c, ty)?);
            // `d` calls a helper that no table shows
            let at = place(BASE, "d");
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let body = number(&mut g, numerals, self.edited, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let helper = names.generated(&nm("h"), &self.describe(), at)?;
            let helper = m.submit(&names, &g.function(helper, ty)?).generated[0].1;
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let body = g.global(helper, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let d = names.name(&nm("d"), at)?;
            m.submit(&names, &g.function(d, ty)?);
            // `e : N`, and after the edit `e : R`
            let at = place(BASE, "e");
            let mut g = m.builder().group(&[], &[]);
            let (ty, body) = match self.edited {
                false => (
                    id(&mut m, "M", "N"),
                    g.constructor_ref(vec![id(&mut m, "M", "z")], at),
                ),
                true => (id(&mut m, "M", "R"), g.global(id(&mut m, "M", "r"), at)),
            };
            let ty = g.global(ty, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let e = names.name(&nm("e"), at)?;
            m.submit(&names, &g.function(e, ty)?);
        }
        Ok(())
    }
}

/// What stands on the `unfolding` list of the filled module `module`, if it is one of those that have such a list.
fn unfolded(module: &str) -> Option<&'static str> {
    match module {
        "Ask.Unfh" => Some("h"),
        "Ask.Unfk" => Some("k"),
        "Ask.UnfPast" | "Ask.UnfNowhere" => Some("N"),
        "Ask.Home.Unfolds" | "Ask.BesideUnfolds" | "Ask.BesideBlock" => Some("p"),
        _ => None,
    }
}

/// The id of the last row of the session's table of globals that is named `name`, found by going through the numbers: how a plug-in comes by the
/// id of an item that no table has shown it.
fn by_number(m: &Filling<'_, '_>, name: &str) -> crate::ast::GlobalId {
    let rows = (0..1 << 16)
        .chain((0..16u32).flat_map(|lane| (0..1 << 12).map(move |n| (1 << 31) + (lane << 23) + n)))
        .map(crate::ast::GlobalId);
    let rows = rows.filter_map(|g| Some((g, m.global(g)?)));
    let named = Vec::from_iter(rows.filter(|(_, row)| row.name == name)).pop();
    named.expect("a module below declares it").0
}

/// `s z` if `yes`, else `z`.
fn number(
    g: &mut Group<'_>,
    (z, s): (Vec<crate::ast::GlobalId>, Vec<crate::ast::GlobalId>),
    yes: bool,
    at: Span,
) -> Node {
    let mut n = g.constructor_ref(z, at);
    if yes {
        let s = g.constructor_ref(s, at);
        n = g.app(s, Argument::Explicit(n), at);
    }
    n
}

type Seen = (bool, bool, String);

/// The texts of the modules that the two plug-ins have and do not build, which the resolver behind them has. `edited`: `Ask.Mid` no
/// longer imports `K`, of which it hands nothing on, and the `p` of `Ask.Home` is `pub`.
fn texts(edited: bool) -> impl Iterator<Item = (String, String)> {
    [
        ("Sample.Syn", "from M use N\nuse Lib\n"),
        ("Sample.Syn2", "from M use N\n"),
        (
            "Ask.Mid",
            match edited {
                false => "from M use N\nuse K\n",
                true => "from M use N\n",
            },
        ),
        ("Ask.Kept", "from M use N\nuse K\n\npub T : Type 0\nT = N\n"),
        ("Ask.Outer", "pub from Ask.Inner use U, k\n"),
        ("Ask.Inner", "pub from Ask.Bottom use U, k\n"),
        ("Ask.Bottom", K),
        ("Ask.Keeps", "from Ask.Outer use U, k\n"),
        ("Ask.Holds", "use Ask.Bottom\n"),
        (
            "Ask.Home",
            match edited {
                false => "from M use N, z\n\nabbrev p : N\np = z\n",
                true => "from M use N, z\n\nabbrev pub p : N\np = z\n",
            },
        ),
    ]
    .into_iter()
    .map(|(name, text)| (name.to_string(), text.to_string()))
}

/// One check of `User` over the cache `dir`: whether all was accepted, whether `watched` was taken from its cached file, and the value of `User`'s `y`.
/// `session_wanted`: as [`CheckOptions::session_wanted`]. Without it, which is how `antt check` runs, a cached file is judged by the files of
/// the modules that it looked at, with those modules unopened, and there is no value to be had. Where not all was accepted, the words of the
/// first refusal in `watched` stand in the value's place.
/// `edited`: [`Asker::edited`].
fn over(
    dir: &std::path::Path,
    files: &[(&str, String)],
    watched: &str,
    session_wanted: bool,
    edited: bool,
) -> Seen {
    let dir = dir.to_path_buf();
    let files: Vec<(String, String)> =
        (files.iter().map(|(n, s)| (n.to_string(), s.clone()))).collect();
    let watched = watched.to_string();
    let (opened, a, b, c) = antt_terms::with_large_stack(move |stack| {
        let plugins: Vec<Arc<dyn Plugin>> = vec![Arc::new(Looker), Arc::new(Asker { edited })];
        let plugins = Plugins::new(plugins).expect("a root each");
        let inner = Box::new(MemoryModules(Map::from_iter(
            files.into_iter().chain(texts(edited)),
        )));
        let opts = CheckOptions {
            cache: Some(Cache { dir, threads: 0 }),
            session_wanted,
            ..CheckOptions::on(stack)
        };
        let c = check_modules(
            &["User".to_string()],
            &mut WithPlugins::new(inner, plugins).expect("each root is a library"),
            opts,
        )
        .expect("the session opens");
        let w = c.module(&watched).expect("the watched module");
        let opened =
            !matches!(w.checked_file, crate::session::CheckedFile::Held(it) if it.unopened());
        (
            opened.then(|| watched.clone()),
            c.accepted(),
            matches!(w.origin, ModuleOrigin::Artifact { .. }),
            match (c.accepted(), session_wanted) {
                (true, true) => super::computes_to(&c, "User", "y").expect("a value"),
                (true, false) => String::new(),
                (false, _) => (w.decls.iter().flat_map(|d| &d.errors).next())
                    .map_or(String::new(), |e| e.message.finding().to_string()),
            },
        )
    });
    OPENED.with_borrow_mut(|all| all.extend(opened));
    (a, b, c)
}

thread_local! {
    /// the modules that [`over`] watched and that were not left unopened
    static OPENED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// What the four checks of a case told and left behind.
struct Ran {
    cold: Seen,
    over_the_cache: Seen,
    from_scratch: Seen,
    /// for each module that was asked about, its cached file after the second check, after the third, and after the fourth, whose cache is
    /// another
    files: Vec<[Vec<u8>; 3]>,
}

/// The four checks of a case. `watched`: the module whose cached file is at stake. `more`: further modules, each with its first and its edited text.
/// `files_of`: the modules whose cached files are read ([`Ran::files`]).
fn run(
    tag: &str,
    watched: &str,
    user: &str,
    (m1, m2): (&str, &str),
    more: &[(&str, &str, &str)],
    session_wanted: bool,
    files_of: &[&str],
) -> Ran {
    let base = std::env::temp_dir().join(format!(
        "antt-looks-{tag}-{session_wanted}-{}",
        std::process::id()
    ));
    let (warm, fresh) = (base.join("warm"), base.join("fresh"));
    let _ = std::fs::remove_dir_all(&base);
    let texts = |edited: bool| {
        let mut f = vec![
            ("User", user.to_string()),
            ("M", (if edited { m2 } else { m1 }).to_string()),
        ];
        f.extend((more.iter()).map(|(n, a, b)| (*n, (if edited { *b } else { *a }).to_string())));
        f
    };
    let files_in = |dir: &std::path::Path| -> Vec<Vec<u8>> {
        let (dir, threads) = (dir.to_path_buf(), 0);
        let cache = Cache { dir, threads };
        let read = |module: &&str| std::fs::read(cache.path_of(module)).expect("its cached file");
        files_of.iter().map(read).collect()
    };
    let cold = over(&warm, &texts(false), watched, session_wanted, false);
    // (The control: with nothing changed the file holds. Without the record of what was judged, by which the root's file would not be looked at. The check after the edit goes by the
    // record that this one leaves.)
    super::without_the_record(&warm);
    let again = over(&warm, &texts(false), watched, session_wanted, false);
    let before = files_in(&warm);
    // (Twice, and the two held to each other: over `warm` with the record of what was judged, if the run `again` has left one there, and over a copy of `warm` without it, where each
    // root's file is judged whether or not the edit reaches it. With `session_wanted` no record is kept, and the two are one road.)
    let over_the_cache = super::on_both_roads(&warm, |dir| {
        over(&dir, &texts(true), watched, session_wanted, true)
    });
    let after = files_in(&warm);
    let from_scratch = over(&fresh, &texts(true), watched, session_wanted, true);
    let anew = files_in(&fresh);
    let _ = std::fs::remove_dir_all(&base);
    assert!(
        cold.0 && !cold.1,
        "{tag}: the first check, over an empty cache, is to accept all and to take nothing from the cache: {cold:?}"
    );
    assert_eq!(
        again,
        (true, true, cold.2.clone()),
        "{tag}: with nothing changed the module is loaded"
    );
    Ran {
        cold,
        over_the_cache,
        from_scratch,
        files: (before.into_iter().zip(after).zip(anew))
            .map(|((before, after), anew)| [before, after, anew])
            .collect(),
    }
}

/// [`run`], of an edit that moves the answer. It answers with the third check and the fourth.
fn case(
    tag: &str,
    watched: &str,
    user: &str,
    m: (&str, &str),
    more: &[(&str, &str, &str)],
    session_wanted: bool,
) -> [Seen; 2] {
    let ran = run(tag, watched, user, m, more, session_wanted, &[]);
    assert!(
        ran.from_scratch.0 && (ran.from_scratch.2 != ran.cold.2 || !session_wanted),
        "{tag}: the edit moves the answer: {:?}",
        ran.from_scratch
    );
    [ran.over_the_cache, ran.from_scratch]
}

/// The case holds, on both roads by which a cached file is judged: after the edit the watched module is read again, and the check over the
/// cache tells what a check from scratch tells.
#[track_caller]
fn held(tag: &str, watched: &str, user: &str, m: (&str, &str), more: &[(&str, &str, &str)]) {
    for session_wanted in [true, false] {
        let [over_the_cache, from_scratch] = case(tag, watched, user, m, more, session_wanted);
        assert_eq!(
            over_the_cache, from_scratch,
            "{tag}: a check over the cache differs from one from scratch (session wanted: {session_wanted})"
        );
    }
}

/// [`held`], of an edit that need not move `y`, or after which not all is accepted: on both roads the watched module is read again, and the check
/// over the cache tells what a check from scratch tells. It answers whether that accepts all.
#[track_caller]
fn read_again(
    tag: &str,
    watched: &str,
    user: &str,
    m: (&str, &str),
    more: &[(&str, &str, &str)],
) -> bool {
    let accepted = [true, false].map(|session_wanted| {
        let ran = run(tag, watched, user, m, more, session_wanted, &[]);
        assert_eq!(
            ran.over_the_cache, ran.from_scratch,
            "{tag}: a check over the cache differs from one from scratch (session wanted: {session_wanted})"
        );
        ran.from_scratch.0
    });
    accepted[0] && accepted[1]
}

/// The edit moves the file of the module `lower`, and nothing that the watched module's check looked at. So, on both roads, the watched module is
/// taken from its cached file, and a check from scratch tells the same and writes that file again byte for byte.
#[track_caller]
fn kept(
    tag: &str,
    (watched, lower): (&str, &str),
    user: &str,
    m: (&str, &str),
    more: &[(&str, &str, &str)],
) {
    for session_wanted in [true, false] {
        let ran = run(
            tag,
            watched,
            user,
            m,
            more,
            session_wanted,
            &[watched, lower],
        );
        let [[first, taken, anew], [lower_first, lower_edited, _]] = &ran.files[..] else {
            unreachable!("two modules' files")
        };
        assert!(
            lower_first != lower_edited,
            "{tag}: the edit moves the file of `{lower}`"
        );
        assert_eq!(
            ran.over_the_cache,
            (true, true, ran.from_scratch.2.clone()),
            "{tag}: the module is taken from its cached file, and the check tells what one from scratch tells (session wanted: {session_wanted})"
        );
        assert!(ran.from_scratch.0, "{tag}: {:?}", ran.from_scratch);
        assert!(
            first == taken && taken == anew,
            "{tag}: the file of `{watched}` keeps its bytes (session wanted: {session_wanted})"
        );
    }
}

fn filled(m: &str) -> String {
    format!("from Sample.{m} use x\nfrom M use N\n\nabbrev pub y : N\ny = x\n")
}

fn asking(m: &str) -> String {
    format!("from Ask.{m} use x\nfrom M use N\n\nabbrev pub y : N\ny = x\n")
}

fn syntax(names: &str, body: &str) -> String {
    format!(
        "from Sample.Syn use syntax ⟦◌⟧\nfrom M use {names}\n\nabbrev pub y : N\ny = ⟦{body}⟧\n"
    )
}

/// `M` with a record `R` of these fields and a value `r` of it.
fn record(fields: &str, value: &str) -> String {
    format!(
        "{NAT}pub record R : Type 0 where\n{fields}\nabbrev pub r : R\nr = record {{ {value} }}\n"
    )
}

fn one_field() -> String {
    record("  pub a : N\n", "a = z")
}

fn two_fields() -> String {
    record("  pub a : N\n  pub b : N\n", "a = z; b = s z")
}

/// `M` with a `mutual` block of two data types, the constructor `c` under the first or the second.
fn mutual(under_b: bool) -> String {
    format!(
        "{NAT}mutual\n  pub data A : Type 0 where\n    a0 : A\n{}  pub data B : Type 0 where\n    b0 : B\n{}",
        if under_b { "" } else { "    c : A\n" },
        if under_b { "    c : B\n" } else { "" }
    )
}

const E: &str = "pub data E : Type 0 where\n  e : E\n";
const E_AND_FOO: &str =
    "pub data E : Type 0 where\n  e : E\n\npub data F : Type 0 where\n  foo : F\n";
/// `Lib` hands `Deep` on, and neither moves.
const LIB: [(&str, &str, &str); 2] = [("Lib", "pub use Deep\n", "pub use Deep\n"), ("Deep", E, E)];

/// The controls: looks that the hash of a whole view holds, with no need of marks.
#[test]
fn a_plugin_is_held_to_the_tables_that_it_is_handed() {
    let (m, has) = (
        one_field(),
        format!("{}\nabbrev pub foo : N\nfoo = z\n", one_field()),
    );
    held("fill-has", "Sample.Has", &filled("Has"), (&m, &has), &[]);
    // (`Filling::imports`)
    held("fill-all", "Ask.All", &asking("All"), (&m, &has), &[]);
    let own = [
        (
            "Lib",
            "pub use Deep\n",
            "pub use Deep\npub data F : Type 0 where\n  foo : F\n",
        ),
        ("Deep", E, E),
    ];
    held("build-lib", "User", &syntax("N", "lib"), (&m, &m), &own);
    // (a row that denotes a module, of a table that the text in hand imports itself)
    let user =
        "from Sample.Syn2 use syntax ⟦◌⟧\nuse Lib\nfrom M use N\n\nabbrev pub y : N\ny = ⟦sub⟧\n";
    let deep = [
        ("Lib", "pub use Deep\n", "pub use Deep\n"),
        ("Deep", E, E_AND_FOO),
    ];
    held("build-row", "User", user, (&m, &m), &deep);
}

/// `Filling::field`: whether an item has something inside it, found or not. And `Filling::global`: a row's kind, of a row that the
/// plug-in does not go on to cite.
#[test]
fn a_filled_module_is_held_to_what_its_plugin_asked_of_an_item() {
    held(
        "fill-field",
        "Sample.Field",
        &filled("Field"),
        (&one_field(), &two_fields()),
        &[],
    );
    let private = record("  a : N\n", "a = z");
    held(
        "fill-pub",
        "Sample.Pub",
        &filled("Pub"),
        (&one_field(), &private),
        &[],
    );
    held(
        "fill-sort",
        "Sample.Sort",
        &filled("Sort"),
        (&mutual(false), &mutual(true)),
        &[],
    );
}

/// A question about an id that is no row is answered "nothing", as it was before the looks were recorded, and leaves nothing behind.
#[test]
fn a_question_that_can_have_no_answer_costs_the_filled_module_nothing() {
    let has = format!("{}\nabbrev pub foo : N\nfoo = z\n", one_field());
    held(
        "fill-no-row",
        "Sample.NoRow",
        &filled("NoRow"),
        (&one_field(), &has),
        &[],
    );
}

/// `Scope::global`: a row's kind, of a row that the plug-in does not go on to cite.
#[test]
fn a_use_of_syntax_is_held_to_the_rows_that_its_plugin_asked_for() {
    held(
        "build-sort",
        "User",
        &syntax("N", "sort"),
        (&mutual(false), &mutual(true)),
        &LIB,
    );
}

/// A refusal is the plug-in's to drop (`Scope::term`, `Filling::term`). What antt looked at on the way to it stands in no tree, and is held all the same:
/// here, that `R` has no field `b`.
#[test]
fn what_was_looked_at_on_the_way_to_a_refusal_that_a_plugin_drops_is_held() {
    held(
        "fill-drop",
        "Sample.Drop",
        &filled("Drop"),
        (&one_field(), &two_fields()),
        &[],
    );
    held(
        "build-drop",
        "User",
        &syntax("N, R, r, z", "R.b r | z"),
        (&one_field(), &two_fields()),
        &LIB,
    );
}

/// From a table that the exporting module's text imports, a plug-in can step on through a row that denotes a module
/// (`ModuleExports::module_named`, `ModuleRow::table`). The file that uses the syntax is held to that table too (`artifact::led_into`).
#[test]
fn a_use_of_syntax_is_held_to_the_tables_behind_the_rows_of_what_its_plugin_reaches() {
    let deep = [
        ("Lib", "pub use Deep\n", "pub use Deep\n"),
        ("Deep", E, E_AND_FOO),
    ];
    held(
        "build-sub",
        "User",
        &syntax("N", "sub"),
        (&one_field(), &one_field()),
        &deep,
    );
}

/// What the cache does not hold, a plug-in may not go by ([`Plugin`]'s list). One that does is served what it made before: a row's `site`, which moves
/// with a comment line; the order of two ids, which is the order of two declarations.
#[test]
fn a_plugin_that_goes_by_what_the_cache_does_not_hold_is_served_what_it_made_before() {
    let commented = one_field().replacen("pub record", "-- a comment\npub record", 1);
    let (a, b) = ("\nabbrev pub a : N\na = z\n", "\nabbrev pub b : N\nb = z\n");
    let in_order = |x: &str, y: &str| format!("{}{x}{y}", one_field());
    for (tag, watched, user, m1, m2) in [
        (
            "fill-site",
            "Sample.Site",
            filled("Site"),
            one_field(),
            commented.clone(),
        ),
        (
            "build-site",
            "User",
            syntax("N", "site"),
            one_field(),
            commented,
        ),
        (
            "fill-order",
            "Sample.Order",
            filled("Order"),
            in_order(a, b),
            in_order(b, a),
        ),
    ] {
        let [over_the_cache, from_scratch] = case(tag, watched, &user, (&m1, &m2), &LIB, true);
        assert!(
            over_the_cache.1,
            "{tag}: the module was to be taken from its cached file"
        );
        assert_ne!(
            over_the_cache.2, from_scratch.2,
            "{tag}: the check over the cache tells what a check from scratch tells. If this look is recorded now, move the case to those that hold"
        );
    }
}

/// A plug-in that is handed a view of a table cannot read which spellings the view leaves out ([`crate::scope::LeftOut`]). So a private name comes and goes, and the file of a module that
/// holds the whole view stays. But antt may tell the plug-in of one such spelling, in a refusal ("it is private to …") that the plug-in drops: then the file is held to that spelling.
#[test]
fn a_private_name_moves_only_the_files_that_asked_for_it() {
    let m = one_field();
    let with_a_private_name = format!("{m}\nabbrev foo : N\nfoo = z\n");
    for (tag, edit) in [
        ("comes", (&*m, &*with_a_private_name)),
        ("goes", (&*with_a_private_name, &*m)),
    ] {
        let tagged = |what: &str| format!("{what}-{tag}");
        let (has, whole, words) = (filled("Has"), syntax("N", "whole"), filled("Words"));
        kept(&tagged("fill"), ("Sample.Has", "M"), &has, edit, &[]);
        kept(&tagged("build"), ("User", "M"), &whole, edit, &LIB);
        // (this plug-in has taken the whole view of `M` too)
        held(&tagged("words"), "Sample.Words", &words, edit, &[]);
    }
    // (a private row that denotes a module, under another name)
    let [before, after] = ["B", "D"].map(|name| format!("use Deep as {name}\n\n{m}"));
    let (edit, deep) = ((&*before, &*after), [("Deep", E, E)]);
    kept("module", ("Sample.Has", "M"), &filled("Has"), edit, &deep);
}

/// `M` with one more definition at its end.
fn with(m: &str, name: &str, value: &str) -> String {
    format!("{m}\nabbrev pub {name} : N\n{name} = {value}\n")
}

/// `Filling::named`: the filled module is held to what the table says of the spelling that was asked for, found or not. It is read again when
/// the name appears, goes, or is said something else of (here, whether it can be unfolded from outside).
#[test]
fn a_filled_module_is_held_to_the_names_that_its_plugin_asked_for() {
    let (m, foo) = (one_field(), with(&one_field(), "foo", "z"));
    let name = asking("Name");
    held("ask-appears", "Ask.Name", &name, (&m, &foo), &[]);
    held("ask-goes", "Ask.Name", &name, (&foo, &m), &[]);
    let sealed = foo.replace("abbrev pub foo", "pub foo");
    held(
        "ask-mark",
        "Ask.Mark",
        &asking("Mark"),
        (&sealed, &foo),
        &[],
    );
}

/// A term of the filled module reads `M.r.b` as a field. When `M` gains a child `r` the term is refused, over the cache too.
#[test]
fn a_filled_module_is_held_to_whether_a_definition_stands_beside_a_child() {
    let (alone, user) = (two_fields(), asking("Projects"));
    for line in ["mod r", "pub mod r"] {
        let beside = format!("{line}\n\n{alone}");
        let child = [("M.r", "", "")];
        let run = |tag, m| read_again(tag, "Ask.Projects", &user, m, &child);
        assert!(!run("ask-beside", (&alone, &beside)), "{line}");
        // (the module is filled over an `M` that is taken from its file)
        let later = [child[0], ("X", "use M\n", "use M\nuse Ask.Projects\n")];
        let m = (&*beside, &*beside);
        let user = "use X\nfrom M use N, z\n\nabbrev pub y : N\ny = z\n";
        assert!(!read_again("ask-later", "X", user, m, &later), "{line}");
    }
}

/// `Filling::implicit_arguments` holds the filled module by itself: the plug-in found the row by name.
#[test]
fn a_filled_module_is_held_to_the_implicit_arguments_that_it_asked_for() {
    let m = |signature: &str, clause: &str| {
        format!("{NAT}pub data At (n : N) : Type 0 where\n\npub f : {signature}\n{clause} = z\n")
    };
    let first = m("{n : N} → At n → N", "f x");
    for (tag, edited) in [
        ("ask-shown", m("(n : N) → At n → N", "f n x")),
        ("ask-named", m("{k : N} → At k → N", "f x")),
    ] {
        let texts = (&*first, &*edited);
        held(tag, "Ask.Implicit", &asking("Implicit"), texts, &[]);
    }
}

/// So does `Filling::level_names`.
#[test]
fn a_filled_module_is_held_to_the_level_names_that_it_asked_for() {
    let m = |levels: &str| format!("{NAT}pub f {levels}: N\nf = z\n");
    for (tag, edited) in [("ask-no-level", m("")), ("ask-level-named", m("{b} "))] {
        let texts = (&*m("{a} "), &*edited);
        held(tag, "Ask.Levels", &asking("Levels"), texts, &[]);
    }
}

/// `Filling::is_an_instance` holds the filled module too, either way round.
#[test]
fn a_filled_module_is_held_to_whether_a_row_is_an_instance() {
    let m = |mark: &str| format!("{NAT}{mark}pub f : N\nf = z\n");
    let (plain, marked) = (m(""), m("instance "));
    for (tag, texts) in [
        ("ask-instance-comes", (&*plain, &*marked)),
        ("ask-instance-goes", (&*marked, &*plain)),
    ] {
        held(tag, "Ask.Instance", &asking("Instance"), texts, &[]);
    }
}

/// And to nothing else of the table: a name that nobody asked for comes, and the filled module's file keeps its bytes. So does that of a text
/// in which a use of syntax asks by name (`Scope::export`), of a module that the text imports.
#[test]
fn a_name_that_nobody_asked_for_moves_no_file_above() {
    let (m, bar) = (one_field(), with(&one_field(), "bar", "z"));
    let edit = (&*m, &*bar);
    kept("ask-unread", ("Ask.Name", "M"), &asking("Name"), edit, &[]);
    kept("build-unread", ("User", "M"), ASKS_IN_A_USE, edit, &[]);
    // (with the `foo` that the term names: a line that is refused a name asks the table what syntax it has, for the refusal's words)
    let (foo, bar) = (
        with(&m, "foo", "z"),
        with(&with(&m, "foo", "z"), "bar", "z"),
    );
    kept(
        "term-unread",
        ("Ask.Term", "M"),
        &asking("Term"),
        (&foo, &bar),
        &[],
    );
}

/// A name that a front end's import line brings and nothing uses holds the filled module to what the table says of it, and not to its type:
/// such a line is read by the code that reads a file's `use` line.
#[test]
fn a_name_that_a_guests_line_brings_and_nothing_uses_holds_the_module_to_its_row_alone() {
    let m = one_field();
    let foo = with(&m, "foo", "z");
    let other_type = format!("{m}\nabbrev pub foo : N → N\nfoo n = n\n");
    let idle = asking("Idle");
    kept(
        "guest-idle-type",
        ("Ask.Idle", "M"),
        &idle,
        (&foo, &other_type),
        &[],
    );
    let other_kind = format!("{m}\npub data foo : Type 0 where\n  only : foo\n");
    let edit = (&*foo, &*other_kind);
    assert!(read_again("guest-idle-kind", "Ask.Idle", &idle, edit, &[]));
}

/// A dotted name inside a use of a plug-in's syntax is a path only if the plug-in has antt read it ([`Scope::term`]): then
/// `K` is a dependency, and the text is read again when what it read of `K` moves. Where no reader reads the body, `K` is none, and is not
/// so much as loaded: the text's file says nothing of it, and keeps its bytes when `K` moves.
#[test]
fn a_dotted_name_in_a_bracket_is_a_path_only_if_antt_reads_it() {
    let m = one_field();
    // (the edit moves the type of `foo`, under which `y = K.foo` is ill typed)
    let more = [(
        "K",
        "from M use N, z\n\nabbrev pub foo : N\nfoo = z\n",
        "from M use N\n\nabbrev pub foo : N → N\nfoo n = n\n",
    )];
    // (the plug-in hands the body's two halves to antt's reader, the second if the first is refused)
    let read =
        "from Sample.Syn2 use syntax ⟦◌⟧\nfrom M use N\n\nabbrev pub y : N\ny = ⟦K.foo | K.foo⟧\n";
    assert!(!read_again("bracket-path", "User", read, (&m, &m), &more));
    // (The first half is refused, so the path stands in what the plug-in has read only for that reason. The reading that elaborates nothing goes on
    // past a refusal, and still tells the plug-in of this one: else it would never come to the path, and `K` would count as no dependency.)
    let behind_a_refusal = read.replace("⟦K.foo |", "⟦nope |");
    let edit = (&*m, &*m);
    assert!(!read_again(
        "bracket-path-behind-a-refusal",
        "User",
        &behind_a_refusal,
        edit,
        &more
    ));
    // (the plug-in asks a table for the body's text as one spelling, and finds none)
    let unread =
        "from Ask.Syn use syntax ⟦◌⟧\nuse M\nfrom M use N\n\nabbrev pub y : N\ny = ⟦ K.foo ⟧\n";
    for session_wanted in [true, false] {
        let ran = run(
            "bracket-lines",
            "User",
            unread,
            (&m, &m),
            &more,
            session_wanted,
            &["User"],
        );
        let file = String::from_utf8_lossy(&ran.files[0][0]).into_owned();
        let named: Vec<&str> = (file.lines())
            .filter(|l| {
                [
                    "--@ imports-written",
                    "--@ not-had",
                    "--@ asked",
                    "--@ reaches",
                    "--@ saw",
                    "--@ walked",
                ]
                .iter()
                .any(|key| l.starts_with(key))
            })
            .collect();
        assert!(!named.is_empty());
        assert!(
            named.iter().all(|l| l.split(' ').all(|word| word != "K")),
            "{named:?}"
        );
        assert_eq!(
            ran.over_the_cache,
            (true, true, ran.from_scratch.2.clone()),
            "the module is taken from its cached file when `K` has moved (session wanted: {session_wanted})"
        );
        let [first, taken, anew] = &ran.files[0];
        assert!(first == taken && taken == anew, "the file keeps its bytes");
    }
}

/// What reads like the opener of one of antt's comments inside a use of a plug-in's syntax hides no path below it: a raw body is its plug-in's, and
/// nobody goes through a text's characters for dotted names. The two texts guard against a
/// loader's scan that took `{-` in the body for a comment that nothing closes, or ` --` for one to the line's end, so that the module below was never fetched.
#[test]
fn what_reads_like_a_comment_in_a_bracket_hides_no_path_below_it() {
    let m = one_field();
    let more = [(
        "K",
        "from M use N, z\n\nabbrev pub foo : N\nfoo = z\n",
        "from M use N\n\nabbrev pub foo : N → N\nfoo n = n\n",
    )];
    for (tag, user) in [
        (
            "bracket-block-comment",
            "a = ⟦x == {-1}⟧\n\nabbrev pub y : N\ny = K.foo\n",
        ),
        (
            "bracket-line-comment",
            "a = ⟦x⟧\n\nabbrev second : N → N → N\nsecond v w = w\n\nabbrev pub y : N\ny = second ⟦x --⟧ K.foo\n",
        ),
    ] {
        let user =
            format!("from Ask.Syn use syntax ⟦◌⟧\nuse M\nfrom M use N\n\nabbrev pub a : N\n{user}");
        let ran = run(tag, "User", &user, (&m, &m), &more, true, &[]);
        assert!(ran.cold.0, "{tag}: {:?}", ran.cold);
        assert_eq!(ran.over_the_cache, ran.from_scratch, "{tag}");
        assert!(!ran.from_scratch.0, "{tag}: the text is held to `K`");
    }
}

/// A path that a plug-in has antt read only because its first term was refused, and that refusal was only for want of a module which had not been
/// fetched yet. Such a path is taken last: `A` is fetched first, and the next reading never comes to `Z.z`. Else `P` would for a
/// while have an edge to `Z`, over which `Z`'s own path to `P` closes a cycle that is not there: refused from nothing, and accepted over
/// the cache.
#[test]
fn a_path_read_only_after_a_refusal_for_want_of_a_module_closes_no_cycle() {
    let m = one_field();
    let p = "from Sample.Syn2 use syntax ⟦◌⟧\nfrom M use N\n\nabbrev pub p : N\np = ⟦A.a | Z.z⟧\n";
    let a = "from M use N, z\n\nabbrev pub a : N\na = z\n";
    let z = "use M\nfrom M use N\n\nabbrev pub z : N\nz = M.z\n\nabbrev pub zz : N\nzz = P.p\n";
    let user = "from P use p\nfrom Z use zz\nfrom M use N\n\nabbrev pub y : N\ny = zz\n";
    let more = [("P", p, p), ("A", a, a), ("Z", z, z)];
    // (`run` holds that the check from nothing accepts all, and that the next takes `User` from its file)
    let ran = run(
        "path-after-a-refusal",
        "User",
        user,
        (&m, &m),
        &more,
        true,
        &["P"],
    );
    // (nothing is edited, so the third check takes `User` from its file, and the fourth, over an empty cache, does not)
    assert_eq!(ran.over_the_cache, (true, true, ran.cold.2.clone()));
    assert_eq!(ran.from_scratch, ran.cold);
    let file = String::from_utf8_lossy(&ran.files[0][0]).into_owned();
    let paths: Vec<&str> = file
        .lines()
        .filter(|l| l.starts_with("--@ paths"))
        .collect();
    assert!(
        matches!(paths[..], [line] if line.contains(" A.a ") && !line.contains("Z.z")),
        "{paths:?}"
    );
}

/// A path that cannot be had, whose refusal a plug-in catches: `B` is private to `A`, so the plug-in falls back on its second term, and the text is
/// accepted. Its checked file leaves the module off the `imports-written` line, so the next check takes the file: the edge fails now as it
/// failed then. Once `mod B` is `pub` the path can be had, which no recorded read sees. The file is refused for it, and the check over the
/// cache says what a check from nothing says (`DepGraph::lost_mention`).
#[test]
fn a_path_that_a_plugin_saw_refused_refuses_the_file_once_it_can_be_had() {
    let m = one_field();
    let user =
        "from Sample.Syn2 use syntax ⟦◌⟧\nfrom M use N, z\n\nabbrev pub y : N\ny = ⟦A.B.x | z⟧\n";
    let b = "from M use N, z, s\n\nabbrev pub x : N\nx = s z\n";
    let more = [("A", "mod B\n", "pub mod B\n"), ("A.B", b, b)];
    // (`run`, beneath `held`, holds that the second check takes `User` from its file)
    held("caught-path", "User", user, (&m, &m), &more);
}

/// A plug-in asks for the table of a module that the text brings under a name ([`Scope::export`]). The text never writes that name, and the line is
/// used all the same: without it the plug-in is served nothing. The control: a second such line, for a module that nobody
/// asks about.
#[test]
fn a_line_whose_module_a_plugin_asks_about_is_not_called_unused() {
    let user =
        "from Ask.Syn use syntax ⟦◌⟧\nuse M\nuse K\nfrom M use N\n\nabbrev pub y : N\ny = ⟦foo⟧\n";
    let files = [
        ("User".to_string(), user.to_string()),
        ("M".to_string(), one_field()),
        (
            "K".to_string(),
            "abbrev pub k : Type 1\nk = Type 0\n".to_string(),
        ),
    ];
    let unused = antt_terms::with_large_stack(move |stack| {
        let plugins: Vec<Arc<dyn Plugin>> =
            vec![Arc::new(Looker), Arc::new(Asker { edited: false })];
        let plugins = Plugins::new(plugins).expect("a root each");
        let inner = Box::new(MemoryModules(Map::from_iter(files)));
        let c = check_modules(
            &["User".to_string()],
            &mut WithPlugins::new(inner, plugins).expect("each root is a library"),
            CheckOptions::on(stack),
        )
        .expect("the session opens");
        assert!(c.accepted());
        let m = c.module("User").expect("it is reported");
        (m.unused.iter().map(|at| at.text(&m.src).to_string())).collect::<Vec<_>>()
    });
    assert_eq!(unused, ["K"]);
}

const ASKS_IN_A_USE: &str =
    "from Ask.Syn use syntax ⟦◌⟧\nuse M\nfrom M use N\n\nabbrev pub y : N\ny = ⟦foo⟧\n";

/// What antt asks of a table while it reads a term for the plug-in (`Filling::term`), under lines that list what they bring, is the filled module's
/// question. In the first three cases the term is taken before the edit and after it. What moves is what `M`'s table says of a name on a line: which
/// module's item it hands on; its fixity, by which the text is read; that a second constructor shares the spelling, so that the term has other
/// candidates and means the same. Then the name goes; then it comes, and the plug-in has dropped the refusal. And what a use of syntax asks by name is a
/// question of the text that it stands in.
#[test]
fn what_is_asked_of_a_table_on_the_plugins_behalf_is_held() {
    let hands_on = |k: &str| format!("pub from D use N, z, s\npub from {k} use foo\n");
    let foo = |value: &str| format!("from D use N, z, s\n\nabbrev pub foo : N\nfoo = {value}\n");
    let (k1, k2) = (foo("z"), foo("s z"));
    let more = [("D", NAT, NAT), ("K1", &*k1, &*k1), ("K2", &*k2, &*k2)];
    let edit = (&*hands_on("K1"), &*hands_on("K2"));
    held(
        "term-handed-on",
        "Ask.Handed",
        &asking("Handed"),
        edit,
        &more,
    );
    let op =
        |fixity: &str| format!("{NAT}{fixity} 6 ◌⊕◌\nabbrev pub ◌⊕◌ : N → N → N\na ⊕ b = s a\n");
    let edit = (&*op("infixl"), &*op("infixr"));
    held("term-fixity", "Ask.Infix", &asking("Infix"), edit, &[]);
    let shared = format!("{NAT}pub data W : Type 0 where\n  z : W\n");
    let shares = asking("Shared");
    assert!(read_again(
        "term-shared",
        "Ask.Shared",
        &shares,
        (NAT, &shared),
        &[]
    ));
    let (m, foo) = (one_field(), with(&one_field(), "foo", "s z"));
    held("term-goes", "Ask.Term", &asking("Term"), (&foo, &m), &[]);
    let edit = (&*m, &*foo);
    held("term-appears", "Ask.Term", &asking("Term"), edit, &[]);
    held("build-appears", "User", ASKS_IN_A_USE, edit, &[]);
}

/// A term of a filled module's own text may use the syntax that the module exports. Such a use hands the plug-in the tables of the stated imports
/// (`Scope::exports`), so the module is held to all that they say. Where the syntax is another module's, the filled module is held to all of a table
/// that a use in its term is handed, as a text is.
#[test]
fn a_filled_module_is_held_to_the_tables_that_a_use_of_syntax_in_its_terms_is_handed() {
    let (m, foo) = (one_field(), with(&one_field(), "foo", "z"));
    held("own-syntax", "Ask.Own", &asking("Own"), (&m, &foo), &[]);
    held("lent-syntax", "Ask.Uses", &asking("Uses"), (&m, &foo), &[]);
}

/// The identity of a filled module stands for all that is generated there. What a reader read of that has hashes of its own. So when the identity
/// moves and what was read does not, a reader's file keeps its bytes: that of another filled module, and that of a text.
#[test]
fn an_identity_that_moves_alone_moves_no_file_above() {
    let m = one_field();
    let over = ("Ask.Over", "Ask.Base");
    kept("over-identity", over, &asking("Over"), (&m, &m), &[]);
    let user = "from Ask.Base use b\nfrom M use N\n\nabbrev pub y : N\ny = b\n";
    kept("text-identity", ("User", "Ask.Base"), user, (&m, &m), &[]);
}

/// The other half: the identity moves, and so does something that was read. Each reader holds a proof by `refl` that opens a body which is generated
/// anew: `c`'s, or that of the helper which `d` calls and no table shows. A check from scratch refuses the proof, and so does one over the cache: no
/// reader keeps a yes that rests on the old body.
#[test]
fn a_proof_that_opened_what_is_generated_anew_is_checked_again() {
    let m = one_field();
    let y = "abbrev pub y : N\ny = z\n";
    let text = |c: &str| {
        format!("from Ask.Base use {c}\nfrom M use N, z\n\npub p : Id N {c} z\np = refl\n\n{y}")
    };
    let filled = format!("from Ask.Proves use x\nfrom M use N, z\n\n{y}");
    for (tag, watched, user) in [
        ("text-proof", "User", text("c")),
        ("text-proof-by-a-helper", "User", text("d")),
        ("filled-proof", "Ask.Proves", filled),
    ] {
        assert!(
            !read_again(tag, watched, &user, (&m, &m), &[]),
            "PREMISE: {tag}: from scratch the proof is refused"
        );
    }
}

/// Three filled modules, one above another: `Ask.Base`, one that imports it, one that imports that. Only `Ask.Base`'s identity moves, with what is
/// generated for it. A module is held to what its check read however far down that lies, and to nothing that it did not read.
/// - `Ask.Calls` has `m = c` and never opened `c`: when `c`'s body moves, its file keeps its bytes.
/// - `Ask.Top` imports `Ask.Calls` and not `Ask.Base`. Its `refl` opens `m` and then `c`, so it has a read of `c`'s body, two imports down.
/// - `Ask.CallsE` has `m = e`, and `e`'s type moves.
/// - `Ask.ByLemma` cites `q` of `Ask.Lemma`, an abstract definition whose proof opens `c`. Nothing that `Ask.ByLemma` read moves. But
///   `Ask.Lemma` is read again and refused, so it has no file, and a file is taken only if each of its module's imports has one.
#[test]
fn a_filled_module_is_held_to_what_it_read_two_imports_down() {
    let m = one_field();
    let calls = "from Ask.Calls use m\nfrom M use N\n\nabbrev pub y : N\ny = m\n";
    let middle = ("Ask.Calls", "Ask.Base");
    kept("middle-kept", middle, calls, (&m, &m), &[]);
    for (tag, watched, x) in [
        ("body-two-down", "Ask.Top", "x"),
        ("type-one-down", "Ask.CallsE", "m"),
        ("lemma-refused-below", "Ask.ByLemma", "x"),
    ] {
        let user = format!("from {watched} use {x}\nfrom M use N, z\n\nabbrev pub y : N\ny = z\n");
        assert!(
            !read_again(tag, watched, &user, (&m, &m), &[]),
            "PREMISE: {tag}: from scratch not all is accepted"
        );
    }
}

/// A module whose items others pass on.
const K: &str = "pub data A : Type 0 where\n  a0 : A\n\npub data U : Type 0 where\n  u : U\n\nabbrev pub k : U\nk = u\n\npub record R : Type 0 where\n  pub a : U\n\nabbrev pub r : R\nr = record { a = u }\n";

/// A text whose `y` is the `x` of the filled module named `Ask.` and then `asker`. Its type is the `U` that the module `from` shows.
fn citing(asker: &str, from: &str) -> String {
    format!("from Ask.{asker} use x\nfrom {from} use U\n\nabbrev pub y : U\ny = x\n")
}

const NEEDS_K: &str = "\ndata W : Type 0 where\n  w : K.U → W\n";
const NOT_CITED: &str =
    "it cites `U`, which is declared in no module that this module's plug-in stated as an import";

/// After the edit a check from scratch refuses what the watched module cites. So does one over the cache, on both roads: the yes that was given
/// before the edit was written down.
#[track_caller]
fn no_longer_cited(tag: &str, asker: &str, m: (&str, &str), more: &[(&str, &str, &str)]) {
    for session_wanted in [true, false] {
        let (watched, user) = (format!("Ask.{asker}"), citing(asker, "K"));
        let ran = run(tag, &watched, &user, m, more, session_wanted, &[]);
        assert!(
            !ran.from_scratch.0 && ran.from_scratch.2.contains(NOT_CITED),
            "{tag}: PREMISE: after the edit the citation is refused: {:?}",
            ran.from_scratch
        );
        assert_eq!(
            ran.over_the_cache, ran.from_scratch,
            "{tag}: session wanted: {session_wanted}"
        );
    }
}

/// A filled module may cite what a stated import reaches. That yes is a look at the import: when the import reaches the cited module no more, a
/// check from scratch refuses the citation, and so does one over the cache. (A type of `M` needs `K`, so that `K` is opened with it, and `M` shows nothing of it.)
#[test]
fn a_filled_module_is_held_to_the_reach_by_which_it_cites() {
    let m = format!("use K\n\n{NAT}{NEEDS_K}");
    no_longer_cited("cites", "Cites", (&m, &m), &[("K", K, K)]);
}

/// Where a term's path has led to the cited module, the reach adds nothing: it goes, and the filled module's file keeps its bytes.
#[test]
fn a_reach_is_not_held_where_rows_that_were_asked_for_lead_there() {
    let m = format!("pub use K\n\n{NAT}");
    let (watched, user) = (("Ask.BothWays", "Ask.Mid"), citing("BothWays", "K"));
    kept("both-ways", watched, &user, (&m, &m), &[("K", K, K)]);
}

/// The file keeps its bytes also where a way that nobody asked for stands first, or comes.
#[test]
fn a_way_that_was_not_asked_for_adds_nothing_to_one_that_was() {
    let (watched, user) = (("Ask.BothWays", "Ask.Mid"), citing("BothWays", "K"));
    let d = "pub from K use A, U, k\n";
    for (tag, first, edited) in [
        ("item-first", "pub use D as K", "pub use D as K"),
        ("item-comes", "pub use K", "pub use K\npub from K use A"),
    ] {
        let m = (format!("{first}\n\n{NAT}"), format!("{edited}\n\n{NAT}"));
        kept(
            tag,
            watched,
            &user,
            (&m.0, &m.1),
            &[("D", d, d), ("K", K, K)],
        );
    }
}

/// A row that nobody asked for does not stand in for the reach: both go, and the citation is refused.
#[test]
fn a_reach_is_held_where_the_row_that_leads_there_was_not_asked_for() {
    let with = |header: &str| format!("{header}\n\n{NAT}{NEEDS_K}");
    let m = (with("pub use K"), with("use K"));
    no_longer_cited("both-go", "Cites", (&m.0, &m.1), &[("K", K, K)]);
}

/// A filled module may cite what a stated import passes on, as a text with that import may name it, though the module that declares it is two
/// `pub use` lines away and is not stated: through a library's modules, and through a plug-in's. So too a constructor and a field of a type
/// that is passed on. So too what an import brings for itself alone, where the filled module stands below that import and so sees all its rows.
/// The module's file is written, and is taken by the next check ([`run`] sees to both).
#[test]
fn a_filled_module_cites_what_a_stated_import_passes_on() {
    let m = format!("pub from D use U, k, R, r\n\n{NAT}");
    let d = "pub from K use U, k, R, r\n";
    let more = [("D", d, d), ("K", K, K)];
    for (asker, from, declares) in [
        ("Far", "M", "K"),
        ("FarOwn", "Ask.Outer", "Ask.Bottom"),
        ("Con", "M", "K"),
        ("Field", "M", "K"),
        ("Keeps.Below", "Ask.Bottom", "Ask.Bottom"),
    ] {
        let (watched, user) = (format!("Ask.{asker}"), citing(asker, from));
        for session_wanted in [true, false] {
            let tag = format!("passed-on-{asker}");
            let ran = run(&tag, &watched, &user, (&m, &m), &more, session_wanted, &[]);
            // (the constructor `u`, by its whole name: the text brings no name for it)
            let u = match session_wanted {
                true => format!("{declares}.u"),
                false => String::new(),
            };
            assert_eq!(ran.cold.2, u, "{asker}");
        }
    }
}

/// That yes is a look at the row that passes a name of the cited module on. Here the plug-in has asked no table for that row. When the row goes,
/// or comes to denote an item of another module, no stated import shows anything of the cited module, and the citation is refused.
#[test]
fn a_filled_module_is_held_to_the_row_by_which_it_cites() {
    let d = "pub from K use A\n";
    let (shown, hidden) = (
        format!("pub from D use A\n\n{NAT}"),
        format!("from D use A\n\n{NAT}"),
    );
    let more = [("D", d, d), ("K", K, K)];
    no_longer_cited("row-goes", "Unasked", (&shown, &hidden), &more);
    let other = "pub data A : Type 0 where\n  a0 : A\n";
    let (of_k, of_other) = (
        format!("pub from K use A\nuse Other\n\n{NAT}"),
        format!("pub from Other use A\nuse K\n\n{NAT}"),
    );
    let more = [("K", K, K), ("Other", other, other)];
    no_longer_cited("row-moves", "Unasked", (&of_k, &of_other), &more);
}

/// A filled module may cite an item of a MODULE that a stated import passes on, as a text with that import may write it (`M.K.U`), though
/// the module is not stated: directly; through a second module that is passed on; and where the module that is passed on shows the
/// cited module by a row of its own. Here the plug-in has asked no table for anything. Each such yes is a chain of looks, and the filled module
/// is held to every one: when a row of the chain goes, a check from scratch refuses the citation, and so does one over the cache.
/// ([`run`] sees to it that before the edit all is accepted, and that the module's file is written and taken.)
#[test]
fn a_filled_module_is_held_to_the_module_rows_by_which_it_cites() {
    let with = |header: &str| format!("{header}\n\n{NAT}");
    // `M` passes `K` on
    let m = (with("pub use K"), with("use K"));
    no_longer_cited("module-row-goes", "Unasked", (&m.0, &m.1), &[("K", K, K)]);
    // `M` passes `D` on, which passes `K` on: the first row goes, or the second
    let (m, d) = (with("pub use D"), "pub use K\n");
    let more = [("D", d, d), ("K", K, K)];
    no_longer_cited(
        "upper-module-row-goes",
        "Unasked",
        (&m, &with("use D")),
        &more,
    );
    let more = [("D", d, "use K\n"), ("K", K, K)];
    no_longer_cited("lower-module-row-goes", "Unasked", (&m, &m), &more);
    // `M` passes `D` on, which passes on one name of `K`
    let more = [("D", "pub from K use A\n", "from K use A\n"), ("K", K, K)];
    no_longer_cited("row-of-a-module-goes", "Unasked", (&m, &m), &more);
}

/// It is held to those rows and to no others: a table on the way gains a row that nobody asked for, and the filled module's file keeps its bytes.
#[test]
fn another_row_in_a_table_on_the_way_moves_no_file_above() {
    let m = format!("pub use D\n\n{NAT}");
    // (A row that shows nothing of the cited module: one that did could make another way, which a check from scratch might take. And no
    // new declaration: this plug-in finds its ids by going through all the session's globals, which is a look at each.)
    let other = "pub data A : Type 0 where\n  a0 : A\n";
    let d = (
        "pub use K\nuse Other\n",
        "pub use K\npub from Other use A\n",
    );
    let more = [("D", d.0, d.1), ("K", K, K), ("Other", other, other)];
    let watched = ("Ask.Unasked", "D");
    kept(
        "row-comes-on-the-way",
        watched,
        &citing("Unasked", "K"),
        (&m, &m),
        &more,
    );
}

/// Where the plug-in cites only what it has asked `M` for, `D` stays shut.
#[test]
fn an_import_that_is_not_asked_stays_shut() {
    let dir = std::env::temp_dir().join(format!("antt-looks-leaves-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let files = |nat: &str| {
        let m = format!("pub from K use U, k\n\n{nat}");
        let (d, user) = ("pub from K use A\n".to_string(), citing("Leaves", "K"));
        [("User", user), ("M", m), ("D", d), ("K", K.to_string())]
    };
    assert!(over(&dir, &files(NAT), "D", false, false).0);
    OPENED.take();
    assert!(over(&dir, &files(&NAT.replace('N', "Nat")), "D", false, false).0);
    assert!(!OPENED.take().contains(&"D".to_string()));
    let _ = std::fs::remove_dir_all(&dir);
}

/// A text with a child is opened with all its rows. The plug-in that asks for it gets the `pub` ones.
#[test]
fn an_import_that_is_opened_when_asked_shows_no_private_row() {
    let d = "mod C\n\nfoo : Type 1\nfoo = Type 0\n";
    let more = [("D", d, d), ("D.C", "", "")];
    let (watched, turned) = (
        "Ask.Hidden",
        "pub data N : Type 0 where\n  s : N → N\n  z : N\n\n",
    );
    let ran = run(
        "hidden",
        watched,
        &asking("Hidden"),
        (NAT, turned),
        &more,
        false,
        &[watched],
    );
    assert_eq!(ran.over_the_cache, (true, false, String::new()));
    let [_, after, anew] = &ran.files[0];
    assert!(after == anew);
}

/// An import is opened for a name in one of its named blocks too.
#[test]
fn an_import_is_opened_for_its_block() {
    let d = "pub mod B where\n  pub foo : Type 1\n  foo = Type 0\n";
    let turned = "pub data N : Type 0 where\n  s : N → N\n  z : N\n\n";
    let (watched, more) = ("Ask.Block", [("D", d, d)]);
    let texts = (NAT, turned);
    let ran = run(
        "block",
        watched,
        &asking("Block"),
        texts,
        &more,
        false,
        &[watched],
    );
    let [_, after, anew] = &ran.files[0];
    assert!(after == anew);
}

/// What the exporter of a syntax imports is opened for a use of it, though it has not moved and the text names nothing of it.
#[test]
fn what_an_exporter_of_syntax_imports_is_opened_for_a_use() {
    let user = "from Sample.Syn use syntax ⟦◌⟧\nfrom M use N\nfrom Far use f\n\nabbrev pub y : N\ny = f ⟦lib⟧\n";
    let far = |mark: &str| format!("from M use N\n\n{mark}pub f : N → N\nf n = n\n");
    let more = [
        ("Lib", E_AND_FOO, E_AND_FOO),
        ("Far", &far(""), &far("abbrev ")),
    ];
    let ran = run(
        "syntax-opens",
        "User",
        user,
        (NAT, NAT),
        &more,
        false,
        &["User"],
    );
    assert_eq!(ran.over_the_cache, (true, false, String::new()));
}

/// The plug-in never asks the table of `D`, the first of its stated imports, so a check over the cache leaves it shut. It is opened where the yes to a citation could go by it: alone, by an
/// item's row or a module's, or before a row of `M`. The file is then what a check from scratch writes.
#[test]
fn an_import_that_was_left_shut_is_opened_for_a_citation() {
    for (tag, of_d, of_m) in [
        ("shut-alone", "pub from K use A\n", "use K\n"),
        ("shut-module", "pub use K\n", "use K\n"),
        (
            "shut-first",
            "pub from K use A\n",
            "use K\npub from K use R\n",
        ),
    ] {
        let m = format!("{of_m}\n{NAT}{NEEDS_K}");
        let (edited, more) = (m.replace('N', "Nat"), [("D", of_d, of_d), ("K", K, K)]);
        let (watched, user) = ("Ask.Shut", citing("Shut", "K"));
        let ran = run(tag, watched, &user, (&m, &edited), &more, false, &[watched]);
        assert_eq!(ran.over_the_cache, (true, false, String::new()), "{tag}");
        let [_, after, anew] = &ran.files[0];
        assert!(after == anew, "{tag}");
    }
}

/// Two ways lead to the cited module, and the one that the file is held to goes. The module is filled again, and is accepted by the other.
#[test]
fn where_one_way_goes_and_another_stands_the_citation_stands() {
    let m = format!("pub use D\npub use E\n\n{NAT}");
    let passes = "pub use K\n";
    let more = [("D", passes, "use K\n"), ("E", passes, passes), ("K", K, K)];
    for session_wanted in [true, false] {
        let user = citing("Unasked", "K");
        let ran = run(
            "one-way-goes",
            "Ask.Unasked",
            &user,
            (&m, &m),
            &more,
            session_wanted,
            &[],
        );
        assert!(
            ran.from_scratch.0,
            "PREMISE: the other way stands: {:?}",
            ran.from_scratch
        );
        assert!(
            !ran.over_the_cache.1,
            "it is filled again: {:?}",
            ran.over_the_cache
        );
        let told = |seen: &Seen| (seen.0, seen.2.clone());
        assert_eq!(told(&ran.over_the_cache), told(&ran.from_scratch));
    }
}

/// A module that an import brings for itself alone is followed where the filled module stands below that import, and so sees all its rows.
#[test]
fn a_private_row_that_denotes_a_module_is_followed_from_below() {
    let (user, m) = (citing("Holds.Below", "Ask.Bottom"), NAT);
    for session_wanted in [true, false] {
        run(
            "from-below",
            "Ask.Holds.Below",
            &user,
            (m, m),
            &[],
            session_wanted,
            &[],
        );
    }
}

/// The same where antt itself reads an author's terms for the plug-in, `M.K.U` and `M.K.k`, under an import line for the stated import `M`, behind whose
/// name the path goes on through the row `K`. (The line's list could not bring the module: its names are items.) What the scope checker resolves, the check on the plug-in lets through. The scope checker's own looks hold the file: when
/// the row goes, the terms are refused, from scratch and over the cache alike.
#[test]
fn what_antt_resolves_through_a_module_that_is_passed_on_may_be_cited() {
    let (shown, hidden) = (format!("pub use K\n\n{NAT}"), format!("use K\n\n{NAT}"));
    for session_wanted in [true, false] {
        let (user, m) = (citing("ByPath", "K"), (&shown[..], &hidden[..]));
        let ran = run(
            "by-a-path",
            "Ask.ByPath",
            &user,
            m,
            &[("K", K, K)],
            session_wanted,
            &[],
        );
        assert!(
            !ran.from_scratch.0,
            "PREMISE: after the edit the terms are refused: {:?}",
            ran.from_scratch
        );
        assert_eq!(
            ran.over_the_cache, ran.from_scratch,
            "session wanted: {session_wanted}"
        );
    }
}

/// And to no row that nobody asked for, where the plug-in has its ids by asking. The import comes to pass on one more name of the cited module, one that
/// stands before the others in the table, and the filled module's file keeps its bytes: that of a module that cites what it asked for, and that of one
/// that cites a constructor, which has no row, of a type that was asked for.
#[test]
fn another_name_that_is_passed_on_moves_no_file_above() {
    let d = "pub from K use A, U, k\n";
    let (m, more_shown) = (
        format!("pub from D use U, k\n\n{NAT}"),
        format!("pub from D use A, U, k\n\n{NAT}"),
    );
    for asker in ["Far", "Con"] {
        kept(
            &format!("row-comes-{asker}"),
            (&format!("Ask.{asker}"), "M"),
            &citing(asker, "M"),
            (&m, &more_shown),
            &[("D", d, d), ("K", K, K)],
        );
    }
}

/// An import that shows nothing of a module does not open it, though its own text imports it: the citation is refused in the words that say so.
#[test]
fn what_no_stated_import_shows_anything_of_is_not_cited() {
    let dir = std::env::temp_dir().join(format!("antt-looks-unshown-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let files = [
        ("User", citing("Unasked", "K")),
        ("M", format!("use K\n\n{NAT}")),
        ("K", K.to_string()),
    ];
    let (accepted, _, said) = over(&dir, &files, "Ask.Unasked", true, false);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!accepted && said.contains(NOT_CITED), "{said}");
}

/// What the first refusal in `watched` says, in a check from scratch of these texts.
fn refused(tag: &str, watched: &str, files: &[(&str, String)]) -> String {
    let dir = std::env::temp_dir().join(format!("antt-looks-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let (accepted, _, said) = over(&dir, files, watched, true, false);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!accepted, "{tag}: it is accepted");
    said
}

/// A filled module may not cite another module's PRIVATE item, though it has the id and the item's file is a stated import's.
/// The refusal names the item, the module that cites it, and the module to which it is private. A module that stands below the item's
/// own may cite it, as a text there may name it.
#[test]
fn a_filled_module_cites_no_private_item_of_another_module() {
    let files = |asker: &str| [("User", asking(asker)), ("M", NAT.to_string())];
    let said = refused("private-beside", "Ask.Beside", &files("Beside"));
    assert!(
        said.contains("module `Ask.Beside` cites `p`, which is private to `Ask.Home` and the modules below it: to be cited from here it wants `pub` where it is declared"),
        "{said}"
    );
    for session_wanted in [true, false] {
        let user = asking("Home.Below");
        let ran = run(
            "private-below",
            "Ask.Home.Below",
            &user,
            (NAT, NAT),
            &[],
            session_wanted,
            &[],
        );
        assert_eq!(ran.cold.2, if session_wanted { "M.z" } else { "" });
    }
}

/// So too when the item BECOMES private: a check from scratch refuses the citation, and so does one over the cache, on both roads. The filled module has
/// a read of each row that it cites, and the row's hash covers the mark.
#[test]
fn a_filled_module_is_held_to_the_privacy_of_what_it_cites() {
    let m = format!("pub from K use A\n\n{NAT}");
    let private_k = K.replace("abbrev pub k : U", "abbrev k : U");
    for session_wanted in [true, false] {
        let (user, more) = (citing("Unasked", "K"), [("K", K, &private_k[..])]);
        let ran = run(
            "becomes-private",
            "Ask.Unasked",
            &user,
            (&m, &m),
            &more,
            session_wanted,
            &[],
        );
        assert!(
            !ran.from_scratch.0
                && (ran.from_scratch.2)
                    .contains("module `Ask.Unasked` cites `k`, which is private to `K`"),
            "{:?}",
            ran.from_scratch
        );
        assert_eq!(
            ran.over_the_cache, ran.from_scratch,
            "session wanted: {session_wanted}"
        );
    }
}

/// A private FIELD. `Filling::field` hands out its id, and a citation of `R.a` by id is no projection by a label, which is where the elaborator asks whether a field is
/// hidden.
#[test]
fn a_filled_module_cites_no_private_field_of_another_module() {
    let m = format!("pub from D use U, k, R, r\n\n{NAT}");
    let d = "pub from K use U, k, R, r\n";
    let hidden = K.replace("  pub a : U", "  a : U");
    for session_wanted in [true, false] {
        let (user, more) = (citing("Field", "M"), [("D", d, d), ("K", K, &hidden[..])]);
        let ran = run(
            "private-field",
            "Ask.Field",
            &user,
            (&m, &m),
            &more,
            session_wanted,
            &[],
        );
        assert!(
            !ran.from_scratch.0
                && (ran.from_scratch.2)
                    .contains("module `Ask.Field` cites `a`, which is private to `K`"),
            "{:?}",
            ran.from_scratch
        );
        assert_eq!(
            ran.over_the_cache, ran.from_scratch,
            "session wanted: {session_wanted}"
        );
    }
    // (the same as a text)
    let text = "from M use U, R, r\n\nabbrev pub y : U\ny = r.a\n".to_string();
    let files = [
        ("User", text),
        ("M", m),
        ("D", d.to_string()),
        ("K", hidden),
    ];
    let said = refused("private-field-text", "User", &files);
    assert!(said.contains("is private to the record's module"), "{said}");
}

/// What a plug-in builds for a use of its syntax IN A PERSON'S FILE is held to the same. The module
/// that exports the syntax counts as a citing module too: the plug-in is handed that module's view of what it imports.
#[test]
fn what_a_plugin_builds_in_a_file_cites_no_private_item_of_another_module() {
    let user = |syn: &str| {
        format!(
            "from Ask.{syn} use syntax ⟦◌⟧\nuse Ask.Home\nfrom M use N\n\nabbrev pub y : N\ny = ⟦cite-p⟧\n"
        )
    };
    let said = refused(
        "build-private",
        "User",
        &[("User", user("Syn")), ("M", NAT.to_string())],
    );
    assert!(
        said.contains("the plug-in that builds `⟦◌⟧` built a malformed term (module `User` cites `p`, which is private to `Ask.Home` and the modules below it"),
        "{said}"
    );
    // (so too where the text is the FILE that is checked, as by `antt check FILE`, and no module of the run's graph)
    let text = user("Syn");
    let said = antt_terms::with_large_stack(move |stack| {
        let plugins: Vec<Arc<dyn Plugin>> =
            vec![Arc::new(Looker), Arc::new(Asker { edited: false })];
        let plugins = Plugins::new(plugins).expect("a root each");
        let m = [("M".to_string(), NAT.to_string())];
        let inner = Box::new(MemoryModules(Map::from_iter(
            m.into_iter().chain(texts(false)),
        )));
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let c = crate::session::check_with(&text, "File", &mut resolve, CheckOptions::on(stack));
        let errors = c.decls.iter().flat_map(|d| &d.errors);
        (errors.map(|e| e.message.finding().to_string()).next()).expect("a refusal")
    });
    assert!(
        said.contains("module `File` cites `p`, which is private to `Ask.Home`"),
        "{said}"
    );
    // (so too in a text that is imported)
    let files = [
        ("User", "from T use y\n".to_string()),
        ("T", user("Syn")),
        ("M", NAT.to_string()),
    ];
    let said = refused("build-private-imported", "T", &files);
    assert!(
        said.contains("module `T` cites `p`, which is private to `Ask.Home`"),
        "{said}"
    );
    for session_wanted in [true, false] {
        let ran = run(
            "build-from-below",
            "User",
            &user("Home.Syn"),
            (NAT, NAT),
            &[],
            session_wanted,
            &[],
        );
        assert_eq!(ran.cold.2, if session_wanted { "M.z" } else { "" });
    }
}

/// The other way round: the item is private, and the citation is refused. Then its author marks it `pub`. A check over the same cache admits the citation: nothing is
/// kept of a group that was refused at submission, and a module with such a group has no cached file. So for a filled module, for a person's file, and for a
/// text that is imported.
#[test]
fn a_citation_that_was_refused_is_admitted_once_the_item_is_public() {
    let uses = "from Ask.Syn use syntax ⟦◌⟧\nuse Ask.Home\nfrom M use N\n\nabbrev pub y : N\ny = ⟦cite-p⟧\n";
    for (tag, watched, files) in [
        ("filled", "Ask.Beside", vec![("User", asking("Beside"))]),
        ("file", "User", vec![("User", uses.to_string())]),
        (
            "imported",
            "T",
            vec![
                (
                    "User",
                    "from T use y as t\nfrom M use N\n\nabbrev pub y : N\ny = t\n".to_string(),
                ),
                ("T", uses.to_string()),
            ],
        ),
    ] {
        let files: Vec<_> = (files.into_iter().chain([("M", NAT.to_string())])).collect();
        for session_wanted in [true, false] {
            let dir = std::env::temp_dir().join(format!(
                "antt-looks-made-public-{tag}-{session_wanted}-{}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&dir);
            let before = over(&dir, &files, watched, session_wanted, false);
            let after = over(&dir, &files, watched, session_wanted, true);
            let _ = std::fs::remove_dir_all(&dir);
            assert!(
                !before.0
                    && before
                        .2
                        .contains("cites `p`, which is private to `Ask.Home`"),
                "{tag}: {before:?}"
            );
            let value = if session_wanted { "M.z" } else { "" };
            assert_eq!(after, (true, false, value.to_string()), "{tag}");
        }
    }
}

/// The mark stands on every name that a private declaration declares: a data type, its constructor, a record, one member of a `mutual` block. Each is cited by number
/// while it is public. When it becomes private the citation is refused, over the cache as from scratch. What `K` itself declares `pub` over the item becomes private
/// with it, since a `pub` declaration may not name what is private: so the citation is all that is refused.
#[test]
fn each_kind_of_private_item_is_refused() {
    let m = format!("pub from K use A\n\n{NAT}");
    let k = format!(
        "{K}\nmutual\n  pub data P : Type 0 where\n    p0 : P\n  pub data Q : Type 0 where\n    q0 : Q\n"
    );
    let user = |asker: &str| {
        format!("from Ask.{asker} use x\nfrom M use N, z\n\nabbrev pub y : N\ny = z\n")
    };
    let over_u = ["abbrev pub k", "pub record R", "abbrev pub r"];
    for (asker, public, private, cited, over_it) in [
        ("NthU", "pub data U", "data U", "U", &over_u[..]),
        ("Nthu", "pub data U", "data U", "u", &over_u[..]),
        ("NthR", "pub record R", "record R", "R", &over_u[2..]),
        ("NthP", "  pub data P", "  data P", "P", &[][..]),
    ] {
        assert_ne!(k.replace(public, private), k);
        let edited = over_it
            .iter()
            .fold(k.replace(public, private), |text, marked| {
                assert!(text.contains(marked), "{asker}: {marked}");
                text.replace(marked, &marked.replace("pub ", ""))
            });
        refused_once_private(asker, &user(asker), &m, (&k, &edited), cited);
    }
}

/// The filled module named `Ask.` and then `asker` is accepted over the first text of `K`. The second makes `cited` private. Then a check from scratch refuses the module
/// for citing that, and so does one over the cache, on both roads.
#[track_caller]
fn refused_once_private(asker: &str, user: &str, m: &str, k: (&str, &str), cited: &str) {
    assert_ne!(k.0, k.1);
    let watched = format!("Ask.{asker}");
    for session_wanted in [true, false] {
        let (tag, more) = (format!("once-private-{asker}"), [("K", k.0, k.1)]);
        let ran = run(&tag, &watched, user, (m, m), &more, session_wanted, &[]);
        let said = format!("module `{watched}` cites `{cited}`, which is private to `K`");
        assert!(
            !ran.from_scratch.0 && ran.from_scratch.2.contains(&said),
            "{asker}: {:?}",
            ran.from_scratch
        );
        assert_eq!(
            ran.over_the_cache, ran.from_scratch,
            "{asker}: session wanted: {session_wanted}"
        );
    }
}

/// One check from scratch of `User`, a text that asks for the `x` of the filled module named `Ask.` and then `asker`, with these texts beside it: [`over`]'s answer.
fn once(asker: &str, beside: &[(&str, &str)]) -> Seen {
    let dir = std::env::temp_dir().join(format!("antt-looks-once-{asker}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let beside = beside.iter().map(|(name, text)| (*name, text.to_string()));
    let files: Vec<_> = std::iter::once(("User", asking(asker)))
        .chain(beside)
        .collect();
    let seen = over(&dir, &files, &format!("Ask.{asker}"), true, false);
    let _ = std::fs::remove_dir_all(&dir);
    seen
}

/// [`refused_once_private`] with no cache: one check from scratch over each text of `K`.
#[track_caller]
fn refused_where_private(asker: &str, m: &str, k: (&str, &str), cited: &str) {
    assert_ne!(k.0, k.1);
    let public = once(asker, &[("M", m), ("K", k.0)]);
    assert_eq!(public, (true, false, "M.z".to_string()), "{asker}");
    let (accepted, _, said) = once(asker, &[("M", m), ("K", k.1)]);
    let why = format!("module `Ask.{asker}` cites `{cited}`, which is private to `K`");
    assert!(!accepted && said.contains(&why), "{asker}: {said}");
}

/// The ids on a group's `unfolding` list ([`Group::unfold`]) are held to privacy as the ids in its terms are: a
/// text cannot name another module's private definition on its line. The elaborator asks only whether the definition is marked `unfoldable`, and lets an `abbrev`
/// stand idle on the list.
#[test]
fn a_filled_module_unfolds_no_private_definition_of_another_module() {
    let m = format!("pub from K use A\n\n{NAT}");
    let k = format!("{K}\nunfoldable pub h : U\nh = u\n");
    let private_h = k.replace("unfoldable pub h", "unfoldable h");
    refused_once_private("Unfh", &asking("Unfh"), &m, (&k, &private_h), "h");
    let private_k = k.replace("abbrev pub k", "abbrev k");
    refused_where_private("Unfk", &m, (&k, &private_k), "k");
    // (beside the definition's module; and below it, where a text may name it on its line)
    let (accepted, _, said) = once("BesideUnfolds", &[("M", NAT)]);
    let why = "module `Ask.BesideUnfolds` cites `p`, which is private to `Ask.Home`";
    assert!(!accepted && said.contains(why), "{said}");
    assert!(once("Home.Unfolds", &[("M", NAT)]).0);
    // (so too for the line of a `mutual` block)
    let (accepted, _, said) = once("BesideBlock", &[("M", NAT)]);
    let why = "module `Ask.BesideBlock` cites `p`, which is private to `Ask.Home`";
    assert!(!accepted && said.contains(why), "{said}");
    // The list is held to the rest of what an id in a term is held to: the id is a row, and its place a place of the text.
    for (asker, why) in [
        (
            "UnfPast",
            "it refers to global number 4294967295, and the session has only",
        ),
        (
            "UnfNowhere",
            "bytes 7..9 are not a piece of the source text",
        ),
    ] {
        let (accepted, _, said) = once(asker, &[("M", NAT)]);
        assert!(!accepted && said.contains(why), "{asker}: {said}");
    }
}

/// Once the plug-in says that `Ask.Kept` keeps its imports, its idle line is called unused, and what cited through the line is refused, over the cache too.
/// A path into `M` spares each leaf of `M` there.
#[test]
fn a_module_that_keeps_its_imports_is_told_of_its_unused_lines() {
    let m = format!("use K\n\n{NAT}");
    no_longer_cited("kept", "CitesKept", (&m, &m), &[("K", K, K)]);
    let by_a_path = "use M\nfrom M use N, z\nuse K\n\npub T : Type 0\nT = M.N\n";
    for (edited, text, unused) in [
        (false, None, vec![]),
        (true, None, vec!["K"]),
        (true, Some(by_a_path), vec!["K"]),
    ] {
        let kept = text.map(|text| ("Ask.Kept".to_string(), text.to_string()));
        let files = [
            ("User", "from Ask.Kept use T\n\nU : Type 0\nU = T\n"),
            ("M", &m),
            ("K", K),
        ];
        let files = files.map(|(name, text)| (name.to_string(), text.to_string()));
        let told = antt_terms::with_large_stack(move |stack| {
            let plugins: Vec<Arc<dyn Plugin>> = vec![Arc::new(Looker), Arc::new(Asker { edited })];
            let plugins = Plugins::new(plugins).expect("a root each");
            let files = files.into_iter().chain(texts(edited)).chain(kept);
            let inner = MemoryModules(Map::from_iter(files));
            let c = check_modules(
                &["User".to_string()],
                &mut WithPlugins::new(Box::new(inner), plugins).expect("each root is a library"),
                CheckOptions::on(stack),
            )
            .expect("the session opens");
            assert!(c.accepted());
            let kept = c.module("Ask.Kept").expect("it is reported");
            (kept.unused.iter())
                .map(|at| at.text(&kept.src).to_string())
                .collect::<Vec<_>>()
        });
        assert_eq!(told, unused);
    }
}

/// A line of a plain text under a plug-in's root can be needed though nothing in that text uses it. `Ask.Mid` gives no syntax and no tactic, and nothing in it uses `K`. A filled module that states
/// `Ask.Mid` may cite what `Ask.Mid`'s lines reach ([`a_filled_module_is_held_to_the_reach_by_which_it_cites`]): with the line off, `Ask.Cites` is refused. So the leaf is not to be called unused
/// (a leaf is called unused only if to take it off refuses nothing).
#[test]
fn a_line_by_which_a_filled_module_cites_is_not_called_unused() {
    let m = format!("use K\n\n{NAT}{NEEDS_K}");
    let files: Vec<(String, String)> = vec![
        ("User".to_string(), citing("Cites", "K")),
        ("M".to_string(), m.clone()),
        ("K".to_string(), K.to_string()),
    ];
    let told = antt_terms::with_large_stack(move |stack| {
        let plugins: Vec<Arc<dyn Plugin>> =
            vec![Arc::new(Looker), Arc::new(Asker { edited: false })];
        let plugins = Plugins::new(plugins).expect("a root each");
        let inner = Box::new(MemoryModules(Map::from_iter(
            files.into_iter().chain(texts(false)),
        )));
        let c = check_modules(
            &["User".to_string()],
            &mut WithPlugins::new(inner, plugins).expect("each root is a library"),
            CheckOptions::on(stack),
        )
        .expect("the session opens");
        assert!(c.accepted(), "with the line all is accepted");
        let mid = c.module("Ask.Mid").expect("it is reported");
        (mid.unused.iter())
            .map(|at| at.text(&mid.src).to_string())
            .collect::<Vec<_>>()
    });
    assert!(told.is_empty(), "`Ask.Mid` is told of {told:?}");
    // (the edited text of `Ask.Mid` is this one with the line off: [`texts`])
    no_longer_cited("line-off", "Cites", (&m, &m), &[("K", K, K)]);
}

/// A reading that is put off and taken up again counts once. `P` needs two rounds, `A` and then `Z`; side by side each round can be put off until its module is made, and five
/// readings in a row were told that they do not settle. (One order in 4,000 drew it, which goes by the number of turns.)
#[test]
fn a_reading_that_is_put_off_counts_once() {
    let small = |n: &str| format!("from M use N, z\n\nabbrev pub {n} : N\n{n} = z\n");
    let p =
        "from Sample.Syn2 use syntax ⟦◌⟧\nfrom M use N\n\nabbrev pub p : N\np = ⟦A.nope | Z.z2⟧\n";
    let files = [
        ("M", one_field()),
        ("Aa", small("aa")),
        ("A", small("a")),
        ("Z", small("z2")),
        ("P", p.to_string()),
    ]
    .map(|(name, text)| (name.to_string(), text));
    for order in 1488..1496 {
        let files = files.clone().into_iter().chain(texts(false));
        let inner = Box::new(MemoryModules(Map::from_iter(files)));
        let accepted = antt_terms::with_large_stack(move |stack| {
            let plugins: Vec<Arc<dyn Plugin>> =
                vec![Arc::new(Looker), Arc::new(Asker { edited: false })];
            let plugins = Plugins::new(plugins).expect("a root each");
            let opts = CheckOptions {
                places: Some(Arc::new(crate::session::Drawn(6, order))),
                ..CheckOptions::on(stack)
            };
            let roots = ["Aa", "P", "A", "Z"].map(String::from);
            let mut modules = WithPlugins::new(inner, plugins).expect("each root is a library");
            (check_modules(&roots, &mut modules, opts).expect("the session opens")).accepted()
        });
        assert!(accepted, "order {order}");
    }
}

/// Lends `⟦◌⟧` from `Late.Syn`, whose identity says whether a use of it can be read yet. `Late.F` has `x = ⟦s z⟧`, or `z` if that is refused.
struct Late(bool);

impl Plugin for Late {
    fn root(&self) -> &str {
        "Late"
    }
    fn describe(&self) -> String {
        "a plug-in whose syntax comes late".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(["Late.Syn", "Late.F"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        use crate::plugin::{BuiltImport, Stretch};
        let at = crate::span::Handle(0);
        let filled = BuiltModule {
            stretches: vec![Stretch::at_the_margin("x ⟦s z⟧", at)],
            imports: Vec::from(["M", "Late.Syn"].map(|it| BuiltImport::new(it, at))),
            ..BuiltModule::default()
        };
        let (lends, version) = (vec!["⟦◌⟧".into()], self.0.to_string());
        match name {
            "Late.Syn" => Ok(PluginModule::new(Some(Default::default()), lends, version)),
            "Late.F" => Ok(PluginModule::new(Some(filled), Vec::new(), "")),
            _ => Err("no such module".into()),
        }
    }
    fn extent(
        &self,
        at: &crate::plugin::Opening<'_>,
        cx: &mut crate::plugin::LexScope<'_>,
    ) -> Result<usize, Refusal> {
        match self.0 {
            true => cx.pair(),
            false => Err(Refusal::new(Span::at(at.from), "not yet")),
        }
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        cx.term(at.body)
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        if name == "Late.Syn" {
            return Ok(());
        }
        let [n, z] = ["N", "z"].map(|it| m.named("M", &nm(it))[0].global);
        let (at, mut g) = (Span::new(0, 1), m.builder().group(&[], &[]));
        let scope = GuestScope {
            uses: super::leaves(&["Late.Syn.{syntax ⟦◌⟧}", "M.{z, s}"]),
            ..Default::default()
        };
        let written = place(m.written(0), "⟦s z⟧");
        let read = m.term(&mut names, &mut g, written, &scope);
        let body = read.unwrap_or_else(|_| g.constructor_ref(vec![z], at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let (x, ty) = (names.name(&nm("x"), at)?, g.global(n, at));
        m.submit(&names, &g.function(x, ty)?);
        Ok(())
    }
}

/// Where a use of syntax ends is its plug-in's to say, under the exporter's identity. A term that is refused for that has had none of its leaves read.
#[test]
fn a_term_that_is_refused_as_it_is_lexed_is_held_to_the_syntax() {
    let room = super::axioms::Room::new("late-syntax");
    let accepted = |readable: bool| {
        let dir = room.0.clone();
        antt_terms::with_large_stack(move |stack| {
            let user = "from M use N, z\nfrom Late.F use x\n\nu : Id N x z\nu = refl\n";
            let texts = [("M", NAT), ("User", user)].map(|(n, text)| (n.into(), text.into()));
            let plugins = Plugins::new(vec![Arc::new(Late(readable))]).expect("one root");
            let inner = Box::new(MemoryModules(Map::from_iter(texts)));
            let mut modules = WithPlugins::new(inner, plugins).expect("a library");
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            let checked = check_modules(&["User".to_string()], &mut modules, opts);
            checked.expect("the session opens").accepted()
        })
    };
    assert_eq!([accepted(false), accepted(true)], [true, false]);
}

/// The advice on a missing name looks into a module that the table passes on, and a plug-in may go by it.
#[test]
fn a_plugin_is_held_to_the_advice_on_a_missing_name() {
    let m = format!("pub use K\n\n{NAT}");
    let foo = format!("{K}\nabbrev pub foo : U\nfoo = u\n");
    let more = [("K", K, &*foo)];
    held("hint", "Ask.Hint", &asking("Hint"), (&m, &m), &more);
}

/// A file's header that asks for a missing name is held to the table that it asked, and to none behind that.
#[test]
fn a_missing_name_in_a_header_holds_no_table_behind_the_one_asked() {
    let dir = std::env::temp_dir().join(format!("antt-looks-missing-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let user = "from M use N, z, nowhere\n\npub y : N\ny = z\n".to_string();
    let m = format!("pub use K\n\n{NAT}");
    let files = [("User", user), ("M", m), ("K", K.into())];
    over(&dir, &files, "User", false, false);
    let cache = Cache { dir, threads: 0 };
    let file = std::fs::read(cache.path_of("User")).expect("a file in part");
    let _ = std::fs::remove_dir_all(&cache.dir);
    let head = crate::artifact::Header::parse(&file).expect("a head");
    assert!(head.saw.is_empty(), "{:?}", head.saw);
}
