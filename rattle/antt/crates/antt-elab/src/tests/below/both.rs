// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A built group's refusal by a tactic, recorded by a run under the flag with a hole in the session, and taken by a run without it.
use super::*;
use crate::build::{Lhs, Node};
use crate::fmt::FmtScope;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins,
    Refusal, Scope, WithPlugins,
};
use crate::session::{Child, RecordUse};
use crate::span::Span;
use std::sync::Arc;

struct Gen;

impl Plugin for Gen {
    fn root(&self) -> &str {
        "Ov"
    }
    fn describe(&self) -> String {
        "this test".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among(["Ov.T", "Ov.Gen"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = (name != "Ov.T").then(|| BuiltModule {
            stretches: vec![crate::plugin::Stretch::at_the_margin(
                "t",
                crate::span::Handle(0),
            )],
            imports: vec![BuiltImport {
                module: "Ov.T".to_string(),
                at: crate::span::Handle(0).into(),
            }],
            ..BuiltModule::default()
        });
        Ok(PluginModule {
            built,
            syntax: Vec::new(),
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn tactics(&self, _: &str) -> Vec<NamedTactic> {
        Vec::new()
    }
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let t = std::sync::Arc::clone(m.import("Ov.T").expect("stated").as_ref().expect("loaded"));
        let id = |name: &str| t.named(name)[0].global;
        let search = m.prelude().named("search")[0].global;
        let at = Span::new(0, 1);
        let mut g = m.builder().group(&[], &[]);
        g.no_unfolding_help();
        let ty = g.global(id("G"), at);
        let no = g.global(id("no"), at);
        let call = g.tactic(search, 0, at, vec![no], at);
        g.clause(Lhs::Alias, call, Vec::new(), at);
        let name = names.given(&crate::tests::nm("t"), "this test", at)?;
        m.submit(&names, &g.function(name, ty)?);
        Ok(())
    }
}

fn text(h: &str) -> String {
    format!(
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub Path : N → N → Type 0\nPath a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\npub no : Path z z\nno i = z\n\nabbrev pub G : Type 0\nG = Path z (s z)\n\npub h : N\nh = {h}\n"
    )
}

fn run(own: Option<PathBuf>, h: &str, flag: bool) -> LibraryChecked {
    let t = text(h);
    antt_terms::with_large_stack(move |stack| {
        let inner = Box::new(MemoryModules(
            [("Ov.T".to_string(), t)].into_iter().collect(),
        ));
        let plugins = Plugins::new(vec![Arc::new(Gen) as Arc<dyn Plugin>]).expect("one");
        let mut resolve = WithPlugins::new(inner, plugins).expect("the root is a library");
        let opts = CheckOptions {
            allow_holes: flag,
            cache: own.map(|dir| Cache { dir, threads: 0 }),
            session_wanted: true,
            ..CheckOptions::on(stack)
        };
        check_modules(&["Ov.Gen".to_string()], &mut resolve, opts).expect("the session opens")
    })
}

fn said(c: &LibraryChecked) -> String {
    let d = of(c, "Ov.Gen")
        .decls
        .iter()
        .find(|d| d.name == "t")
        .expect("a row");
    format!(
        "{:?} assumed {} steps {:?} errors {:?} holes {:?} notes {:?}",
        d.status, d.assumed, d.steps, d.errors, d.depends_on_holes, d.notes
    )
}

fn record(c: &LibraryChecked) -> RecordUse {
    let d = of(c, "Ov.Gen")
        .decls
        .iter()
        .find(|d| d.name == "t")
        .expect("a row");
    d.record.clone()
}

#[test]
fn a_refusal_of_a_built_group_under_the_flag_serves_a_run_without_it() {
    let room = Room::new("both-built");
    let dir = room.dir("c");
    std::fs::create_dir_all(&dir).expect("made");
    let holed = "?";
    let first = run(Some(dir.clone()), holed, true);
    let plain = run(Some(dir.clone()), holed, false);
    let fresh = run(None, holed, false);
    assert!(
        matches!(record(&plain), RecordUse::Installed { .. }),
        "{:?}",
        record(&plain)
    );
    assert_eq!(said(&plain), said(&fresh));
    let fresh_flag = run(None, holed, true);
    assert_eq!(said(&first), said(&fresh_flag));
}
