// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Levels that a host passes over a `mod … where` line, and levels that a `use` line gives to a module's syntax.

use super::nm;
use crate::ast::Passes;
use crate::build::{Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, Stretch,
    WithPlugins,
};
use crate::report::library_kernel_views;
use crate::session::entry::{GuestScope, UseLine};
use crate::session::{
    BuiltAsTexts, Cache, CheckOptions, Child, MemoryModules, check_modules, print_modules,
};
use crate::span::Handle;
use antt_terms::level::{Level, LevelParam};
use std::sync::Arc;

const LIBRARY: [(&str, &str); 4] = [
    ("L", "pub mod Own\npub mod Face\npub mod Far\n"),
    (
        "L.Own",
        "mod Own {l} where\n\npub Holds : Type 0\nHolds = Unit {0}\n",
    ),
    (
        "L.Face",
        "mod Face {l} where\npub from L.Own {l + 1} use Holds as Up\npub from L.Far {l} use Far\n",
    ),
    (
        "L.Far",
        "mod Far {l} where\n\npub Far : Type 0\nFar = Unit {0}\n",
    ),
];

/// Whether the line of `H.Goal` has a bound, and how far above its level it passes `Holds` on.
struct Host(bool, u32);

fn above_the_first(by: u32) -> Passes {
    Passes::new(vec![Some(Level::param(LevelParam(0), by))])
}

impl Plugin for Host {
    fn root(&self) -> &str {
        "H"
    }
    fn describe(&self) -> String {
        "a host that passes levels".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among(["H.Goal"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let line = UseLine {
            applied: Some((2, above_the_first(self.1))),
            ..UseLine::new("L.Own.Holds", None, true, false, Default::default())
        };
        let built = BuiltModule {
            stretches: vec![Stretch::at_the_margin("Holds → Holds", Handle(0))],
            uses: vec![super::stated_use(line)],
            reads: super::leaves(&["L.Own.{Holds}", "L.Face.{Far}"]),
            ..BuiltModule::default()
        };
        match name {
            "H.Goal" => Ok(PluginModule::new(Some(built), vec!["⟦◌⟧".into()], "")),
            _ => Err("a node".into()),
        }
    }
    /// `H.Goal` names `Holds` by a leaf, by its id and at another level, and `Far`, which it has through another module.
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let (at, mut builder) = (m.stretch(0), m.builder());
        let level = names.given(&nm("w"), "the host", at)?;
        let mut line = builder.module_line(&[level]);
        if self.0 {
            line.level_at_least(0, crate::build::Level::num(2), at);
        }
        let line = line.module_header(Vec::new(), at).expect("closes");
        let holds = m.named("L.Own", &nm("Holds"))[0].global;
        let far = m.named("L.Face", &nm("Far"))[0].global;
        let mut uses = super::leaves(&["L.Own.{Holds}"]);
        uses[0].applied = Some((2, above_the_first(1)));
        let scope = GuestScope {
            uses,
            ..GuestScope::default()
        };
        let seven = Passes::new(vec![Some(Level::constant(7))]);
        for goal in ["read", "cited", "other", "far"] {
            let mut g = builder.group(&[level], &[&line]);
            let body = match goal {
                "read" => m.term(&mut names, &mut g, at, &scope)?,
                "cited" => g.global_at(holds, above_the_first(1), at),
                "other" => g.global_at(holds, seven.clone(), at),
                _ => g.global_at(far, seven.clone(), at),
            };
            let ty = g.universe(crate::build::Level::num(0), at);
            let f = names.given(&nm(goal), "the host", at)?;
            g.clause(Lhs::Alias, body, Vec::new(), at);
            m.submit(&names, &g.function(f, ty).expect("closes"));
        }
        Ok(())
    }
    /// A use stands for `cited`, at the levels that the line which brings the syntax gives.
    fn build<'t>(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, 't>) -> Result<Node, Refusal> {
        let passes = cx.exports(at.module).expect("its own").taken_at.clone();
        let cited = cx.export(at.module, &nm("cited"))[0];
        Ok(cx.group().global_at(cited, passes, at.whole))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
}

fn resolver(host: Host, user: &str) -> WithPlugins<'static> {
    let texts = LIBRARY.into_iter().chain([("User", user)]);
    let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
    let plugins = Plugins::new(vec![Arc::new(host)]).expect("one root");
    WithPlugins::new(Box::new(MemoryModules(Map::from_iter(texts))), plugins).expect("a library")
}

#[test]
fn the_print_of_a_built_module_writes_the_levels() {
    for (bound, level) in [(false, "w + 1"), (true, "3 ⊔ w + 1")] {
        antt_terms::with_large_stack(move |stack| {
            let (roots, opts) = (["H.Goal".to_string()], || CheckOptions::on(stack));
            let c =
                print_modules(&roots, &mut resolver(Host(bound, 1), ""), opts()).expect("opens");
            let prints = Vec::from_iter(c.prints.into_iter().map(|it| (it.0, it.1.text)));
            let all = String::from_iter(prints.iter().map(|it| &*it.1));
            for part in [
                &format!("pub from L.Own {{{level}}} use Holds\n"),
                "read = Holds → Holds\n",
                "cited = Holds\n",
            ] {
                assert!(all.contains(part), "{part}: {all}");
            }
            assert!(!all.contains("does not read back"), "{all}");
            let mut texts = BuiltAsTexts::new(Box::new(resolver(Host(bound, 1), "")), prints);
            let again = check_modules(&roots, &mut texts, opts()).expect("opens");
            assert!(again.accepted(), "{all}");
            let views = |it| format!("{:?}", library_kernel_views(it));
            assert_eq!(views(&again), views(&c.checked));
        });
    }
}

#[test]
fn a_plugin_learns_the_levels_at_which_its_syntax_was_brought() {
    let room = super::axioms::Room::new("syntax-levels");
    for (given, meant) in [("v + 2", "v + 2"), ("7", "v + 2"), ("7", "7"), ("v", "a")] {
        let user = format!(
            "mod User {{v}} where\nfrom H.Goal {{{given}}} use syntax ⟦◌⟧\n\nt {{a}} : ⟦x⟧ → H.Goal.cited {{{meant}}}\nt x = x\n"
        );
        let accepted = accepted_over(&room, Host(false, 1), user);
        assert_eq!(accepted, given == meant, "{given}, {meant}");
    }
}

#[test]
fn the_cache_follows_the_levels_of_a_stated_line() {
    let room = super::axioms::Room::new("stated-levels");
    let user = "from H.Goal {0} use Holds\n\nu : Holds → L.Own.Holds {1}\nu x = x\n";
    for up in [1, 2, 1] {
        assert_eq!(accepted_over(&room, Host(false, up), user.into()), up == 1);
    }
}

fn accepted_over(cache: &super::axioms::Room, host: Host, user: String) -> bool {
    let dir = cache.0.clone();
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            cache: Some(Cache { dir, threads: 0 }),
            ..CheckOptions::on(stack)
        };
        let c = check_modules(&["User".to_string()], &mut resolver(host, &user), opts);
        c.expect("opens").accepted()
    })
}

#[test]
fn a_level_that_is_too_large_is_refused_beside_a_bound() {
    let user = "from L.Face {16777216} use Up\n\nt {h ≥ 1} : Up → L.Own.Holds {3}\nt x = x\n";
    antt_terms::with_large_stack(move |stack| {
        let (roots, opts) = (["User".to_string()], CheckOptions::on(stack));
        let c = check_modules(&roots, &mut resolver(Host(false, 1), user), opts).expect("opens");
        assert!(c.module("User").expect("reported").stopped.is_none() && !c.accepted());
    });
}
