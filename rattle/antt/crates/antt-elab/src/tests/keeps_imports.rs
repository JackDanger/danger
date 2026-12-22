// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A plug-in's text that keeps its imports ([`PluginModule::keeps_its_imports`]) stands in the unfolding order as it does with its unused line off, over the cache too. Of a module that the plug-in builds the mark is ignored.

use crate::build::Node;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::session::{Cache, CheckOptions, Child, MemoryModules, Modules as _, check_modules};
use std::path::PathBuf;
use std::sync::Arc;

struct Keeps(bool);

impl Plugin for Keeps {
    fn root(&self) -> &str {
        "Kp"
    }
    fn describe(&self) -> String {
        "a plug-in with one text and one module that it builds".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among(["Kp.F", "Kp.Built"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Kp.F" | "Kp.Built" => Ok(PluginModule {
                keeps_its_imports: self.0,
                ..PluginModule::new((name != "Kp.F").then(BuiltModule::default), Vec::new(), "")
            }),
            _ => Err("no such module".into()),
        }
    }
    fn build<'t>(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, 't>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
}

const IDLE: &str = "from Mid use mid\n";

/// Which of `f` and `q` unfolds first decides how many steps it takes to solve `m`. The idle line would raise `Kp.F` over `Q`.
const TEXTS: [(&str, &str); 6] = [
    (
        "N",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
    ),
    (
        "Low",
        "from N use ℕ, zero\n\nabbrev pub low : ℕ\nlow = zero\n",
    ),
    (
        "Mid",
        "from N use ℕ\nfrom Low use low\n\nabbrev pub mid : ℕ\nmid = low\n",
    ),
    (
        "Kp.F",
        "from N use ℕ\nfrom Mid use mid\n\nabbrev pub f : ℕ → ℕ\nf n = n\n",
    ),
    (
        "Q",
        "from N use ℕ\nfrom Low use low\n\nabbrev pub q : ℕ → ℕ\nq n = n\n\nabbrev leans : ℕ\nleans = low\n",
    ),
    (
        "User",
        "from N use ℕ, zero\nfrom Kp.F use f\nfrom Q use q\n\nabbrev pick : {m : ℕ} → Id ℕ (f m) (q zero) → ℕ\npick p = zero\n\nabbrev pub uses : ℕ\nuses = pick refl\n",
    ),
];

fn resolver(keeps: bool, line: &str) -> WithPlugins<'static> {
    let texts = TEXTS.map(|(name, text)| (name.to_string(), text.replace(IDLE, line)));
    let plugins = Plugins::new(vec![Arc::new(Keeps(keeps))]).expect("one root");
    let inner = Box::new(MemoryModules(Map::from_iter(texts)));
    WithPlugins::new(inner, plugins).expect("its root is a library")
}

/// The steps of `User.uses`, if `User` is elaborated.
fn uses(keeps: bool, line: &'static str, dir: Option<PathBuf>) -> Option<(u64, u64)> {
    antt_terms::with_large_stack(move |stack| {
        let c = check_modules(
            &["User".to_string(), "Mid".to_string()],
            &mut resolver(keeps, line),
            CheckOptions {
                cache: dir.map(|dir| Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            },
        )
        .expect("the session opens");
        assert!(c.accepted());
        let user = &c.module("User").expect("reported").decls;
        let uses = user.iter().find(|d| d.name == "uses");
        uses.map(|d| (d.steps.elaboration, d.steps.kernel))
    })
}

#[test]
fn an_idle_line_of_a_text_that_keeps_its_imports_raises_nothing() {
    assert_ne!(uses(true, IDLE, None), uses(false, IDLE, None), "PREMISE");
    assert_eq!(uses(true, IDLE, None), uses(true, "", None));
    for first in [false, true] {
        let dir = std::env::temp_dir().join(format!("antt-keeps-{first}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        uses(first, IDLE, Some(dir.clone()));
        let over_the_cache = uses(!first, IDLE, Some(dir.clone()));
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(over_the_cache, uses(!first, IDLE, None));
    }
}

#[test]
fn a_module_that_the_plugin_builds_does_not_keep_its_imports() {
    let keeps = |name| {
        let text = resolver(true, IDLE).read(name).expect("it is supplied");
        text.plugin.expect("by the plug-in").keeps_its_imports
    };
    assert!(keeps("Kp.F"), "PREMISE");
    assert!(!keeps("Kp.Built"));
}
