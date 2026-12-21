// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's own tactics use nothing of `antt-elab` that a plug-in's tactic could not use. This test target is a
//! crate of its own, and it compiles the very files of `src/elab/forms/`: so rustc holds that they name only public items.
//! It then runs what it compiled, handed in by a plug-in as any plug-in's tactics are. (`antt-tactics/tests/calls.rs` holds the same of their code.)

use std::sync::Arc;

use antt_elab::hash::Map;
use antt_elab::plugin::{Bracket, NamedTactic, Plugin, PluginModule, Plugins, Scope, WithPlugins};
use antt_elab::session::{CheckOptions, MemoryModules, Status, check_with};

#[path = "../src/elab/forms/mod.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "the elaborator's crate makes the findings that these files declare"
)]
mod forms;

/// Its module `Ours.Tactics` exports the tactics as this crate compiled them, some under other names than in `Prim`: nothing may go by a name.
struct Ours;

const RENAMED: [(&str, &str); 6] = [
    ("rw", "turn"),
    ("rw⁻¹", "rw"),
    ("simp", "cc"),
    ("cc", "simp"),
    ("search", "first_of"),
    ("first_of", "search"),
];

impl Plugin for Ours {
    fn root(&self) -> &str {
        "Ours"
    }
    fn describe(&self) -> String {
        "antt's own tactics, compiled outside antt-elab".into()
    }
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
        Some(antt_elab::session::Child::among(["Ours.Tactics"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Ours.Tactics" => Ok(PluginModule {
                built: None,
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("no module {name}")),
        }
    }
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
        match name {
            "Ours.Tactics" => (forms::prim().into_iter())
                .map(|(name, code)| NamedTactic {
                    name: (RENAMED.iter().find(|it| it.0 == name))
                        .map_or(name, |it| it.1)
                        .into(),
                    code,
                })
                .collect(),
            _ => Vec::new(),
        }
    }
    fn build(
        &self,
        _: &Bracket<'_>,
        _: &mut Scope<'_, '_, '_>,
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
        unreachable!("it exports no syntax")
    }
    fn format(
        &self,
        _: &Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
    ) -> Result<String, antt_elab::plugin::Refusal> {
        unreachable!("it exports no syntax")
    }
}

const PRE: &str = "\
from Ours.Tactics use turn as rw', rw as rw⁻¹', cc as simp', first_of as search', search as first_of'

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

";

/// The first error of `PRE` and `decls`; empty if all is admitted.
fn said(decls: &str) -> String {
    let entry = format!("{PRE}{decls}");
    antt_terms::with_large_stack(move |stack| {
        let plugins = Plugins::new(vec![Arc::new(Ours)]).expect("one plug-in");
        // (the plug-in's one module is an empty text, which it does not build)
        let texts = Map::from_iter([("Ours.Tactics".to_string(), String::new())]);
        let mut resolve = WithPlugins::new(Box::new(MemoryModules(texts)), plugins)
            .expect("each root is a library");
        let c = check_with(&entry, "M", &mut resolve, CheckOptions::on(stack));
        if let Some(e) = &c.stopped {
            return e.message.finding();
        }
        (c.decls.iter().filter(|d| d.status != Status::Admitted))
            .find_map(|d| d.errors.first())
            .map_or(String::new(), |e| e.message.finding())
    })
}

#[test]
fn they_are_all_here() {
    let names: Vec<&str> = forms::prim().iter().map(|(name, _)| *name).collect();
    assert_eq!(
        names,
        [
            "assumption",
            "cap",
            "cc",
            "first_of",
            "grind",
            "grind_qf",
            "grw",
            "hlevel",
            "omega",
            "reify",
            "rw",
            "rw⁻¹",
            "simp",
            "search"
        ]
    );
}

#[test]
fn they_work_as_a_plugins_tactics() {
    const GOAL: &str = "(f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k";
    for call in [
        "rw' +-zero refl",
        "rw⁻¹' (← +-zero) refl",
        "simp' +-zero refl",
    ] {
        assert_eq!(said(&format!("t : {GOAL}\nt f k = {call}\n")), "", "{call}");
    }
    assert_eq!(said("t : ℕ → ℕ\nt n = search'\n"), "");
    assert_eq!(said("t : ℕ → ℕ\nt n = first_of' (rw' zero, search')\n"), "");
    assert_eq!(
        said("t : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k\nt P k h = rw' +-zero at h\n"),
        ""
    );
    // a set is read by the plug-in's `simp`
    assert_eq!(
        said(&format!(
            "ruleset S = (+-zero)\n\nt : {GOAL}\nt f k = simp' S refl\n"
        )),
        ""
    );
    // and a refusal is worded as `Prim`'s is
    for (tactic, rest) in [
        ("rw", "zero refl"),
        ("rw⁻¹", "zero refl"),
        ("rw", "(+-zero zero) refl"),
        ("simp", "zero"),
    ] {
        let theirs = said(&format!("t : {GOAL}\nt f k = {tactic}' {rest}\n"));
        let prims = said(&format!("t : {GOAL}\nt f k = {tactic} {rest}\n"));
        assert!(!prims.is_empty());
        assert_eq!(theirs, prims);
    }
}
