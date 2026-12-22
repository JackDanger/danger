// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an editor's analysis of a text says of a name that leads into a module which a host built: the module has no text of antt's, and
//! several of its items may be declared at one place.

use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::session::{Cache, CheckOptions, MemoryModules, check_file_with, print_modules};
use crate::span::Span;
use antt_ide::{DefSite, FrontEnd};
use std::sync::Arc;

/// A plug-in with one module, `Gen.M`, whose text is empty. It declares `small : Type 1`, `small = Type 0` and `large : Type 2`,
/// `large = Type 1`, both at the one place that an empty text has. The module has a tactic too, `the`.
#[derive(Default)]
struct Gen {
    fills: crate::tests::cells::Cell<u32>,
}

/// `the e`: `e`, checked against the goal.
struct The;

impl crate::tactic::Tactic for The {
    fn runs(&self) -> Option<crate::tactic::Runs> {
        crate::tactic::Runs::asking(&[])
    }
    fn answer(
        &self,
        tc: &mut crate::tactic::on_values::Tc<'_, '_>,
        given: crate::tactic::on_values::Given,
    ) -> crate::tactic::on_values::Res<crate::tactic::on_values::Made> {
        Ok(crate::tactic::on_values::Made::of(
            tc.rest(given.rests[0], None),
        ))
    }
    fn shapes(&self) -> &'static [crate::tactic::Shape] {
        &[crate::tactic::Shape {
            places: &[crate::tactic::Place::Term],
            mode: crate::tactic::Mode::Check,
            shown: "e",
        }]
    }
    fn summary(&self) -> &'static str {
        "`e`, checked against the goal"
    }
}

impl Plugin for Gen {
    fn root(&self) -> &str {
        "Gen"
    }
    fn describe(&self) -> String {
        "a plug-in that declares two names at one place".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(["Gen.M"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Gen.M" => Ok(PluginModule {
                built: Some(BuiltModule::default()),
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("there is no module `{name}`")),
        }
    }
    fn tactics(&self, _: &str) -> Vec<NamedTactic> {
        vec![NamedTactic {
            name: "the".into(),
            code: std::sync::Arc::new(The),
        }]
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
        self.fills.set(self.fills.get() + 1);
        let at = Span::at(0);
        for (name, level) in [("small", 0), ("large", 1)] {
            let mut g = m.builder().group(&[], &[]);
            let (ty, body) = (
                g.universe(Level::num(level + 1), at),
                g.universe(Level::num(level), at),
            );
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let name = names.given(&super::nm(name), "this test", at)?;
            let out = m.submit(&names, &g.function(name, ty)?);
            assert!(out.refused.is_none(), "{:?}", out.refused);
        }
        Ok(())
    }
}

/// Each of two names that a built module declares at one place leads to its own item, by the module and the item's whole name, and
/// hovers with its own type as it was admitted. The module's name leads to the module. A tactic of the module, of which the kernel
/// holds nothing, hovers with its shapes as any tactic does. It is so whether the module was filled in the session or loaded from
/// the cache.
#[test]
fn names_that_are_declared_at_one_place_lead_each_to_its_own_item() {
    const SRC: &str = "from Gen.M use small, large, the\n\nabbrev pub a : Type 1\na = small\n\nabbrev pub b : Type 2\nb = the large\n";
    let dir = std::env::temp_dir().join(format!("antt-built-items-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for loaded in [false, true] {
        let dir = dir.clone();
        antt_terms::with_large_stack(move |stack| {
            let gen_ = Arc::new(Gen::default());
            let plugins = Plugins::new(vec![Arc::clone(&gen_) as Arc<dyn Plugin>]).expect("one");
            let surface = crate::ide::Surface::on_stack(stack)
                .with_cache(Some(Cache { dir, threads: 0 }))
                .with_resolver(Box::new(move |_, _| {
                    let none = Box::new(MemoryModules(Map::default()));
                    let resolve =
                        WithPlugins::new(none, plugins.clone()).expect("each root is a library");
                    Ok((crate::session::TEXT_MODULE.to_string(), Box::new(resolve)))
                }));
            let a = surface.analyze("made/up/T.antt", SRC);
            assert_eq!(a.diagnostics(), []);
            assert_eq!(gen_.fills.get(), u32::from(!loaded));
            let built = |name: Option<&str>| DefSite::Built {
                module: "Gen.M".to_string(),
                name: name.map(str::to_string),
            };
            for (name, whole, declared, here) in [
                ("small", "Gen.M.small", "(Gen.M) small : Type 1", "Type 1"),
                ("large", "Gen.M.large", "(Gen.M) large : Type 2", "Type 2"),
            ] {
                // (on the `use` line, and where it is used)
                for at in [SRC.find(name), SRC.rfind(name)] {
                    let at = at.expect("written") as u32;
                    assert_eq!(a.definition(at), [built(Some(whole))], "{name}");
                    assert_eq!(a.hover(at).expect("a hover").declared, declared);
                }
                let used = a.hover(SRC.rfind(name).expect("written") as u32);
                assert_eq!(used.expect("a hover").instantiated.as_deref(), Some(here));
            }
            let tactic = a.hover(SRC.rfind("the").expect("written") as u32);
            assert_eq!(
                tactic.expect("a hover").declared,
                "(Gen.M) `the e`: `e`, checked against the goal"
            );
            let module = SRC.find("Gen.M").expect("written") as u32;
            assert_eq!(a.definition(module), [built(None)]);
            assert_eq!(a.other_files(), [] as [String; 0]);
        });
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Where imports are loaded by need, a built item that only a `use` line names hovers with its type, and the text is the one in hand, not the host's.
#[test]
fn a_built_item_that_nothing_uses_hovers_with_its_type() {
    const SRC: &str = "from Gen.M use small, large\n\nabbrev pub a : Type 1\na = small\n";
    let dir = std::env::temp_dir().join(format!("antt-built-unused-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for loaded in [false, true] {
        let dir = dir.clone();
        antt_terms::with_large_stack(move |stack| {
            let gen_ = Arc::new(Gen::default());
            let plugins = Plugins::new(vec![Arc::clone(&gen_) as Arc<dyn Plugin>]).expect("one");
            let surface = crate::ide::Surface::on_stack(stack)
                .with_cache(Some(Cache { dir, threads: 0 }))
                .with_resolver(Box::new(move |_, _| {
                    let held = [("T".to_string(), "a : (".to_string())];
                    let held = Box::new(MemoryModules(held.into_iter().collect()));
                    let resolve =
                        WithPlugins::new(held, plugins.clone()).expect("each root is a library");
                    Ok(("T".to_string(), Box::new(resolve)))
                }));
            let a = surface.analyze("made/up/T.antt", SRC);
            let kinds = Vec::from_iter(a.diagnostics().into_iter().map(|d| d.kind));
            assert_eq!(kinds, ["UnusedUse"]);
            assert_eq!(gen_.fills.get(), u32::from(!loaded));
            let large = a.hover(SRC.find("large").expect("written") as u32);
            assert_eq!(large.expect("a hover").declared, "(Gen.M) large : Type 2");
        });
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// What a glob brings of a built module leads to the module's items as the names of a leaf do: each to its own item, though all are declared at one place. So does
/// what it joins. It is so whether the module was filled in the session or loaded from the cache.
#[test]
fn what_a_glob_brings_of_a_built_module_leads_each_to_its_own_item() {
    const GLOB: &str = "pub mod M\nfrom Gen.M use *\n\nabbrev pub a : Type 1\na = small\n";
    const LEAVES: &str = "pub mod M\nfrom Gen.M use large, small, the\n";
    const BOTH: &str = "pub mod M\nfrom Gen.M use large\npub from Gen.M use *\n";
    let dir = std::env::temp_dir().join(format!("antt-built-items-glob-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for loaded in [false, true] {
        let dir = dir.clone();
        antt_terms::with_large_stack(move |stack| {
            let gen_ = Arc::new(Gen::default());
            let plugins = Plugins::new(vec![Arc::clone(&gen_) as Arc<dyn Plugin>]).expect("one");
            // (the text is the plug-in's root module, below which `Gen.M` stands)
            let surface = crate::ide::Surface::on_stack(stack)
                .with_cache(Some(Cache { dir, threads: 0 }))
                .with_resolver(Box::new(move |_, _| {
                    let none = Box::new(MemoryModules(Map::default()));
                    let resolve =
                        WithPlugins::new(none, plugins.clone()).expect("each root is a library");
                    Ok(("Gen".to_string(), Box::new(resolve)))
                }));
            let a = surface.analyze("made/up/Gen.antt", GLOB);
            assert_eq!(a.diagnostics(), []);
            assert_eq!(gen_.fills.get(), u32::from(!loaded));
            let brought = a.brings(GLOB.find("Gen.M use *").expect("written") as u32);
            let brought = brought.expect("a glob");
            let names: Vec<&str> = brought.iter().map(|b| b.name.as_str()).collect();
            assert_eq!(names, ["large", "small", "the"]);
            for (b, whole) in brought.iter().zip(["Gen.M.large", "Gen.M.small"]) {
                let item = DefSite::Built {
                    module: "Gen.M".to_string(),
                    name: Some(whole.to_string()),
                };
                assert_eq!(b.sites, [item], "{}", b.name);
            }
            let leaves = surface.analyze("made/up/Gen.antt", LEAVES);
            assert_eq!(leaves.diagnostics(), []);
            for b in &brought {
                let at = LEAVES.find(&b.name).expect("written") as u32;
                let token = leaves.tokens().into_iter().find(|t| t.span.start == at);
                assert_eq!(token.map(|t| t.kind), Some(b.kind), "{}", b.name);
                assert_eq!(leaves.definition(at), b.sites, "{}", b.name);
            }
            let both = surface.analyze("made/up/Gen.antt", BOTH);
            assert_eq!(both.diagnostics(), []);
            let glob = BOTH.find("Gen.M use *").expect("written") as u32;
            assert_eq!(both.joins(glob).as_deref(), Some(&brought[..1]));
            assert_eq!(both.brings(glob).as_deref(), Some(&brought[1..]));
            assert_eq!(
                a.joins(GLOB.find("Gen.M use *").expect("written") as u32),
                Some(Vec::new())
            );
            assert_eq!(a.other_files(), [] as [String; 0]);
        });
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The print of a built module comes with its names' colors, and with their types if the caller asks that the types be recorded.
#[test]
fn a_print_comes_with_the_types_that_were_asked_for() {
    antt_terms::with_large_stack(move |stack| {
        for record_info in [false, true] {
            let plugins =
                Plugins::new(vec![Arc::new(Gen::default()) as Arc<dyn Plugin>]).expect("one");
            let none = Box::new(MemoryModules(Map::default()));
            let mut resolve = WithPlugins::new(none, plugins).expect("each root is a library");
            let opts = CheckOptions {
                record_info,
                ..CheckOptions::on(stack)
            };
            let made = print_modules(&["Gen.M".to_string()], &mut resolve, opts).expect("opens");
            let [(name, print)] = &made.prints[..] else {
                panic!("one print: {:?}", made.prints)
            };
            assert_eq!(name, "Gen.M");
            let definition = Some(antt_ide::TokenKind::Definition);
            assert!(
                print.places.iter().all(|p| p.kind == definition),
                "{print:?}"
            );
            let declared: Vec<&str> = (print.types.iter())
                .filter_map(|t| Some(print.shown[t.declared? as usize].text.as_str()))
                .collect();
            match record_info {
                false => assert_eq!((declared.len(), print.shown.len()), (0, 0)),
                // (each name stands on its signature's line and on its clause's)
                true => assert_eq!(
                    declared,
                    [
                        "(Gen.M) small : Type 1",
                        "(Gen.M) small : Type 1",
                        "(Gen.M) large : Type 2",
                        "(Gen.M) large : Type 2",
                    ]
                ),
            }
        }
    });
}

/// What is shown as declared of an item that no text declares is its name and the type that the kernel holds for it, with the braces
/// of its signature. A constructor's type begins with its data type's parameters, in braces, and its own implicit fields keep
/// theirs. What is declared under a block begins with the block's parameters. Beside each: the item's whole name.
#[test]
fn an_item_is_shown_as_it_was_admitted() {
    const SRC: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

pub data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

pub data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

pub record Box (A : Type 0) : Type 0 where
  pub held : A

abbrev pub id : {A : Type 0} → A → A
id x = x

pub sealed : Type 1
sealed = Type 0

mod _ (B : Type 0) where
  abbrev pub under : B → B
  under b = b

  pub data Maybe : Type 0 where
    none : Maybe
    some : B → Maybe
";
    antt_terms::with_large_stack(move |stack| {
        let c = check_file_with(SRC, CheckOptions::on(stack));
        assert!(c.accepted(), "{:?}", c.decls);
        #[expect(
            clippy::disallowed_methods,
            reason = "a test looks for the rows by their names"
        )]
        let shown = |name: &str| {
            let (g, _) = (c.table.rows())
                .find(|(_, row)| row.name == name)
                .unwrap_or_else(|| panic!("no row `{name}`"));
            let declared =
                crate::session::declared_as_admitted(&c.globals, &c.table, g, stack, None);
            let (declared, cut) = declared.expect("it was admitted");
            assert_eq!(cut, None, "{name}");
            let whole = crate::session::whole_name_of(&c.globals, &c.table, g);
            (whole.to_string(), declared)
        };
        // (a field's row is named behind its record)
        let names = [
            "List", "nil", "cons", "Vec", "vcons", "loop", "Box", "Box.held", "id", "sealed",
            "under", "Maybe", "some",
        ];
        let all: Vec<(String, String)> = names.iter().map(|name| shown(name)).collect();
        let all: Vec<(&str, &str)> = all.iter().map(|(w, d)| (&**w, &**d)).collect();
        assert_eq!(
            all,
            [
                ("scratch.T.List", "List : Type 0 → Type 0"),
                ("scratch.T.List.nil", "nil : {A : Type 0} → List A"),
                (
                    "scratch.T.List.cons",
                    "cons : {A : Type 0} → A → List A → List A"
                ),
                ("scratch.T.Vec", "Vec : Type 0 → ℕ → Type 0"),
                (
                    "scratch.T.Vec.vcons",
                    "vcons : {A : Type 0} → {n : ℕ} → A → Vec A n → Vec A (suc n)"
                ),
                ("scratch.T.S¹.loop", "loop : 𝕀 → S¹"),
                ("scratch.T.Box", "Box : Type 0 → Type 0"),
                ("scratch.T.Box.held", "Box.held : {A : Type 0} → Box A → A"),
                ("scratch.T.id", "id : {A : Type 0} → A → A"),
                ("scratch.T.sealed", "sealed : Type 1"),
                ("scratch.T.under", "under : (B : Type 0) → B → B"),
                ("scratch.T.Maybe", "Maybe : Type 0 → Type 0"),
                ("scratch.T.Maybe.some", "some : {B : Type 0} → B → Maybe B"),
            ]
        );
    });
}

/// A type that prints long is stopped at the bound that a hover's type has, and the answer says which bound that was.
#[test]
fn what_is_shown_as_admitted_is_bounded() {
    use crate::report::{CutBy, DATA_ROOM, PRINT_CAP, WholeTypes};
    let signature = format!("g : ({}Type 0) → Type 1", "Type 0 → ".repeat(2_000));
    let src = format!("abbrev pub {signature}\ng = λ _. Type 0\n");
    antt_terms::with_large_stack(move |stack| {
        let c = check_file_with(&src, CheckOptions::on(stack));
        assert!(c.accepted(), "{:?}", c.decls);
        #[expect(
            clippy::disallowed_methods,
            reason = "a test looks for the row by its name"
        )]
        let (g, _) = (c.table.rows())
            .find(|(_, row)| row.name == "g")
            .expect("declared");
        let shown = |limit: Option<Option<usize>>| {
            let whole = limit.map(|limit| WholeTypes {
                room: DATA_ROOM,
                limit,
            });
            crate::session::declared_as_admitted(&c.globals, &c.table, g, stack, whole)
                .expect("it was admitted")
        };
        // for a person; for a program; for a program that sets a limit of its own
        let (text, cut) = shown(None);
        let within = |text: &str, cap: usize| text.len() <= cap + "g : ".len();
        assert!(signature.starts_with(&text) && within(&text, PRINT_CAP));
        assert_eq!(cut, Some(CutBy::Display));
        assert_eq!(shown(Some(None)), (signature.clone(), None));
        let (text, cut) = shown(Some(Some(8_000)));
        assert!(signature.starts_with(&text) && within(&text, 8_000));
        assert!(text.len() > PRINT_CAP);
        assert_eq!(cut, Some(CutBy::Caller));
    });
}
