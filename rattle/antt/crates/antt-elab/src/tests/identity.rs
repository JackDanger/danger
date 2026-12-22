// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a plug-in's code does stands in no text. For a module that antt takes from the cache it does not run the code that made the module, so
//! it cannot see that the code has changed: the plug-in says so, by [`PluginModule::identity`]. By that field's doc the identity vouches for
//! what [`Plugin::build`] makes of a use of the module's syntax, where [`Plugin::extent`] says that such a use ends, the groups that
//! [`Plugin::fill`] submits, and what a tactic of the module gives for a call ([`Plugin::tactics`]). A program that is linked anew has another
//! build id and finds the cache cold. In one that has fixed its own build id, nothing but the identity vouches for the four
//! (docs/packaging.md §4.3a).
//!
//! Here the modules of one tree rest on the four ([`WAYS`]). The syntax and the tactic are reached by a `use` line, under another name, by a
//! path, through a module that hands the name on, in a `where`, in a signature, from inside a use of syntax, from a text that another
//! module's filling has antt read, and from a module above that only opens what was made. Each of the four is changed by itself, and no
//! text with it ([`PARTS`]). Then the tree is checked COLD, over an empty cache folder, and WARM, over a copy of the folder from before the
//! change. The two must agree as in `tests/filled.rs`: in what is said of each module, in the kernel's items, and in the checked files that
//! they leave. Four more runs are held to the cold one:
//! - one that leaves unopened what it can: in what it says, and in the files that it leaves;
//! - one over what the warm run left: in what it says, and in which files it takes;
//! - one that finds the record packs from before the change and no checked file: as the warm one;
//! - one over what the warm run left with the change undone, which is held to the run from before the change.
//!
//! **That each module would show a stale file** is seen twice for each change. What a cold run says or holds of a module moves at
//! exactly the changes that the module is listed with. And a plug-in that changes what it does and keeps its identities is served what it made
//! before, in every module: so the identity is what holds each of them. (From the packs alone that is so only of the tactic: the
//! plug-in is asked again for all that it builds, and a record's key is of what was built.)
//!
//! # What it does not hold
//! - The handles under which a filling asks for its places, which the identity vouches for too: this plug-in asks for none, and states each line at one and the same.
//!   (`tests/filled.rs` plants other handles under an identity that does not say so, and sees them.)
//! - A change of the identity together with an edit; a check that holds a part ([`crate::carried`]); two plug-ins; more threads than one.
//! - [`Plugin::format`], on which no cached file rests.

use super::filled::{files, installed, kernel_items, said, taken};
use super::plugin::count;
use crate::build::Node;
use crate::fmt::FmtScope;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, LexScope, NamedTactic, Opening, Plugin, PluginModule, Plugins,
    Refusal, Scope, WithPlugins,
};
use crate::session::entry::GuestScope;
use crate::session::{
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, ModuleOrigin, check_modules,
};
use crate::span::Span;
use crate::tactic::{Mode, Place, Shape, Tactic};
use std::path::Path;
use std::sync::Arc;

/// What the plug-in's code does that no text says.
#[derive(Clone, Copy, PartialEq, Debug)]
struct Does {
    /// [`Plugin::build`]: `⟦…⟧` is the sum of the digits in its body, times this (a body is read no further)
    scale: u32,
    /// [`Plugin::extent`]: a use ends at the first closer, and not at the one that pairs with its opener
    first_closer: bool,
    /// [`Plugin::fill`]: `Mv.Gen.made` is this number
    made: u32,
    /// the tactic: `either a b` gives `b`, and not `a`
    second: bool,
}

const AT_FIRST: Does = Does {
    scale: 1,
    first_closer: false,
    made: 1,
    second: false,
};

/// One of the four things that an identity vouches for.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Part {
    Build,
    Extent,
    Fill,
    Tactic,
}
use Part::{Build, Extent, Fill, Tactic as OfATactic};

/// Each of the four, with what the plug-in does once that one alone has changed.
const PARTS: [(Part, Does); 4] = [
    (
        Build,
        Does {
            scale: 2,
            ..AT_FIRST
        },
    ),
    (
        Extent,
        Does {
            first_closer: true,
            ..AT_FIRST
        },
    ),
    (
        Fill,
        Does {
            made: 2,
            ..AT_FIRST
        },
    ),
    (
        OfATactic,
        Does {
            second: true,
            ..AT_FIRST
        },
    ),
];

/// The plug-in. `says` is what its modules' identities state of what it does: the same, but in a control.
struct Moves {
    does: Does,
    says: Does,
}

/// `either a b`: one of the two, checked against the goal. The other it leaves.
struct Either {
    second: bool,
}

impl Tactic for Either {
    fn runs(&self) -> Option<crate::tactic::Runs> {
        crate::tactic::Runs::asking(&[])
    }
    fn answer(
        &self,
        tc: &mut crate::tactic::on_values::Tc<'_, '_>,
        given: crate::tactic::on_values::Given,
    ) -> crate::tactic::on_values::Res<crate::tactic::on_values::Made> {
        Ok(crate::tactic::on_values::Made::of(
            tc.rest(given.rests[self.second as usize], None),
        ))
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::Term, Place::Term],
            mode: Mode::Check,
            shown: "a b",
        }]
    }
    fn summary(&self) -> &'static str {
        "`a`, or `b`"
    }
}

/// The text of `Mv.Gen`, for places alone.
const GEN: &str = "made";

/// The text of `Mv.Own`: the name of what it declares, and a term of antt's, which uses `Mv.Syn`'s syntax.
const OWN: &str = "own = { ⟦2⟧ }";

/// The text of `Mv.OwnCall`: the same, with a term that calls `Mv.Tac`'s tactic.
const OWN_CALL: &str = "own = { either zero (suc zero) }";

fn place(src: &str, what: &str) -> Span {
    let at = src.find(what).expect("in the text");
    Span::new(at, at + what.len())
}

impl Plugin for Moves {
    fn root(&self) -> &str {
        "Mv"
    }
    fn describe(&self) -> String {
        "this test".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let all = [
            "Mv.Nat",
            "Mv.Syn",
            "Mv.Tac",
            "Mv.Gen",
            "Mv.Own",
            "Mv.OwnCall",
        ];
        Some(Child::among(all, name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = |text: &str, imports: &[&str]| {
            Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    text,
                    crate::span::Handle(0),
                )],
                imports: (imports.iter())
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.to_string(),
                        at: crate::span::Handle(0).into(),
                    })
                    .collect(),
                uses: Vec::new(),
                ..BuiltModule::default()
            })
        };
        let Does {
            scale,
            first_closer,
            made,
            second,
        } = self.says;
        let none: &[&str] = &[];
        let (built, syntax, identity) = match name {
            "Mv.Nat" => (None, none, String::new()),
            "Mv.Syn" => (
                None,
                &["⟦◌⟧", "⌜◌⌝"][..],
                format!("scale {scale}, first closer {first_closer}"),
            ),
            "Mv.Tac" => (None, none, format!("second {second}")),
            "Mv.Gen" => (built(GEN, &["Mv.Nat"]), none, format!("made {made}")),
            // (what these two submit rests on the code of another module, and on none of their own that changes)
            "Mv.Own" => (built(OWN, &["Mv.Nat", "Mv.Syn"]), none, String::new()),
            "Mv.OwnCall" => (built(OWN_CALL, &["Mv.Nat", "Mv.Tac"]), none, String::new()),
            _ => return Err(format!("no module {name}")),
        };
        Ok(PluginModule {
            built,
            syntax: syntax.iter().map(|s| s.to_string()).collect(),
            identity,
            keeps_its_imports: false,
        })
    }
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
        let either = || NamedTactic {
            name: "either".into(),
            code: std::sync::Arc::new(Either {
                second: self.does.second,
            }),
        };
        (name == "Mv.Tac").then(either).into_iter().collect()
    }
    fn extent(&self, at: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusal> {
        match self.does.first_closer {
            false => cx.pair(),
            true => (cx.text()[at.from..].find(at.close))
                .map(|n| at.from + n)
                .ok_or_else(|| Refusal::new(Span::new(at.from, at.from), "it is not closed")),
        }
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        // (`⌜…⌝` is the term of antt's in its body. `⟦made⟧` is `Mv.Gen.made`, which `Mv.Syn`'s text imports and the text in hand need not.)
        if at.export == "⌜◌⌝" {
            return cx.term(at.body);
        }
        if at.text() == "made" {
            let made = cx.export("Mv.Gen", &super::nm("made"))[0];
            return Ok(cx.group().global(made, at.whole));
        }
        let [zero, suc] = ["zero", "suc"].map(|name| cx.export("Mv.Nat", &super::nm(name))[0]);
        let digits: u32 = at.text().chars().filter_map(|c| c.to_digit(10)).sum();
        let n = digits * self.does.scale;
        Ok(count(cx.group(), (zero, suc), n, at.whole))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "nothing is formatted here"))
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let nat = m.import("Mv.Nat").expect("stated").as_ref();
        let nat = std::sync::Arc::clone(nat.expect("loaded"));
        let id = |name: &str| nat.named(name)[0].global;
        let mut g = m.builder().group(&[], &[]);
        let (declares, body) = match name {
            "Mv.Gen" => {
                let at = place(GEN, "made");
                let made = count(&mut g, (id("zero"), id("suc")), self.does.made, at);
                (at, made)
            }
            _ => {
                let scope = GuestScope {
                    uses: super::leaves(match name {
                        "Mv.Own" => &["Mv.Syn.{syntax ⟦◌⟧}"],
                        _ => &["Mv.Nat.{zero, suc}", "Mv.Tac.{either}"],
                    }),
                    ..Default::default()
                };
                let text = m.written(0);
                let (from, to) = (place(text, "{ ").end, place(text, " }").start);
                let term = Span::new(from as usize, to as usize);
                let read = m.term(&mut names, &mut g, term, &scope)?;
                (place(text, "own"), read)
            }
        };
        let ty = g.global(id("ℕ"), declares);
        g.clause(crate::build::Lhs::Alias, body, Vec::new(), declares);
        let name = names.name(&super::nm(declares.text(m.written(0))), declares)?;
        let out = m.submit(&names, &g.function(name, ty)?);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        Ok(())
    }
}

/// The texts of the plug-in's modules that it does not build.
const ITS_TEXTS: [(&str, &str); 3] = [
    (
        "Mv.Nat",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : ℕ → ℕ → Type 0\n◌≡◌ a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub refl : (a : ℕ) → a ≡ a\nrefl a = λ _. a\n",
    ),
    ("Mv.Syn", "use Mv.Nat\nuse Mv.Gen\n"),
    ("Mv.Tac", ""),
];

/// A module of the tree, its text (none, if the plug-in builds it), and the changes at which what a check from nothing says or holds of
/// it moves.
const WAYS: [(&str, &str, &[Part]); 24] = [
    // the syntax (which no module hands on: a `pub use` of it is refused)
    (
        "Direct",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = ⟦2⟧\n",
        &[Build],
    ),
    (
        "Renamed",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧ as ⟪◌⟫\n\nabbrev pub a : ℕ\na = ⟪2⟫\n",
        &[Build],
    ),
    (
        "InAWhere",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = go\n  where\n    go : ℕ\n    go = ⟦2⟧\n",
        &[Build],
    ),
    (
        "InASignature",
        "from Mv.Nat use ◌≡◌, refl\nfrom Mv.Syn use syntax ⟦◌⟧\n\npub p : ⟦2⟧ ≡ ⟦2⟧\np = refl ⟦2⟧\n",
        &[Build],
    ),
    // (it uses no syntax: it opens what was made of one)
    (
        "Above",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Direct use a\n\np : a ≡ suc (suc zero)\np = refl a\n",
        &[Build],
    ),
    // (a closer inside a body: once a use ends at the first closer, a closer is left over)
    (
        "Nested",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧\n\nabbrev pub n : ℕ\nn = ⟦1 ⟦2⟧⟧\n",
        &[Build, Extent],
    ),
    // (above a module that a change breaks)
    (
        "AboveNested",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Nested use n\n\np : n ≡ suc (suc (suc zero))\np = refl n\n",
        &[Build, Extent],
    ),
    // (a use inside a use, which antt reads for the plug-in)
    (
        "InABody",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧, syntax ⌜◌⌝\n\nabbrev pub a : ℕ\na = ⌜ ⟦2⟧ ⌝\n",
        &[Build],
    ),
    ("Mv.Own", "", &[Build]),
    (
        "AboveOwn",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Mv.Own use own\n\np : own ≡ suc (suc zero)\np = refl own\n",
        &[Build],
    ),
    // the tactic
    (
        "Calls",
        "from Mv.Nat use ℕ, zero, suc\nfrom Mv.Tac use either\n\nabbrev pub c : ℕ\nc = either zero (suc zero)\n",
        &[OfATactic],
    ),
    (
        "CallsRenamed",
        "from Mv.Nat use ℕ, zero, suc\nfrom Mv.Tac use either as one-of\n\nabbrev pub c : ℕ\nc = one-of zero (suc zero)\n",
        &[OfATactic],
    ),
    ("HandsOn", "pub from Mv.Tac use either\n", &[]),
    (
        "CallsThrough",
        "from Mv.Nat use ℕ, zero, suc\nfrom HandsOn use either\n\nabbrev pub c : ℕ\nc = either zero (suc zero)\n",
        &[OfATactic],
    ),
    (
        "CallsByAPath",
        "from Mv.Nat use ℕ, zero, suc\nuse Mv.Tac\n\nabbrev pub c : ℕ\nc = Tac.either zero (suc zero)\n",
        &[OfATactic],
    ),
    (
        "CallsInAWhere",
        "from Mv.Nat use ℕ, zero, suc\nfrom Mv.Tac use either\n\nabbrev pub c : ℕ\nc = go\n  where\n    go : ℕ\n    go = either zero (suc zero)\n",
        &[OfATactic],
    ),
    (
        "AboveACall",
        "from Mv.Nat use ◌≡◌, refl, zero\nfrom Calls use c\n\np : c ≡ zero\np = refl c\n",
        &[OfATactic],
    ),
    (
        "CallsInASignature",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Mv.Tac use either\n\npub p : either zero (suc zero) ≡ zero\np = refl zero\n",
        &[OfATactic],
    ),
    (
        "CallsInABody",
        "from Mv.Nat use ℕ, zero, suc\nfrom Mv.Syn use syntax ⌜◌⌝\nfrom Mv.Tac use either\n\nabbrev pub c : ℕ\nc = ⌜ either zero (suc zero) ⌝\n",
        &[OfATactic],
    ),
    ("Mv.OwnCall", "", &[OfATactic]),
    // both in one declaration
    (
        "Both",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧\nfrom Mv.Tac use either\n\nabbrev pub c : ℕ\nc = either ⟦1⟧ ⟦2⟧\n",
        &[Build, OfATactic],
    ),
    // the filling
    ("Mv.Gen", "", &[Fill]),
    (
        "AboveGen",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Mv.Gen use made\n\np : made ≡ suc zero\np = refl made\n",
        &[Fill],
    ),
    // (what the syntax makes cites the filled module, which the text in hand does not import)
    (
        "ThroughTheSyntax",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Mv.Syn use syntax ⟦◌⟧\n\np : ⟦made⟧ ≡ suc zero\np = refl ⟦made⟧\n",
        &[Fill],
    ),
];

/// The tree, checked under a plug-in that does `does` and whose identities say `says`.
fn check(
    (does, says): (Does, Does),
    cache: &Path,
    session_wanted: bool,
    stack: antt_terms::StackBudget,
) -> LibraryChecked {
    let written =
        (WAYS.iter().map(|(name, text, _)| (*name, *text))).filter(|(_, text)| !text.is_empty());
    let texts = (ITS_TEXTS.into_iter().chain(written))
        .map(|(name, text)| (name.to_string(), text.to_string()));
    let inner = Box::new(MemoryModules(texts.collect()));
    let plugins =
        Plugins::new(vec![Arc::new(Moves { does, says }) as Arc<dyn Plugin>]).expect("one");
    let mut resolve = WithPlugins::new(inner, plugins).expect("the root is a library");
    let roots: Vec<String> = WAYS.iter().map(|(name, ..)| name.to_string()).collect();
    let opts = CheckOptions {
        cache: Some(Cache {
            dir: cache.to_path_buf(),
            threads: 0,
        }),
        session_wanted,
        ..CheckOptions::on(stack)
    };
    let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
    super::internal::none(super::internal::in_library(&c));
    c
}

/// What a run says of the module `name`, and the kernel's items of it.
fn of(c: &LibraryChecked, name: &str) -> (Option<String>, Vec<(String, String, String)>) {
    let (line, item) = (format!("{name} "), format!("{name}."));
    let mut items = kernel_items(c);
    items.retain(|(held, ..)| held.starts_with(&item));
    (said(c).into_iter().find(|l| l.starts_with(&line)), items)
}

fn from_files(c: &LibraryChecked) -> Vec<&str> {
    (c.modules.iter())
        .filter(|m| matches!(m.origin, ModuleOrigin::Artifact { .. }))
        .map(|m| &*m.name)
        .collect()
}

#[test]
fn no_cached_verdict_outlives_the_identity_that_it_rests_on() {
    super::with_large_stack(move |stack| {
        let scratch = std::env::temp_dir().join(format!("antt-identity-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&scratch);
        let copy_of = |from: &Path, name: &str| {
            let to = scratch.join(name);
            let _ = std::fs::remove_dir_all(&to);
            super::edits::copy_dir(from, &to);
            to
        };
        let honest = |does: Does| (does, does);
        // at first all is accepted, and a second run takes every file
        let kept = scratch.join("before");
        let base = check(honest(AT_FIRST), &kept, true, stack);
        assert!(base.accepted(), "{:#?}", said(&base));
        let again = check(honest(AT_FIRST), &kept, true, stack);
        assert_eq!(taken(&again), again.modules.len(), "with no change");
        let as_before = files(&kept);
        for (part, does) in PARTS {
            let cold_in = scratch.join("cold");
            let _ = std::fs::remove_dir_all(&cold_in);
            let cold = check(honest(does), &cold_in, true, stack);
            assert_eq!(taken(&cold), 0, "a cold run takes no file");
            // what is said or held of a way's module moves at the changes that it is listed with, and at no other
            for (way, _, rests_on) in WAYS {
                let moves = of(&cold, way) != of(&base, way);
                assert_eq!(moves, rests_on.contains(&part), "{part:?}: {way}");
            }
            // THE CONTROL: a plug-in that keeps its identities is served what it made before, at each of those ways
            let silent = check((does, AT_FIRST), &copy_of(&kept, "silent"), true, stack);
            assert_eq!(taken(&silent), silent.modules.len(), "{part:?}");
            for (way, ..) in WAYS {
                assert_eq!(of(&silent, way), of(&base, way), "{part:?}: {way}");
            }
            // under identities that say so, a check over the old folder is as good as one from nothing
            let warm_in = copy_of(&kept, "warm");
            let warm = check(honest(does), &warm_in, true, stack);
            assert_eq!(said(&warm), said(&cold), "{part:?}");
            assert_eq!(kernel_items(&warm), kernel_items(&cold), "{part:?}");
            // (of a module that the change broke, the warm folder may keep the old file, as in `tests/filled.rs`)
            let (left_warm, left_cold) = (files(&warm_in), files(&cold_in));
            let broken = |at: &Path| {
                let module = at.file_name().and_then(|n| n.to_str());
                let module = module.and_then(|n| n.strip_suffix(".oantt"));
                (cold.modules.iter()).any(|m| Some(&*m.name) == module && !m.accepted())
            };
            for (at, bytes) in &left_warm {
                match left_cold.get(at) {
                    Some(cold) => assert!(cold == bytes, "{part:?}: {}", at.display()),
                    None => assert!(
                        broken(at) && as_before.get(at) == Some(bytes),
                        "{part:?}: {}",
                        at.display()
                    ),
                }
            }
            for at in left_cold.keys() {
                assert!(left_warm.contains_key(at), "{part:?}: {}", at.display());
            }
            // no module is made anew only to write the file that was there
            for m in warm.modules.iter().filter(|m| m.accepted()) {
                let at = std::path::PathBuf::from(format!("{}.oantt", m.name));
                let anew = !matches!(m.origin, ModuleOrigin::Artifact { .. });
                let same = left_warm.contains_key(&at) && left_warm.get(&at) == as_before.get(&at);
                assert!(!(anew && same), "{part:?}: {} for nothing", m.name);
            }
            // a run that leaves unopened what it can
            let light_in = copy_of(&kept, "light");
            let light = check(honest(does), &light_in, false, stack);
            assert_eq!(said(&light), said(&cold), "{part:?}");
            assert!(files(&light_in) == left_warm, "{part:?}: other files");
            assert!(light.first_attempt.is_none(), "{part:?}");
            let unopened = |m: &&crate::session::ModuleReport| {
                use crate::session::CheckedFile::Held;
                matches!(&m.checked_file, Held(how) if how.unopened())
            };
            let left = light.modules.iter().filter(unopened).count();
            assert!(left > 0, "{part:?}: no file is left unopened");
            assert_eq!(from_files(&light), from_files(&warm), "{part:?}");
            // what the warm run leaves is as good as what the cold one does
            let next = check(honest(does), &warm_in, true, stack);
            let next_cold = check(honest(does), &cold_in, true, stack);
            assert_eq!(
                (said(&next), from_files(&next)),
                (said(&cold), from_files(&next_cold)),
                "{part:?}"
            );
            // with the change undone all is as it was before it
            let undone = check(honest(AT_FIRST), &copy_of(&warm_in, "undone"), true, stack);
            assert_eq!(said(&undone), said(&base), "{part:?}");
            assert_eq!(kernel_items(&undone), kernel_items(&base), "{part:?}");
            // the record packs from before the change, and no checked file
            let packs_alone = |name: &str| {
                let dir = copy_of(&kept, name);
                for at in files(&dir).keys() {
                    std::fs::remove_file(dir.join(at)).expect("removed");
                }
                dir
            };
            let packs_in = packs_alone("packs");
            let packs = check(honest(does), &packs_in, true, stack);
            assert!(installed(&packs) > 0, "{part:?}: no record is used");
            assert_eq!(said(&packs), said(&cold), "{part:?}");
            assert_eq!(kernel_items(&packs), kernel_items(&cold), "{part:?}");
            assert!(files(&packs_in) == left_cold, "{part:?}: other files");
            // THE CONTROL for that road. With no file to take, the plug-in is asked again for all that it builds, and a record's key is of what
            // was built: so there only a tactic's answer, which is in no key, stands on the identity alone.
            let silent = check((does, AT_FIRST), &packs_alone("silent-packs"), true, stack);
            for (way, _, rests_on) in WAYS {
                if rests_on.contains(&part) {
                    let stale = of(&silent, way) == of(&base, way);
                    assert_eq!(stale, part == OfATactic, "{part:?}: {way}");
                }
            }
        }
        let _ = std::fs::remove_dir_all(&scratch);
    })
}

// ------------------------------------------------------------------------- the order in which a host makes its names

/// A plug-in that builds `Ov.GenA` and `Ov.GenB`: `abbrev pick : T → T → T`, `pick = λ x y. search`, and `lemma : pick a b ≡ a` (in GenB: `≡ b`), `lemma = λ i. a` (`b`).
struct Orders {
    /// the name `y` is made before `x`; they are bound as ever
    y_first: bool,
    /// each name is anchored at a ticket of its own, asked for as the name is made; else both at one place of the text
    tickets: bool,
    says: &'static str,
}

const ORD: &str = "pick lemma";

impl Plugin for Orders {
    fn root(&self) -> &str {
        "Ov"
    }
    fn describe(&self) -> String {
        "this test".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among(["Ov.T", "Ov.GenA", "Ov.GenB"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = (name != "Ov.T").then(|| BuiltModule {
            stretches: vec![crate::plugin::Stretch::at_the_margin(
                ORD,
                crate::span::Handle(0),
            )],
            imports: vec![crate::plugin::BuiltImport {
                module: "Ov.T".to_string(),
                at: crate::span::Handle(0).into(),
            }],
            uses: Vec::new(),
            ..BuiltModule::default()
        });
        Ok(PluginModule {
            built,
            syntax: Vec::new(),
            identity: self.says.to_string(),
            keeps_its_imports: false,
        })
    }
    fn tactics(&self, _: &str) -> Vec<NamedTactic> {
        Vec::new()
    }
    fn extent(&self, at: &Opening<'_>, _: &mut LexScope<'_>) -> Result<usize, Refusal> {
        Err(Refusal::new(Span::new(at.from, at.from), "no syntax"))
    }
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "nothing is formatted here"))
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        use crate::ast::BinderKind;
        use crate::build::{Argument, Bind, LamBind, Lhs, Var};
        let t = std::sync::Arc::clone(m.import("Ov.T").expect("stated").as_ref().expect("loaded"));
        let id = |name: &str| t.named(name)[0].global;
        let search = m.prelude().named("search")[0].global;
        let (pick_at, lemma_at) = (place(ORD, "pick"), place(ORD, "lemma"));
        // pick
        let mut g = m.builder().group(&[], &[]);
        let mut handle = 0;
        let mut given = |names: &mut NameTable<'_, 't>, text: &str| {
            let at = match self.tickets {
                true => {
                    handle += 1;
                    names.place(crate::span::Handle(handle))
                }
                false => pick_at,
            };
            Var::given(names, &super::nm(text), "this test", at).expect("a name")
        };
        let (x, y) = match self.y_first {
            true => {
                let y = given(&mut names, "y");
                (given(&mut names, "x"), y)
            }
            false => {
                let x = given(&mut names, "x");
                (x, given(&mut names, "y"))
            }
        };
        let arrow = |g: &mut crate::build::Group<'t>, dom: Node, cod: Node| {
            g.pi(
                vec![Bind::Domain {
                    kind: BinderKind::Explicit,
                    ty: dom,
                    marker: pick_at,
                }],
                cod,
                pick_at,
            )
        };
        let (a1, a2, a3) = (
            g.global(id("T"), pick_at),
            g.global(id("T"), pick_at),
            g.global(id("T"), pick_at),
        );
        let cod = arrow(&mut g, a2, a3);
        let ty = arrow(&mut g, a1, cod);
        let call = g.tactic(search, 1, pick_at, Vec::new(), pick_at);
        let body = g.lam(vec![LamBind::Name(x), LamBind::Name(y)], call, pick_at);
        g.clause(Lhs::Alias, body, Vec::new(), pick_at);
        let pick = names.name(&super::nm("pick"), pick_at)?;
        let out = m.submit(&names, &g.function(pick, ty)?);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let pick = out.minted[0].1;
        // lemma
        let which = if name == "Ov.GenA" { "a" } else { "b" };
        let mut g = m.builder().group(&[], &[]);
        let con =
            |g: &mut crate::build::Group<'t>, c: &str| g.constructor_ref(vec![id(c)], lemma_at);
        let f = g.global(pick, lemma_at);
        let (a, b) = (con(&mut g, "a"), con(&mut g, "b"));
        let f = g.app(f, Argument::Explicit(a), lemma_at);
        let left = g.app(f, Argument::Explicit(b), lemma_at);
        let right = con(&mut g, which);
        let eq = g.global(id("◌≡◌"), lemma_at);
        let eq = g.app(eq, Argument::Explicit(left), lemma_at);
        let ty = g.app(eq, Argument::Explicit(right), lemma_at);
        let i = Var::given(&mut names, &super::nm("i"), "this test", lemma_at).expect("a name");
        let value = con(&mut g, which);
        let body = g.lam(vec![LamBind::Name(i)], value, lemma_at);
        g.clause(Lhs::Alias, body, Vec::new(), lemma_at);
        let lemma = names.name(&super::nm("lemma"), lemma_at)?;
        let out = m.submit(&names, &g.function(lemma, ty)?);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        Ok(())
    }
}

const OV_T: &str = "pub data T : Type 0 where\n  a b : T\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\n◌≡◌ x y = (i : 𝕀) → T [ i = 0 ↦ x | i = 1 ↦ y ]\n";

fn check_orders(p: Orders, cache: Option<&Path>, stack: antt_terms::StackBudget) -> LibraryChecked {
    let inner = Box::new(MemoryModules(
        [("Ov.T".to_string(), OV_T.to_string())]
            .into_iter()
            .collect(),
    ));
    let plugins = Plugins::new(vec![Arc::new(p) as Arc<dyn Plugin>]).expect("one");
    let mut resolve = WithPlugins::new(inner, plugins).expect("the root is a library");
    let roots = ["Ov.GenA".to_string(), "Ov.GenB".to_string()];
    let opts = CheckOptions {
        cache: cache.map(|dir| Cache {
            dir: dir.to_path_buf(),
            threads: 0,
        }),
        session_wanted: true,
        ..CheckOptions::on(stack)
    };
    check_modules(&roots, &mut resolve, opts).expect("the session opens")
}

/// When a host makes a name decides nothing. A tactic takes the variables in reach in the order in which they are bound, so two builds of one tree that differ only in
/// the order in which the plug-in made the names `x` and `y` find one proof: `pick = λ x y. search` is the same definition in both, and of
/// the two lemmas, `pick a b ≡ a` and `pick a b ≡ b`, the same one holds. That order is in no cache key, so if it decided, the second build
/// would be served the first one's verdicts over the first one's cache: yes for no, and no for yes. Here the second build says and holds the
/// same with no cache, over an empty one, over the first build's files, and over its record packs alone; under the same identity and under
/// another; with both names anchored at one place, and with a ticket for each.
#[test]
fn when_a_host_makes_a_name_decides_nothing() {
    super::with_large_stack(move |stack| {
        let scratch = std::env::temp_dir().join(format!("antt-orders-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&scratch);
        let copy_of = |from: &Path, name: &str| {
            let to = scratch.join(name);
            let _ = std::fs::remove_dir_all(&to);
            super::edits::copy_dir(from, &to);
            to
        };
        let packs_alone = |from: &Path, name: &str| {
            let dir = copy_of(from, name);
            for at in files(&dir).keys() {
                std::fs::remove_file(dir.join(at)).expect("removed");
            }
            dir
        };
        let build = |y_first: bool, tickets: bool, says: &'static str| Orders {
            y_first,
            tickets,
            says,
        };
        let told = |c: &LibraryChecked| (said(c), kernel_items(c));
        for tickets in [false, true] {
            let kept = scratch.join(format!("kept-{tickets}"));
            let first = check_orders(build(false, tickets, "v"), Some(&kept), stack);
            // (one lemma holds, and the other does not)
            let accepted =
                |c: &LibraryChecked, name: &str| c.module(name).expect("reported").accepted();
            assert_ne!(
                accepted(&first, "Ov.GenA"),
                accepted(&first, "Ov.GenB"),
                "{:#?}",
                said(&first)
            );
            let fresh = check_orders(build(true, tickets, "v"), None, stack);
            assert_eq!(
                told(&fresh),
                told(&first),
                "the two builds, tickets: {tickets}"
            );
            let over = [
                (
                    "an empty cache",
                    "v",
                    scratch.join(format!("empty-{tickets}")),
                ),
                ("the first build's files", "v", copy_of(&kept, "c2")),
                ("its record packs alone", "v", packs_alone(&kept, "c3")),
                (
                    "its files, under another identity",
                    "w",
                    copy_of(&kept, "c4"),
                ),
                (
                    "its packs, under another identity",
                    "w",
                    packs_alone(&kept, "c5"),
                ),
            ];
            for (what, says, dir) in over {
                let second = check_orders(build(true, tickets, says), Some(&dir), stack);
                assert_eq!(
                    told(&second),
                    told(&fresh),
                    "over {what}, tickets: {tickets}"
                );
                // (with both names at one place the two builds have one key: over the packs alone the first build's records are installed)
                if !tickets && what == "its record packs alone" {
                    assert!(installed(&second) > 0, "over {what}");
                }
            }
        }
        let _ = std::fs::remove_dir_all(&scratch);
    })
}
