// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A RUN UNDER `--allow-holes` MAY INSTALL A RECORD THAT A RUN WITHOUT THE FLAG MADE: from the module's own pack, or from its pack in a directory below, which is read
//! and never written. The record is held to its reads like any other. What no hole has touched is recorded for runs of both kinds. Each run here is held to a run under the same option with no cache, row by row.

use super::*;
use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::plugin::{
    Bracket, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::session::{NotUsed, RecordUse};
use crate::span::Span;
use std::sync::Arc;

/// `f` is abstract, so what mentions it reads its signature alone; `g` unfolds.
fn h(f: &str, g: &str) -> String {
    format!(
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub f : N\nf = {f}\n\nabbrev pub g : N\ng = {g}\n"
    )
}
/// `a` reads nothing of `f` or `g`; `on-f` and `on-g` mention them and unfold nothing; `by-g` reads the body of `g`.
const U: &str = "from H use N, z, s, f, g\n\npub a : N\na = s z\n\npub on-f : N\non-f = f\n\npub on-g : N\non-g = g\n\npub by-g : Id N g (s z)\nby-g = refl\n";

/// [`U`] with `n` comments at its end: another text, so that its checked file is passed over and its groups are looked up one by one.
fn u(n: usize) -> String {
    format!("{U}{}", "-- a comment\n".repeat(n))
}

/// Where the runs under the flag keep what they check: in the directory of the others, or in one of their own with that one below it.
struct Dirs {
    room: Room,
    two: bool,
}

impl Dirs {
    fn both(test: &str) -> [Dirs; 2] {
        [false, true].map(|two| Dirs {
            room: Room::new(&format!("lent-{test}-{two}")),
            two,
        })
    }
    fn plain(&self) -> PathBuf {
        self.room.dir("plain")
    }
    fn of_the_flag(&self) -> PathBuf {
        self.room.dir(if self.two { "holes" } else { "plain" })
    }
    /// One run over `H` and `U`, held to a run with no cache; and, under the flag in two folders, to leaving the folder below as it lay.
    fn run(&self, h: &str, u: &str, flag: bool) -> LibraryChecked {
        let texts = [("H", h), ("U", u)];
        let under = move |o: CheckOptions| CheckOptions {
            allow_holes: flag,
            ..o
        };
        let (own, below) = match (flag, self.two) {
            (true, true) => (self.of_the_flag(), vec![all_of(self.plain())]),
            _ => (self.plain(), Vec::new()),
        };
        std::fs::create_dir_all(self.plain()).expect("made");
        let before = holds(&self.plain());
        let c = check_under(&texts, Some(own), below, under);
        if flag && self.two {
            assert!(holds(&self.plain()) == before, "something below has moved");
        }
        let fresh = check_under(&texts, None, Vec::new(), under);
        let verdicts = |c: &LibraryChecked| crate::session::verdicts_among(&c.modules);
        assert_eq!(verdicts(&c), verdicts(&fresh), "two folders: {}", self.two);
        if !loaded(of(&c, "U")) {
            assert_eq!(rows(&c), rows(&fresh), "two folders: {}", self.two);
        }
        c
    }
    fn records_of_u(&self, dir: PathBuf) -> usize {
        let at = Cache { dir, threads: 0 }.records_path_of("U");
        crate::records::Pack::read(&at, "U", "").0.len()
    }
}

/// What a run says of each declaration of `U`.
fn rows(c: &LibraryChecked) -> Vec<String> {
    (of(c, "U").decls.iter())
        .map(|d| {
            let errors: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            let helpers: Vec<String> = (d.auxiliary.iter())
                .map(|a| format!("{} : {} = {}", a.name, a.ty, a.body))
                .collect();
            format!(
                "{} {:?} assumed {} on {:?} {errors:?} {helpers:?}",
                d.name, d.status, d.assumed, d.depends_on_holes
            )
        })
        .collect()
}

fn row<'c>(c: &'c LibraryChecked, name: &str) -> &'c crate::session::DeclReport {
    (of(c, "U").decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no row of {name}"))
}

fn installed(c: &LibraryChecked, name: &str) -> bool {
    matches!(row(c, name).record, RecordUse::Installed { .. })
}

/// The first run under the flag installs what a run without it recorded. What a pack below has lent and the run has used is the flag's own from then on, so the run after needs nothing
/// below; in one directory nothing is copied, and the pack does not grow.
#[test]
fn a_run_under_the_flag_installs_what_a_run_without_it_recorded() {
    for d in Dirs::both("taken") {
        let proved = h("z", "s z");
        d.run(&proved, &u(0), false);
        let made = d.records_of_u(d.plain());
        assert!(made >= 4, "PREMISE: {made} records");
        let c = d.run(&proved, &u(1), true);
        for name in ["a", "on-f", "on-g", "by-g"] {
            assert!(installed(&c, name), "{name}: {:?}", row(&c, name).record);
        }
        assert_eq!(d.records_of_u(d.of_the_flag()), made, "two: {}", d.two);
        if d.two {
            std::fs::remove_dir_all(d.plain().join("records")).expect("removed");
        }
        let c = d.run(&proved, &u(2), true);
        for name in ["a", "on-f", "on-g", "by-g"] {
            assert!(installed(&c, name), "{name}: {:?}", row(&c, name).record);
        }
    }
}

/// What a pack below has lent and the run has not used is not saved.
#[test]
fn a_lent_record_that_was_not_used_is_not_saved() {
    let [_, d] = Dirs::both("unused");
    let proved = h("z", "s z");
    d.run(&proved, &format!("{U}\npub gone : N\ngone = z\n"), false);
    let made = d.records_of_u(d.plain());
    d.run(&proved, U, true);
    assert_eq!(d.records_of_u(d.of_the_flag()), made - 1);
}

/// A HOLE DUG BENEATH A RECORD IS NOT HIDDEN BY IT. A hole in a definition that unfolds leaves its row as it was. What only mentions it is installed, and is told to rest on the hole: that
/// is settled from the kernel's items, and is no part of a record. What read its body has a read that fails, and is elaborated. A hole in an abstract definition moves its row, since the
/// kernel holds another kind of item for it: what mentions it is elaborated, and is told likewise.
#[test]
fn a_hole_that_is_dug_beneath_a_lent_record_is_told_or_unseats_it() {
    let stale = |c: &LibraryChecked, name: &str| {
        let record = &row(c, name).record;
        let why = match record {
            RecordUse::NotInstalled { why, .. } => Some(why),
            _ => None,
        };
        assert!(
            matches!(why, Some(NotUsed::Stale { .. })),
            "{name}: {record:?}"
        );
    };
    for d in Dirs::both("dug-unfolds") {
        d.run(&h("z", "s z"), &u(0), false);
        let c = d.run(&h("z", "?"), &u(1), true);
        assert!(installed(&c, "on-g"), "{:?}", row(&c, "on-g").record);
        assert_eq!(row(&c, "on-g").depends_on_holes, ["H.g"]);
        stale(&c, "by-g");
        assert_ne!(row(&c, "by-g").status, Status::Admitted);
        assert!(installed(&c, "a") && installed(&c, "on-f"));
        assert!(row(&c, "a").depends_on_holes.is_empty());
    }
    for d in Dirs::both("dug-abstract") {
        d.run(&h("z", "s z"), &u(0), false);
        let c = d.run(&h("?", "s z"), &u(1), true);
        stale(&c, "on-f");
        assert_eq!(row(&c, "on-f").depends_on_holes, ["H.f"]);
        assert!(installed(&c, "a") && installed(&c, "on-g") && installed(&c, "by-g"));
    }
}

/// A RECORD THAT A RUN WITHOUT THE FLAG MADE NEVER RESTED ON A HOLE: in such a run what mentions a hole is skipped, and gets no record. So under the flag there is none to install for it.
#[test]
fn a_run_without_the_flag_records_nothing_that_rests_on_a_hole() {
    for d in Dirs::both("never") {
        let holed = h("?", "s z");
        let plain = d.run(&holed, &u(0), false);
        assert_ne!(row(&plain, "on-f").status, Status::Admitted, "PREMISE");
        let c = d.run(&holed, &u(1), true);
        assert!(
            matches!(row(&c, "on-f").record, RecordUse::NotFound { .. }),
            "{:?}",
            row(&c, "on-f").record
        );
        assert_eq!(row(&c, "on-f").depends_on_holes, ["H.f"]);
        assert!(installed(&c, "a"), "{:?}", row(&c, "a").record);
    }
}

/// A RECORD THAT WAS MADE WHILE THE HOLE STOOD comes from a run in which the holed definition, and all that mentions it, was not admitted. A group with no hole can fare otherwise
/// there than under the flag. Each such record is missed by its key or refused by a read. `y` spells a constructor that `D`, which rests on the hole, has too: its key differs.
/// `dropped` mentions the hole where elaboration drops the mention: it was skipped, and has no record. `t`'s note prints a name behind the word `H`, which the hole has for its name: it read
/// that no definition had that name. `free` looks at none of it, and is installed.
#[test]
fn a_record_that_was_made_while_the_hole_stood_is_missed_or_refused_where_the_flag_matters() {
    const TEXT: &str = "pub H : Type 0\nH = ?\n
pub data D : Type 0 where\n  c : H → D\n
pub data E : Type 0 where\n  c : E\n
pub y : E\ny = c\n
abbrev pub K : Type 0 → Type 0 → Type 0\nK X Y = X\n
pub dropped : E → E\ndropped = λ (x : K E H). x\n
pub t : package.H.N\nt = search (package.H.g)\n
pub free : Type 1\nfree = Type 0\n";
    for d in Dirs::both("while") {
        let proved = h("z", "s z");
        let plain = d.run(&proved, TEXT, false);
        for name in ["y", "t", "free"] {
            assert_eq!(
                row(&plain, name).status,
                Status::Admitted,
                "PREMISE: {name}"
            );
        }
        assert_ne!(row(&plain, "dropped").status, Status::Admitted, "PREMISE");
        let c = d.run(&proved, TEXT, true);
        for name in ["y", "dropped"] {
            let record = &row(&c, name).record;
            assert!(
                matches!(record, RecordUse::NotFound { .. }),
                "{name}: {record:?}"
            );
        }
        let record = &row(&c, "t").record;
        assert_eq!(record.word(), "stale-name-taken", "{record:?}");
        assert!(installed(&c, "free"), "{:?}", row(&c, "free").record);
        assert_eq!(row(&c, "dropped").status, Status::Admitted);
    }
}

/// THE OTHER WAY: what a run under the flag records of a group that no hole has touched serves a run without the flag over the same directory. What mentions a hole, by a mention that
/// is dropped too, or rests on one, does not, also once the hole is filled.
#[test]
fn a_run_without_the_flag_installs_what_a_run_under_it_recorded_beside_it() {
    let own = "\npub above : N\nabove = on-g\n\npub mine : N\nmine = ?\n\nabbrev K : Type 0 → N → Type 0\nK X y = X\n\npub dropped : N → N\ndropped = λ (x : K N g). x\n";
    let text =
        |n: usize| format!("{}{own}", u(n)).replace("pub by-g : Id N g (s z)\nby-g = refl\n", "");
    for d in Dirs::both("back") {
        let holed = h("z", "?");
        d.run(&holed, &text(0), true);
        let c = d.run(&holed, &text(1), false);
        assert_eq!(installed(&c, "a") && installed(&c, "on-f"), !d.two);
        for name in ["on-g", "above", "mine", "dropped"] {
            assert!(!installed(&c, name), "{name}");
            assert_ne!(row(&c, name).status, Status::Admitted, "{name}");
        }
        let c = d.run(&h("z", "s z"), &text(2), false);
        for name in ["on-g", "above", "mine", "dropped"] {
            assert!(!installed(&c, name), "{name}");
        }
    }
}

/// Nor does a set of a set whose member is a constructor that rests on a hole.
#[test]
fn a_set_that_reaches_a_hole_through_a_constructor_stays_under_the_flags_key() {
    let with_a_set =
        |f: &str| h(f, "z") + "\npub data Q : N → Type 0 where\n  q : Q f\n\npub ruleset S = (q)\n";
    let text = |n: usize| {
        format!(
            "from H use S\n\npub ruleset T = (S)\n{}",
            "-- below\n".repeat(n)
        )
    };
    let [d, _] = Dirs::both("set");
    d.run(&with_a_set("?"), &text(0), true);
    assert!(!installed(&d.run(&with_a_set("z"), &text(1), false), "T"));
}

/// What stands by its signature stays under the flag's key: the refusal that a run without the flag has kept of it is still there for the next such run.
#[test]
fn a_refused_body_that_stands_leaves_the_plain_refusal_in_its_place() {
    let text = |n: usize| {
        format!("{}\npub no : Id N z (s z)\nno = search\n", u(0)) + &"-- below\n".repeat(n)
    };
    for d in Dirs::both("stands") {
        let proved = h("z", "s z");
        d.run(&proved, &text(0), false);
        d.run(&proved, &text(1), true);
        let c = d.run(&proved, &text(2), false);
        assert!(installed(&c, "no"), "{:?}", row(&c, "no").record);
    }
}

/// THE STATE THAT THIS WAS BUILT FOR: the hole is filled by a term that is refused, so what stands above it is made from source under the flag for the first time.
/// What does not wait for the refusal is installed.
#[test]
fn above_a_hole_that_is_filled_by_a_refused_term_the_rest_is_installed() {
    for d in Dirs::both("refused") {
        d.run(&h("z", "s z"), &u(0), false);
        d.run(&h("?", "s z"), &u(0), true);
        // (in its signature too, so that nothing stands in for it)
        let c = d.run(&h("N", "s z").replace("f : N", "f : N N"), &u(0), true);
        assert!(!loaded(of(&c, "U")), "PREMISE: U is made from source");
        assert!(
            installed(&c, "a") && installed(&c, "by-g"),
            "{:?}",
            rows(&c)
        );
        assert_ne!(row(&c, "on-f").status, Status::Admitted);
    }
}

/// Runs of both kinds by turns, while a hole is dug, filled and dug again, in each of the two definitions: each says what a run with no cache says ([`Dirs::run`]).
#[test]
fn runs_of_both_kinds_by_turns_say_what_runs_with_no_cache_say() {
    let bodies = [
        ("z", "s z"),
        ("?", "s z"),
        ("z", "s z"),
        ("z", "?"),
        ("?", "?"),
        ("N", "s z"),
        ("z", "z"),
        ("?", "s z"),
        ("z", "s z"),
    ];
    for first in [false, true] {
        for d in Dirs::both(&format!("turns-{first}")) {
            for (n, (f, g)) in bodies.iter().enumerate() {
                d.run(&h(f, g), &u(2 * n), first);
                d.run(&h(f, g), &u(2 * n + 1), !first);
            }
        }
    }
}

/// A pack below lends only where the cache's own directory has no usable pack of the module: an empty one hides it, which is what a run leaves that has panicked over a lent record.
#[test]
fn an_empty_pack_of_the_flags_own_hides_the_pack_below() {
    let [_, d] = Dirs::both("hidden");
    let proved = h("z", "s z");
    d.run(&proved, &u(0), false);
    let own = Cache {
        dir: d.of_the_flag(),
        threads: 0,
    };
    (crate::records::Pack::empty("U", "").save(&own.records_path_of("U"))).expect("written");
    let c = d.run(&proved, &u(1), true);
    let record = &row(&c, "a").record;
    assert!(
        matches!(record, RecordUse::NotFound { given: 0 }),
        "{record:?}"
    );
}

/// A run that panics while it installs a lent record leaves the folder below as it lay, and an empty pack at the module's own place: the next run elaborates the module's groups.
#[test]
fn a_panic_over_a_lent_record_leaves_an_empty_pack_of_the_flags_own() {
    use crate::session::{Fault, FaultAt, with_planted_fault};
    let [_, d] = Dirs::both("panic");
    let proved = h("z", "s z");
    d.run(&proved, &u(0), false);
    let before = holds(&d.plain());
    let texts: Map<String, String> = [("H", proved.clone()), ("U", u(1))]
        .map(|(name, text)| (name.to_string(), text))
        .into_iter()
        .collect();
    let (own, below) = (d.of_the_flag(), vec![all_of(d.plain())]);
    let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                allow_holes: true,
                cache: Some(Cache {
                    dir: own,
                    threads: 0,
                }),
                cache_below: below,
                ..CheckOptions::on(stack)
            };
            let fault = Fault {
                declaration: "on-f".to_string(),
                at: FaultAt::Install,
            };
            let check = || check_modules(&["U".to_string()], &mut MemoryModules(texts), opts);
            drop(with_planted_fault(fault, check));
        })
    }));
    assert!(ended.is_err(), "the panic ends the run");
    assert!(holds(&d.plain()) == before, "something below has moved");
    let c = d.run(&proved, &u(1), true);
    let record = &row(&c, "on-f").record;
    assert!(
        matches!(record, RecordUse::NotFound { given: 0 }),
        "{record:?}"
    );
}

/// A plug-in whose module declares `x` twice: with a hole for its body, and then filled.
struct Twice;

impl Plugin for Twice {
    fn root(&self) -> &str {
        "Gen"
    }
    fn describe(&self) -> String {
        "a plug-in that declares a name twice".into()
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
            _ => Err(format!("there is no module {name}")),
        }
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
        let at = Span::at(0);
        for hole in [true, false] {
            let mut g = m.builder().group(&[], &[]);
            let ty = g.universe(Level::num(1), at);
            let body = match hole {
                true => g.hole(None, None, at),
                false => g.universe(Level::num(0), at),
            };
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let name = names.given(&crate::tests::nm("x"), "this test", at)?;
            m.submit(&names, &g.function(name, ty)?);
        }
        Ok(())
    }
}

/// A FRONT END DECLARES THE HOLE'S NAME AGAIN, FILLED. Without the flag the hole is not admitted, so the second declaration is, and gets a record. Under the flag the name is taken by
/// the hole: that record is found and declined, and the declaration is refused, as in a run with no cache.
#[test]
fn the_record_of_a_declaration_that_has_the_name_of_the_hole_is_declined() {
    let run = |own: Option<PathBuf>, below: Vec<Below>, flag: bool| {
        antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![Arc::new(Twice) as Arc<dyn Plugin>]).expect("one");
            let texts = [("Top".to_string(), "from Gen.M use x\n".to_string())];
            let texts = Box::new(MemoryModules(texts.into_iter().collect()));
            let mut resolve = WithPlugins::new(texts, plugins).expect("each root is a library");
            let opts = CheckOptions {
                allow_holes: flag,
                cache: own.map(|dir| Cache { dir, threads: 0 }),
                cache_below: below,
                ..CheckOptions::on(stack)
            };
            check_modules(&["Top".to_string()], &mut resolve, opts).expect("the session opens")
        })
    };
    let second = |c: &LibraryChecked| {
        let d = &of(c, "Gen.M").decls[1];
        let errors: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
        (d.status, errors)
    };
    for d in Dirs::both("twice") {
        let plain = run(Some(d.plain()), Vec::new(), false);
        assert_eq!(second(&plain).0, Status::Admitted, "PREMISE");
        let below = (d.two.then(|| all_of(d.plain()))).into_iter().collect();
        let c = run(Some(d.of_the_flag()), below, true);
        let record = &of(&c, "Gen.M").decls[1].record;
        assert_eq!(record.word(), "declined", "{record:?}");
        assert_eq!(second(&c).0, Status::Rejected);
        assert_eq!(second(&c), second(&run(None, Vec::new(), true)));
    }
}

#[test]
fn records_are_installed_from_an_archive_as_from_a_directory() {
    let opened = archive::over_archives(&[
        a_run_under_the_flag_installs_what_a_run_without_it_recorded,
        a_hole_that_is_dug_beneath_a_lent_record_is_told_or_unseats_it,
        an_empty_pack_of_the_flags_own_hides_the_pack_below,
    ]);
    assert!(opened.contains(&PathBuf::from("records/U.decls.oantt")));
}

/// A lent record is held to the order that it read.
#[test]
fn a_lent_record_is_held_to_the_order_that_it_read() {
    let text = |first: &str, second: &str| {
        format!(
            "from H use N, z\n\nabbrev pub {first} : N\n{first} = z\n\nabbrev pub {second} : N\n{second} = z\n\npub r : Id N p q\nr = refl\n\npub t : N\nt = z\n"
        )
    };
    for d in Dirs::both("order-read") {
        let proved = h("z", "s z");
        d.run(&proved, &text("p", "q"), false);
        let c = d.run(&proved, &text("q", "p"), true);
        assert!(
            matches!(
                row(&c, "r").record,
                RecordUse::NotInstalled {
                    why: NotUsed::Stale { .. },
                    ..
                }
            ),
            "{:?}",
            row(&c, "r").record
        );
    }
}
