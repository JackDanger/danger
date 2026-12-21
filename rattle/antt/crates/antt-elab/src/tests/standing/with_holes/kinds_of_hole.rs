// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every kind of hole under every kind of reader; a hole that is dug, filled and dug again; a plug-in's module over a hole.

use super::*;

// ------------------------------------------------------------------------------------------------ every kind of hole, and every road to it

/// What stands before each kind of hole in its module.
const BASE: &str =
    "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\npub good : N\ngood = zero\n\n";

/// A kind of hole: its name here; the declarations that have it, which follow [`BASE`] in the module `H`; the name that its readers take from `H`; a type and a term that mention that
/// name, in which `@` stands for the way to `H`'s names; whether under the flag the declaration stands in by its signature; and whether its module can then have a checked file. (A probe keeps an
/// error as data, which no file holds: its declaration is elaborated again in every run.)
type Kind = (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    bool,
    bool,
);

const KINDS: [Kind; 7] = [
    ("a-body", "pub f : N\nf = ?\n", "f", "@N", "@f", true, true),
    (
        "a-signature",
        "pub f : ?\nf = zero\n",
        "f",
        "@N",
        "@f",
        false,
        false,
    ),
    (
        "a-probe",
        "pub f : N\nf = {! zero !}\n",
        "f",
        "@N",
        "@f",
        true,
        false,
    ),
    (
        "a-where-function",
        "pub f : N\nf = g\n  where\n    g : N\n    g = ?\n",
        "f",
        "@N",
        "@f",
        true,
        true,
    ),
    (
        "a-data-type",
        "pub data T : Type 0 where\n  c : ? → T\n",
        "T",
        "@T → @T",
        "λ t. t",
        false,
        false,
    ),
    (
        "a-record",
        "pub record T : Type 0 where\n  pub x : ?\n",
        "T",
        "@T → @T",
        "λ t. t",
        false,
        false,
    ),
    // (without the flag `h` is skipped; under it `h` rests on the hole)
    (
        "a-skip-behind-it",
        "pub f : N\nf = ?\n\npub h : N\nh = f\n",
        "f",
        "@N",
        "@f",
        true,
        true,
    ),
];

/// The module with the hole, and its readers. Six read what is admitted of it and rest on no hole: by a `use` line, by a path alone, by a `pub use`, through that one, by the type of a value of
/// that one, and by the type of that. Five mention what has the hole, by the same roads.
fn readers_of((_, holed, name, ty, term, ..): Kind) -> Vec<(&'static str, String)> {
    let by = |way: &str, text: &str| text.replace('@', way);
    vec![
        ("H", format!("{BASE}{holed}")),
        (
            "ByUse",
            "from H use N, good\n\npub u : N\nu = good\n".into(),
        ),
        ("ByPath", "pub p : H.N\np = H.good\n".into()),
        (
            "Passes",
            "pub from H use N, good\n\npub m : N\nm = good\n".into(),
        ),
        (
            "Chain",
            "from Passes use N, good\n\npub r : N\nr = good\n".into(),
        ),
        (
            "ByType",
            "from Passes use m\n\npub t : Id _ m m\nt = refl\n".into(),
        ),
        (
            "ByTypeAbove",
            "from ByType use t\n\npub c : Id _ t t\nc = refl\n".into(),
        ),
        (
            "OnUse",
            format!(
                "from H use N, {name}\n\npub x : {}\nx = {}\n",
                by("", ty),
                by("", term)
            ),
        ),
        (
            "OnPath",
            format!("pub y : {}\ny = {}\n", by("H.", ty), by("H.", term)),
        ),
        (
            "OnPasses",
            format!(
                "pub from H use N, {name}\n\npub k : {}\nk = {}\n",
                by("", ty),
                by("", term)
            ),
        ),
        (
            "OnChain",
            format!(
                "from OnPasses use N, {name}\n\npub l : {}\nl = {}\n",
                by("", ty),
                by("", term)
            ),
        ),
        (
            "OnType",
            "from OnPasses use k\n\npub v : Id _ k k\nv = refl\n".into(),
        ),
    ]
}

/// SEVEN KINDS OF HOLE, each with readers on every road: a body, a signature, a probe, a `where` function, a data type, a record, and a hole with a declaration behind it that rests on it. Runs
/// without the flag and under it, a comment in the module with the hole, and more of both. [`World::run_under`] holds each run to the road without the records and to a fresh run, row by row. The
/// test itself sees to it that a hole is told in every run under the flag; and, for the kinds of which the module can be filed there, that in a run under the flag which follows another with
/// nothing edited between them EVERY root stands.
#[test]
fn readers_over_every_kind_of_hole_say_what_a_fresh_run_says() {
    for kind in KINDS {
        for layout in LAYOUTS {
            let texts = readers_of(kind);
            let texts: Vec<(&str, &str)> = texts.iter().map(|(n, t)| (*n, &t[..])).collect();
            let roots: Vec<&str> = texts.iter().map(|(name, _)| *name).collect();
            let mut w = world(kind.0, layout, &texts);
            let mut last_was_flagged = false;
            for (step, act) in "ppfffpf#ffppff".chars().enumerate() {
                let at = format!("{}, {layout:?}, step {step}", kind.0);
                match act {
                    'p' => {
                        let c = w.run_under(&roots, plainly);
                        assert!(
                            !verdict(&c).builds(),
                            "{at}: without the flag a hole is a refusal"
                        );
                    }
                    'f' => {
                        let c = w.run_under(&roots, allow_holes);
                        let h = c.module("H").expect("reported");
                        assert!(h.hole_counts().goals > 0, "{at}: no hole is told");
                        if kind.5 {
                            assert_eq!(verdict(&c), Verdict::AcceptedWithHoles, "{at}");
                            assert_eq!(assumed(&c), ["H.f"], "{at}");
                        }
                        if kind.6 && last_was_flagged {
                            assert_eq!(told(&c), all(&roots, Stands), "{at}");
                        }
                    }
                    _ => w.set("H", &commented(texts[0].1)),
                }
                last_was_flagged = act == 'f';
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------ dug, filled, dug again

/// A HOLE IS DUG, FILLED, AND DUG AGAIN, under roots that stand. The deep mark of all that reaches the module moves with its text. So after each edit the module is made, what reaches it is visited,
/// and the run tells of the hole, or of none; the line of the filled module has lost its rows, and so have those above it. From the run after that all stand again. With runs without the flag between
/// them too, which go by their own record.
#[test]
fn a_hole_that_is_dug_filled_and_dug_again_is_told_as_a_fresh_run_tells_it() {
    let filled = H.replace("f = ?", "f = zero");
    for layout in LAYOUTS {
        for plain_runs_between in [false, true] {
            let test = format!("dug-{plain_runs_between}");
            let mut w = world(&test, layout, &[("H", &filled), ("U", U), ("W", W)]);
            for (step, holed) in [false, true, false, true, true, false]
                .into_iter()
                .enumerate()
            {
                let at = format!("{layout:?}, {test}, step {step}");
                w.set("H", if holed { H } else { &filled });
                if plain_runs_between {
                    assert_eq!(
                        verdict(&w.run_under(&THREE, plainly)).builds(),
                        !holed,
                        "{at}"
                    );
                }
                for run in 1..=3 {
                    let c = w.run_under(&THREE, allow_holes);
                    let (wanted, rests): (_, &[&str]) = match holed {
                        true => (Verdict::AcceptedWithHoles, &["H.f"]),
                        false => (Verdict::Accepted, &[]),
                    };
                    assert_eq!(verdict(&c), wanted, "{at}, run {run}");
                    assert_eq!(assumed(&c), rests, "{at}, run {run}");
                    let on_holes: Vec<&String> = (c.module("U").expect("reported").decls.iter())
                        .flat_map(|d| &d.depends_on_holes)
                        .collect();
                    assert_eq!(on_holes, rests, "{at}, run {run}");
                    if run > 1 {
                        assert_eq!(told(&c), all(&THREE, Stands), "{at}, run {run}");
                    }
                }
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------ a plug-in's module over a hole

/// A text with a hole where [`in_part`]'s has a refusal: `good` is admitted, and `bad` stands in by its signature.
const GOOD_AND_A_HOLE: &str =
    "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : Type 1\nbad = ?\n";

/// Of the row `name` of `G.Given`: its place, and those of its goals, in the plug-in's own terms ([`ModuleReport::placed`]); and the holes beneath it.
fn placed(c: &LibraryChecked, name: &str) -> (String, Vec<String>, Vec<String>) {
    let m = c.module("G.Given").expect("reported");
    let [d] = row(c, "G.Given", name)[..] else {
        panic!("one row of {name}: {:?}", m.decls)
    };
    (
        format!("{:?}", m.placed(d.span)),
        (d.goals.iter().map(|g| format!("{:?}", m.placed(g.span)))).collect(),
        d.depends_on_holes.clone(),
    )
}

/// A MODULE THAT A PLUG-IN FILLS, whose mark the plug-in states and whose declarations stand in no text: each place is a ticket, which a line keeps by its number, and which the report hands back
/// with the plug-in's own handle. Here such a module RESTS ON A HOLE of a text (`tie-bad` cites `A.bad`), and STATES A HOLE of its own (`dug`), with a declaration at the very ticket of that one
/// which rests on it (`on-dug`). Under the flag it stands, and the plug-in is not asked to fill it. Its rows are at their tickets, in the same order, on every road: made, standing, without the
/// records, for a caller that wants the session. A text above it that rests on its hole stands too. With the hole of the text filled, the module is visited, and rests on that hole no more.
#[test]
fn a_module_that_a_plugin_fills_stands_over_a_hole_with_its_rows_at_their_tickets() {
    fn wanted_with_holes(opts: CheckOptions) -> CheckOptions {
        session_wanted(allow_holes(opts))
    }
    for layout in LAYOUTS {
        let plugin = Given {
            cites: true,
            digs: Digs::AHoleAndWhatRestsOnIt,
            ..Given::new("this test", true)
        };
        let asked = Arc::clone(&plugin.asked);
        let texts = [
            ("A", GOOD_AND_A_HOLE),
            ("User", "pub u : Type 1\nu = G.Given.tie-good\n"),
            ("OnTheText", "pub v : Type 1\nv = G.Given.tie-bad\n"),
            ("OnTheDug", "pub w : Type 1\nw = G.Given.on-dug\n"),
        ];
        let roots = ["A", "G.Given", "User", "OnTheText", "OnTheDug"];
        let mut w =
            World::plugged(&format!("holes-filled-{layout:?}"), &texts, plugin).laid_out(layout);
        let cold = w.run_under(&roots, allow_holes);
        assert_eq!(told(&cold), all(&roots, Made), "{layout:?}");
        let rows = |c: &LibraryChecked| {
            let names: Vec<String> = (c.module("G.Given").expect("reported").decls.iter())
                .filter(|d| d.status != Status::Admitted || !d.depends_on_holes.is_empty())
                .map(|d| d.name.clone())
                .collect();
            (
                names,
                ["tie-bad", "dug", "on-dug"].map(|name| placed(c, name)),
            )
        };
        let first = rows(&cold);
        assert_eq!(first.0, ["tie-bad", "dug", "on-dug"], "PREMISE, {layout:?}");
        let [tie, dug, on_dug] = &first.1;
        assert!(
            tie.0.contains("11") && tie.2 == ["A.bad"],
            "PREMISE: {tie:?}"
        );
        assert!(
            dug.0.contains("20") && dug.1.len() == 1 && dug.1[0].contains("21"),
            "PREMISE: {dug:?}"
        );
        assert!(
            on_dug.0.contains("20") && on_dug.2 == ["dug"],
            "PREMISE: {on_dug:?}"
        );
        for run in 2..=3 {
            asked.lock().expect("not poisoned").clear();
            let c = w.with_the_record(&roots, allow_holes).checked;
            assert!(
                !(asked.lock().expect("not poisoned")).contains(&"fill G.Given".to_string()),
                "{layout:?}, run {run}: the plug-in is asked to fill a module that stands"
            );
            assert_eq!(told(&c), all(&roots, Stands), "{layout:?}, run {run}");
            assert_eq!(rows(&c), first, "{layout:?}, run {run}");
            assert_eq!(
                assumed(&c),
                ["A.bad", "G.Given.dug"],
                "{layout:?}, run {run}"
            );
            w.without_the_record(&roots, allow_holes);
        }
        // (the three roads, held to one another and to a fresh run)
        assert_eq!(rows(&w.run_under(&roots, allow_holes)), first, "{layout:?}");
        assert_eq!(
            rows(&w.run_under(&roots, wanted_with_holes)),
            first,
            "{layout:?}"
        );
        w.set("A", &GOOD_AND_A_HOLE.replace("bad = ?", "bad = Type 0"));
        let c = w.run_under(&roots, allow_holes);
        assert!(!stands(of(&told(&c), "G.Given")), "{layout:?}");
        assert_eq!(assumed(&c), ["G.Given.dug"], "{layout:?}");
        assert!(
            row(&c, "G.Given", "tie-bad")
                .iter()
                .all(|d| d.depends_on_holes.is_empty()),
            "{layout:?}"
        );
        assert_eq!(flagged(&w, &roots), all(&roots, Stands), "{layout:?}");
    }
}

/// Such a module that STATES A HOLE AND NOTHING ELSE: no note, no axiom, nothing that rests on anything. Its line keeps the plug-in's handles all the same, by which the places of the hole's row are
/// told. (As the design first stood, a file with nothing to say but its holes counted as silent: it would have kept no handles, and the row could not have been read against its tickets.)
#[test]
fn a_module_that_a_plugin_fills_with_a_hole_and_nothing_else_to_say_keeps_its_handles() {
    for layout in LAYOUTS {
        let plugin = Given {
            digs: Digs::AHole,
            ..Given::new("this test", true)
        };
        let w = World::plugged(&format!("holes-lone-{layout:?}"), &[], plugin).laid_out(layout);
        let first = placed(&w.run_under(&["G.Given"], allow_holes), "dug");
        assert!(
            first.0.contains("20") && first.1.len() == 1 && first.1[0].contains("21"),
            "PREMISE: {first:?}"
        );
        for run in 2..=3 {
            let c = w.run_under(&["G.Given"], allow_holes);
            assert_eq!(told(&c), all(&["G.Given"], Stands), "{layout:?}, run {run}");
            assert_eq!(placed(&c, "dug"), first, "{layout:?}, run {run}");
            assert_eq!(assumed(&c), ["G.Given.dug"], "{layout:?}, run {run}");
        }
    }
}

/// TWO ROWS AT ONE PLACE KEEP THE ORDER IN WHICH THEY WERE DECLARED, whichever comes first. A host may declare two things at one ticket. Here `first`, which rests on another module's hole, comes
/// before `dug`, which has a hole of its own; the test of the rows at their tickets, above, has the hole first. A line keeps the rows with holes in one string and what merely rests in another,
/// so the order cannot be read off the places: it is that of the list of what each row rests on, which is the order of the report that the line was made of.
#[test]
fn two_rows_at_one_ticket_stand_in_the_order_in_which_they_were_declared() {
    for layout in LAYOUTS {
        let plugin = Given {
            // (by which the module may name `A.bad`)
            cites: true,
            digs: Digs::WhatRestsOnAHoleAndThenAHole,
            ..Given::new("this test", true)
        };
        let texts = [("A", GOOD_AND_A_HOLE)];
        let roots = ["A", "G.Given"];
        let w = World::plugged(&format!("holes-tie-{layout:?}"), &texts, plugin).laid_out(layout);
        let rows = |c: &LibraryChecked| -> Vec<String> {
            (c.module("G.Given").expect("reported").decls.iter())
                .filter(|d| d.status != Status::Admitted || !d.depends_on_holes.is_empty())
                .map(|d| d.name.clone())
                .collect()
        };
        let made = rows(&w.run_under(&roots, allow_holes));
        let (first, dug) = (
            made.iter().position(|n| n == "first"),
            made.iter().position(|n| n == "dug"),
        );
        assert!(first.is_some() && first < dug, "PREMISE: {made:?}");
        for run in 2..=3 {
            let c = w.run_under(&roots, allow_holes);
            assert_eq!(told(&c), all(&roots, Stands), "{layout:?}, run {run}");
            assert_eq!(rows(&c), made, "{layout:?}, run {run}");
        }
    }
}
