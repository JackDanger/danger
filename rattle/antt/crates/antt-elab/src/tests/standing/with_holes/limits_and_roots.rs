// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Other limits, `mod` lines that change, other sets of roots, whole libraries and projects.

use super::*;

/// Under `--allow-holes`, and a limit of `N` steps for each task.
fn holes_and_steps<const N: u64>(opts: CheckOptions) -> CheckOptions {
    let limits = antt_terms::store::Limits {
        max_steps: N,
        ..opts.limits
    };
    allow_holes(CheckOptions { limits, ..opts })
}

/// Under `--allow-holes`, and a step limit that is one step higher.
fn holes_and_more_steps(opts: CheckOptions) -> CheckOptions {
    allow_holes(more_steps(opts))
}

/// THE LIMITS stand under every line of the flag's record too, and under the plain lines that a run under the flag goes by. A run under the flag with other limits, over a directory in which all
/// stands: nothing stands. So under a limit that is one step higher, where all is kept; and under limits so low that something meets them, where the run says what a fresh run under those
/// limits says. The runs under the first limits that follow find their way back: all stands again after two of them at most, and the hole is told throughout.
#[test]
fn under_other_limits_nothing_stands_under_the_flag_either() {
    let proof = "from H use N, zero, suc\n\nabbrev pub plus : N → N → N\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\npub four : Id N (plus (suc (suc zero)) (suc (suc zero))) (suc (suc (suc (suc zero))))\nfour = refl\n";
    let texts = [("H", H), ("U", U), ("W", W), ("Proof", proof)];
    let roots = ["H", "U", "W", "Proof"];
    for layout in LAYOUTS {
        for plain_first in [false, true] {
            let w = world(&format!("limits-{plain_first}"), layout, &texts);
            if plain_first {
                w.run(&roots);
                w.run(&roots);
            }
            w.settle_under(&roots, allow_holes);
            let lower: [Under; 4] = [
                holes_and_more_steps,
                holes_and_steps::<200>,
                holes_and_steps::<40>,
                holes_and_steps::<8>,
            ];
            for (nth, under) in lower.into_iter().enumerate() {
                let said = told(&w.run_under(&roots, under));
                assert!(
                    said.iter().all(|(_, how)| !stands(*how)),
                    "{layout:?}, limit {nth}: {said:?}"
                );
                w.run_under(&roots, under);
                let c = w.run_under(&roots, allow_holes);
                assert!(
                    told(&c).iter().all(|(_, how)| !stands(*how)),
                    "{layout:?}, back from limit {nth}: {:?}",
                    told(&c)
                );
                assert_eq!(assumed(&c), ["H.f"], "{layout:?}, back from limit {nth}");
                w.settle_under(&roots, allow_holes);
            }
        }
    }
}

/// EDITS TO `mod` LINES under the flag. A parent declares two children and passes on the names of one of them; each child has an `a`, and that of the second is a hole. A reader names `P.a`. As the parent's
/// lines change, the reader comes to rest on the hole and ceases to: it is unseated each time, and told as a fresh run tells it. A child that is no longer declared, or is private, and comes back.
#[test]
fn a_mod_line_that_changes_unseats_what_walks_through_it_under_the_flag_too() {
    let one = "pub mod One\npub mod Two\npub from P.One use *\n";
    let two = "pub mod One\npub mod Two\npub from P.Two use *\n";
    let shut = "pub mod One\nmod Two\npub from P.One use *\n";
    let lone = "pub mod One\npub from P.One use *\n";
    let proved = "from T use N, zero\n\npub a : N\na = zero\n";
    let holed = "from T use N\n\npub a : N\na = ?\n";
    let texts = [
        (
            "T",
            "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n",
        ),
        ("P", one),
        ("P.One", proved),
        ("P.Two", holed),
        ("Reader", "from T use N\n\npub r : N\nr = P.a\n"),
        (
            "Inside",
            "from T use N\nfrom P.Two use a\n\npub i : N\ni = a\n",
        ),
    ];
    let every = texts.map(|(name, _)| name);
    for layout in LAYOUTS {
        let mut w = world("mod-lines", layout, &texts);
        w.run_under(&every, allow_holes);
        for (step, parent) in [one, two, one, shut, two, lone, two, shut, one]
            .into_iter()
            .enumerate()
        {
            w.set("P", parent);
            // (a child that is not declared is no module of the tree: it is not asked for)
            let roots: Vec<&str> = (every.into_iter())
                .filter(|name| parent != lone || !["P.Two", "Inside"].contains(name))
                .collect();
            for run in 1..=3 {
                let c = w.run_under(&roots, allow_holes);
                let rests: Vec<&String> = (row(&c, "Reader", "r").into_iter())
                    .flat_map(|d| &d.depends_on_holes)
                    .collect();
                let wanted: &[&str] = if parent == two { &["P.Two.a"] } else { &[] };
                assert_eq!(rests, wanted, "{layout:?}, step {step}, run {run}");
                if run == 3 && parent != shut {
                    let said = told(&c);
                    assert!(
                        said.len() == roots.len() && said.iter().all(|(_, how)| *how == Stands),
                        "{layout:?}, step {step}: {said:?}"
                    );
                }
            }
        }
    }
}

/// OTHER SETS OF ROOTS. A row speaks only of what its module reaches, so a line that one set of roots has made is good for another. Every set of the five modules but the empty one, one after another,
/// with an edit now and then: each run says what a fresh run over those roots says. A module with a hole that is no root is visited, as every module that is no root is, and told.
#[test]
fn every_set_of_roots_says_what_a_fresh_run_over_it_says() {
    let texts = [("H", H), ("U", U), ("W", W), ("G", HOLED_ABOVE), ("D", D)];
    let every = texts.map(|(name, _)| name);
    for layout in LAYOUTS {
        let mut w = world("sets", layout, &texts);
        for mask in 1..1usize << every.len() {
            let roots: Vec<&str> = (0..every.len())
                .filter(|k| mask & (1 << k) != 0)
                .map(|k| every[k])
                .collect();
            if mask % 5 == 0 {
                w.set(
                    "H",
                    &if mask % 2 == 0 {
                        commented(H)
                    } else {
                        H.to_string()
                    },
                );
            }
            let under: Under = if mask % 7 == 3 { plainly } else { allow_holes };
            let c = w.run_under(&roots, under);
            if w.allows_holes(under) && c.module("H").is_some() {
                assert!(
                    assumed(&c).contains(&"H.f".to_string()),
                    "{layout:?}, {roots:?}"
                );
            }
        }
    }
}

/// A HOLE IN A DEPENDENCY, for a check of a whole library and for one of a whole project, over files on disk. For the library's check the modules of the library that it depends on are no roots: the one
/// with the hole is visited in every run, loaded, and told; what rests on it in the library itself stands, with its row, which names the hole by its whole name. For the project's check, which is
/// what `antt check DIR` asks for, every module of every library is a root, and all stand. After a comment in the module with the hole, what reaches it holds.
#[test]
fn a_whole_library_and_a_whole_project_stand_over_a_hole_in_a_dependency() {
    let rests = "from base.H use N, f\n\npub x : N\nx = f\n";
    let beside = "from base.H use N, good\n\npub w : N\nw = good\n";
    for layout in LAYOUTS {
        for whole_project in [false, true] {
            let at = format!("{layout:?}, the whole project: {whole_project}");
            let mut w = World::disk(
                &format!("holes-dependency-{layout:?}-{whole_project}"),
                "antt-project.json",
                "app",
                &[
                    (
                        "antt-project.json",
                        r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#,
                    ),
                    ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
                    ("base/Lib.antt", "pub mod H\n"),
                    ("base/H.antt", H),
                    ("app/Lib.antt", "pub mod U\npub mod W\npub mod D\n"),
                    ("app/U.antt", rests),
                    ("app/W.antt", beside),
                    ("app/D.antt", D),
                ],
            )
            .laid_out(layout);
            let Texts::Disk(project, library) = w.texts.clone() else {
                unreachable!()
            };
            w.texts = match whole_project {
                true => Texts::Project(project),
                false => Texts::Library(project, library),
            };
            let held = |w: &World, run: &str| {
                let c = w.run_under(&[], allow_holes);
                assert_eq!(assumed(&c), ["base.H.f"], "{at}, {run}");
                let [x] = row(&c, "app.U", "x")[..] else {
                    panic!("{at}, {run}: one row of `x`")
                };
                assert_eq!(x.depends_on_holes, ["base.H.f"], "{at}, {run}");
                told(&c)
            };
            let made = held(&w, "from nothing");
            assert!(made.iter().all(|(_, how)| *how == Made), "{at}: {made:?}");
            for edited in [false, true] {
                if edited {
                    w.set("base/H.antt", &commented(H));
                    let said = held(&w, "after a comment");
                    assert_eq!(of(&said, "app.D"), Stands, "{at}: {said:?}");
                    assert!(stands(of(&said, "app.U")), "{at}: {said:?}");
                }
                for run in ["the next run", "the run after it"] {
                    let said = held(&w, run);
                    for (name, how) in &said {
                        let a_root = whole_project || name.starts_with("app");
                        assert!(
                            if a_root { *how == Stands } else { kept(*how) },
                            "{at}, {run}: {said:?}"
                        );
                    }
                }
            }
        }
    }
}
