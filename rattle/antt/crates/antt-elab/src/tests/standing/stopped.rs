// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A root that was stopped before its first declaration stands stopped, while nothing that its check went by has moved.

use super::*;

/// Two runs of `roots`; of the second, the stopped modules that were not visited.
fn stops_kept(w: &World, roots: &[&str], under: Under) -> Vec<String> {
    w.run_under(roots, under);
    let c = w.run_under(roots, under);
    let kept = |m: &&ModuleReport| m.stopped.is_some() && c.stood.contains(&m.name);
    c.modules
        .iter()
        .filter(kept)
        .map(|m| m.name.clone())
        .collect()
}

#[test]
fn a_stop_is_kept_until_its_cause_moves() {
    let more = format!("{A}\nabbrev pub gone : N\ngone = z\n");
    let stories: [(&str, String, (&str, &str)); 5] = [
        ("name", format!("pub from A use gone\n{B}"), ("A", &more)),
        ("module", format!("from Gone use U\n{B}"), ("Gone", D)),
        ("below", format!("from K.In use U\n{B}"), ("K.In", D)),
        ("child", format!("mod In\n{B}"), ("B.In", D)),
        ("parse", format!("{B}\nq : (\n"), ("B", B)),
    ];
    for under in [plainly as Under, allow_holes] {
        for (story, broken, (mended, by)) in &stories {
            let mut w = four(&format!("stop-{story}"));
            w.set("K.Other", D);
            w.settle(&FOUR);
            w.set("B", broken);
            assert_eq!(stops_kept(&w, &FOUR, under), ["B", "C"], "{story}");
            assert_eq!(w.run_under(&FOUR, under).sources_parsed, 0, "{story}");
            // (a run that keeps no record, and writes no file)
            w.run_under(&FOUR, session_wanted);
            assert_eq!(w.run_under(&FOUR, under).stood, FOUR, "{story}");
            // (an edit beside them, and one above)
            w.set("D", &format!("{D}-- a comment\n"));
            assert_eq!(w.run_under(&FOUR, under).stood, ["A", "B", "C"], "{story}");
            w.set("C", &format!("{C}-- a comment\n"));
            assert_eq!(w.run_under(&FOUR, under).stood, ["D"], "{story}");
            w.set(mended, by);
            assert!(w.run_under(&FOUR, under).accepted(), "{story}");
        }
    }
}

/// A name that the check goes past stops nothing, and its refusal goes when the module offers the name.
#[test]
fn a_refused_name_of_a_use_line_is_refused_until_its_module_offers_it() {
    for under in [plainly as Under, allow_holes] {
        let mut w = four("past-a-name");
        w.settle(&FOUR);
        w.set("B", &B.replace("N, x", "N, x, gone"));
        for _ in 0..2 {
            assert!(!w.run_under(&FOUR, under).accepted());
        }
        w.set("A", &format!("{A}\nabbrev gone : N\ngone = z\n"));
        assert!(!w.run_under(&FOUR, under).accepted());
        w.set("A", &format!("{A}\nabbrev pub gone : N\ngone = z\n"));
        assert!(w.run_under(&FOUR, under).accepted());
        w.set("A", A);
        assert!(!w.run_under(&FOUR, under).accepted());
    }
}

#[test]
fn a_stop_at_a_path_through_files_is_kept_until_the_path_leads_somewhere() {
    let (alone, over_q) = (r#"{"name":"p"}"#, r#"{"name":"p","mounts":{"q":"q"}}"#);
    let c = "pub c : Type 1\nc = Type 0\n";
    let stories = [
        (
            "private",
            "p.M.Shut",
            ("src/M.antt", "pub mod C\npub mod Shut\n"),
        ),
        (
            "no-line",
            "p.M.Loose",
            ("src/M.antt", "pub mod C\npub mod Loose\n"),
        ),
        ("no-file", "p.Late", ("src/Late.antt", c)),
        ("no-dependency", "q.C", ("antt-project.json", over_q)),
        (
            "by-a-row",
            "p.Face.It.Shut",
            ("src/Face.antt", "pub use p.Open as It\n"),
        ),
    ];
    for (story, path, (mended, by)) in stories {
        let user = format!("from {path} use c\n\npub n : Type 1\nn = c\n");
        let laid = [
            ("antt-project.json", alone),
            ("q/antt-project.json", r#"{"name":"q","src":"."}"#),
            ("q/Lib.antt", "pub mod C\n"),
            ("q/C.antt", c),
            (
                "src/Lib.antt",
                "pub mod M\npub mod N\npub mod Late\npub mod Face\npub mod Open\n",
            ),
            ("src/M.antt", "pub mod C\nmod Shut\n"),
            ("src/M/C.antt", c),
            ("src/M/Shut.antt", c),
            ("src/M/Loose.antt", c),
            ("src/Face.antt", "pub use p.M as It\n"),
            ("src/Open.antt", "pub mod Shut\n"),
            ("src/Open/Shut.antt", c),
            ("src/N.antt", &user),
        ];
        let mut w = World::disk(&format!("stop-{story}"), "antt-project.json", "p", &laid);
        // (a module that its parent's `mod` lines do not declare is gone past: the file is refused, not stopped)
        let stopped: &[&str] = if story == "no-line" { &[] } else { &["p.N"] };
        assert_eq!(
            stops_kept(&w, &["p.M.C", "p.N"], plainly),
            stopped,
            "{story}"
        );
        let again = w.run_under(&["p.M.C", "p.N"], plainly);
        assert!(!again.accepted() && again.stood.contains(&"p.N".to_string()));
        w.set(mended, by);
        assert!(
            w.run_under(&["p.M.C", "p.N"], plainly).accepted(),
            "{story}"
        );
    }
}

/// A `use` of a child that the host does not give is refused without stopping the file. The refusal goes when the child is given, though no text or mark changed.
#[test]
fn a_module_that_a_host_does_not_give_is_refused_until_it_is_given() {
    for (user, line, name) in [
        ("T", "from G.Text.In use U", "U"),
        ("G.Text.Beside", "use G.Text.In as M", "M.U"),
    ] {
        let text = format!("{line}\n\npub t : Type 1\nt = Type 0\n\npub v : Type 0\nv = {name}\n");
        let over = format!("from {user} use t\n\npub o : Type 1\no = t\n");
        let on_v = format!("from {user} use v\n\npub o : Type 0\no = v\n");
        let texts = [
            ("G.Text", ""),
            ("G.Text.Beside", ""),
            ITS_TEXTS[1],
            (user, &*text),
            ("Over", &*over),
            ("OnV", &*on_v),
        ];
        for roots in [&["Over"][..], &[user, "Over", "OnV"]] {
            for under in [plainly as Under, allow_holes] {
                let plugin = Given {
                    beside: true,
                    ..Given::new("a plug-in whose child comes and goes", true)
                };
                let mut w = World::plugged("not-given", &texts, plugin);
                for gives in [false, true, false] {
                    let Texts::Plugged(_, plugin) = &mut w.texts else {
                        unreachable!("it was made so")
                    };
                    plugin.leaves_out = if gives { &[] } else { &["G.Text.In"] };
                    let c = w.run_under(roots, under);
                    assert_eq!(c.accepted(), gives, "{line}");
                    assert!(c.modules.iter().all(|m| m.stopped.is_none()), "{line}");
                    assert_eq!(w.run_under(roots, under).accepted(), gives, "{line}");
                    assert_eq!(w.run_under(roots, under).stood, roots, "{line}");
                }
            }
        }
    }
}

/// Not kept: a stop on a cycle, whose cause lies beyond the path; and one of a module that is no root. Nor does a module that was not stopped stand over a stop.
#[test]
fn what_is_not_kept() {
    let mut w = four("stop-cycle");
    w.set("A", &format!("from C use p\n{A}"));
    assert!(stops_kept(&w, &FOUR, plainly).is_empty());
    w.set("A", A);
    w.set("B", "pub from A use gone\n");
    assert!(stops_kept(&w, &["C"], plainly).is_empty());
    w.set("C", "from A use N\n\npub c : N\nc = B.y\n");
    assert!(stops_kept(&w, &FOUR, plainly).is_empty());
}

/// The line speaks of the files as the check met them, though the missing one comes before the run is over.
#[test]
fn a_file_that_comes_while_the_run_is_on_is_seen_by_the_next() {
    let c = "pub c : Type 1\nc = Type 0\n";
    for (user, late) in [
        ("mod K\n", "src/N/K.antt"),
        ("use p.Late as L\n", "src/Late.antt"),
    ] {
        let laid = [
            ("antt-project.json", r#"{"name":"p"}"#),
            ("src/Lib.antt", "pub mod N\npub mod Late\npub mod K\n"),
            ("src/K.antt", c),
            ("src/N/note", ""),
            ("src/N.antt", &format!("{user}\n{c}")),
        ];
        let w = World::disk("stop-late", "antt-project.json", "p", &laid);
        MEDDLE.set(Some(("p.N", w.at(late), c.as_bytes().to_vec())));
        let accepted = || {
            w.with_the_record(&["p.K", "p.N"], plainly)
                .checked
                .accepted()
        };
        assert_eq!([accepted(), accepted()], [false, true], "{user}");
    }
}
