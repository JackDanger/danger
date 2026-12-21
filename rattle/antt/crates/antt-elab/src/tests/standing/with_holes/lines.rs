// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a line of the flag's record keeps, and the order of the reports of roots that stand.

use super::*;

// ------------------------------------------------------------------------------------------------ what a line keeps

/// An axiom, and an axiom whose type rests on the hole.
const AXIOMS: &str = "from H use N, f\n\naxiom pub ax : N\n\naxiom pub over : Id N f f\n";
/// `both` rests on the hole and on an axiom; `on-ax` on the axiom alone; `clean` on neither.
const RESTS_ON_BOTH: &str = "from H use N, f, good\nfrom Ax use ax\n\npub pick : N → N → N\npick a b = a\n\npub both : N\nboth = pick f ax\n\npub on-ax : N\non-ax = ax\n\npub clean : N\nclean = good\n";

/// THE TWO STRINGS ARE MERGED BY NAME AND PLACE. A declaration with a hole can itself rest on another hole, and so can an axiom. Such a one is on its file's `holes` line, or its `axioms` line,
/// which hold nothing of what it rests on, and also among the rows that rest. Where its module stands it has ONE row, with its status, its goals, and the hole beneath it. And a row that
/// rests on a hole and on an axiom keeps both lists.
#[test]
fn a_standing_row_has_its_goals_and_what_it_rests_on_holes_and_axioms() {
    let texts = [
        ("H", H),
        ("G", HOLED_ABOVE),
        ("Ax", AXIOMS),
        ("R", RESTS_ON_BOTH),
    ];
    let roots = ["H", "G", "Ax", "R"];
    for layout in LAYOUTS {
        let w = world("merge", layout, &texts);
        for run in 1..=4 {
            let at = format!("{layout:?}, run {run}");
            let c = w.run_under(&roots, allow_holes);
            if run > 1 {
                assert_eq!(told(&c), all(&roots, Stands), "{at}");
            }
            let [g] = row(&c, "G", "g")[..] else {
                panic!("{at}: one row of `g`: {:?}", row(&c, "G", "g"))
            };
            assert_eq!(
                (g.status, g.assumed, g.goals.len()),
                (Status::HasHoles, true, 1),
                "{at}"
            );
            assert_eq!(g.depends_on_holes, ["H.f"], "{at}");
            let [over] = row(&c, "Ax", "over")[..] else {
                panic!("{at}: one row of `over`: {:?}", row(&c, "Ax", "over"))
            };
            assert_eq!((over.status, over.assumed), (Status::Axiom, true), "{at}");
            assert_eq!(over.depends_on_holes, ["H.f"], "{at}");
            let [ax] = row(&c, "Ax", "ax")[..] else {
                panic!("{at}: one row of `ax`")
            };
            assert!(ax.depends_on_holes.is_empty(), "{at}");
            let [both] = row(&c, "R", "both")[..] else {
                panic!("{at}: one row of `both`")
            };
            assert_eq!(
                (
                    both.status,
                    &both.depends_on_holes[..],
                    &both.depends_on_axioms[..]
                ),
                (
                    Status::Admitted,
                    &["H.f".to_string()][..],
                    &["Ax.ax".to_string()][..]
                ),
                "{at}"
            );
            assert_eq!(assumed(&c), ["H.f", "G.g", "Ax.ax", "Ax.over"], "{at}");
            assert_eq!(axioms(&c), ["Ax.ax", "Ax.over"], "{at}");
        }
    }
}

/// THE FLAG'S RECORD IS A FUNCTION OF WHAT WAS CHECKED, like every other file of the cache: whichever road made a line, it says the same. Here the lines are made by a run that elaborates the modules;
/// by a run that finds their files and no record, and loads them for their holes; in several runs; and with the roots in another order. (A run that elaborates a module has a row for each of its
/// declarations, and one that loads it only for those under which a hole stands: a line keeps what both have.)
#[test]
fn the_bytes_of_the_flags_record_are_a_function_of_what_was_checked() {
    let texts = [
        ("H", H),
        ("G", HOLED_ABOVE),
        ("Ax", AXIOMS),
        ("R", RESTS_ON_BOTH),
    ];
    let every: &[&str] = &["H", "G", "Ax", "R"];
    for layout in LAYOUTS {
        let record = |test: &str, forgets: bool, runs: &[&[&str]]| {
            let w = world(test, layout, &texts);
            for roots in runs {
                if forgets {
                    let _ = std::fs::remove_file(w.record_of_the_flag());
                }
                w.with_the_record(roots, allow_holes);
            }
            std::fs::read(w.record_of_the_flag()).expect("the record")
        };
        let first = record("bytes-1", false, &[every]);
        assert!(
            record("bytes-2", false, &[every, every, every]) == first,
            "{layout:?}: runs in which all stand"
        );
        assert!(
            record("bytes-3", true, &[every, every]) == first,
            "{layout:?}: made by a run that loads the modules"
        );
        assert!(
            record("bytes-4", false, &[&["R", "Ax", "G", "H"]]) == first,
            "{layout:?}: another order of the roots"
        );
        assert!(
            record("bytes-5", false, &[&["H"], &["Ax"], &["R", "G"]]) == first,
            "{layout:?}: in several runs"
        );
    }
}

/// What a line keeps of what the declarations rest on is read back as it was written; and a string that is not in this build's form, or whose places are no places of the module's text, is
/// refused, so that its root is visited.
#[test]
fn what_the_declarations_rest_on_is_read_back_as_it_was_written() {
    use crate::incr::reuse::{decode_resting, encode_resting};
    let texts = [("H", H), ("Ax", AXIOMS), ("R", RESTS_ON_BOTH)];
    let w = world("resting", OneDirectory, &texts);
    let c = w.run_under(&["H", "Ax", "R"], allow_holes);
    let r = c.module("R").expect("reported");
    let line = encode_resting(&r.decls);
    let back = decode_resting(&line, &r.src, 0).expect("it is read");
    let [both] = &back[..] else {
        panic!("one row rests on a hole: {back:?}")
    };
    let [row] = row(&c, "R", "both")[..] else {
        panic!("one row")
    };
    assert_eq!(
        (&both.name, both.kind, both.span),
        (&row.name, row.kind, row.span)
    );
    assert_eq!(
        (&both.on_holes, &both.on_axioms),
        (&row.depends_on_holes, &row.depends_on_axioms)
    );
    assert_eq!(
        (&both.on_holes[..], &both.on_axioms[..]),
        (&["H.f".to_string()][..], &["Ax.ax".to_string()][..])
    );
    // (nothing rests: an empty string, and not a list)
    assert_eq!(
        encode_resting(&c.module("H").expect("reported").decls[..1]),
        ""
    );
    assert_eq!(decode_resting("", &r.src, 0), Some(Vec::new()));
    for (what, bad) in [
        ("no list", "{}".to_string()),
        ("a row that is no list", "[1]".to_string()),
        ("a row that is short", r#"[["both"]]"#.to_string()),
        (
            "a kind that there is none of",
            line.replace("definition", "nothing"),
        ),
        (
            "a list of names that is none",
            line.replace(r#"["H.f"]"#, "7"),
        ),
        ("cut", line[..line.len() - 1].to_string()),
    ] {
        assert!(bad != line, "PREMISE: {what}: {line}");
        assert_eq!(decode_resting(&bad, &r.src, 0), None, "{what}: {bad}");
    }
    assert_eq!(
        decode_resting(&line, "", 0),
        None,
        "a place past the end of the text"
    );
}

/// A module that states a hole and nothing else, and that nothing reads: it stands, with its row and its goal.
#[test]
fn a_module_that_states_a_hole_and_nothing_else_stands_with_its_goal() {
    for layout in LAYOUTS {
        let w = world("alone", layout, &[("Only", "pub h : Type 1\nh = ?\n")]);
        for run in 1..=3 {
            let c = w.run_under(&["Only"], allow_holes);
            assert_eq!(of(&told(&c), "Only"), if run == 1 { Made } else { Stands });
            let [h] = row(&c, "Only", "h")[..] else {
                panic!("one row")
            };
            assert_eq!(
                (h.status, h.assumed, h.goals.len()),
                (Status::HasHoles, true, 1)
            );
        }
    }
}

/// Changes the first byte of the last stretch `list` in the flag's record to `(`, and makes the record's sum anew: the record is read, and that one string of one line is no list.
fn spoil(w: &World, list: &[u8]) {
    let mut bytes = std::fs::read(w.record_of_the_flag()).expect("the record");
    let body = bytes.len() - 8;
    let at = (bytes[..body].windows(list.len()).rposition(|at| at == list)).expect("the list");
    bytes[at] = b'(';
    let sum = crate::judged::sum(&bytes[..body]);
    bytes[body..].copy_from_slice(&sum.to_le_bytes());
    std::fs::write(w.record_of_the_flag(), bytes).expect("written");
}

/// What a line says is read before the loop, and A ROOT WHOSE LINE CANNOT BE READ IS VISITED: it does not stand with less to say. So for the two strings that only a line of the flag's record has: the
/// declarations with holes, and what the declarations rest on. The run that visits the module tells of the hole as ever, and makes the line anew.
#[test]
fn a_root_whose_holes_or_whose_resting_rows_cannot_be_read_from_its_line_is_visited() {
    for layout in LAYOUTS {
        // (`U`, once it is visited, brings the module that it imports into the loop, where that is judged as ever)
        for (what, list, visited) in [
            ("the holes", &br#"[{""#[..], &["H"][..]),
            ("what rests", &br#"[["x","#[..], &["H", "U"][..]),
        ] {
            let w = world("unreadable", layout, &[("H", H), ("U", U), ("W", W)]);
            w.settle_under(&THREE, allow_holes);
            spoil(&w, list);
            let c = w.with_the_record(&THREE, allow_holes).checked;
            for name in THREE {
                let how = of(&told(&c), name);
                assert!(
                    if visited.contains(&name) {
                        kept(how)
                    } else {
                        stands(how)
                    },
                    "{layout:?}, {what}: {:?}",
                    told(&c)
                );
            }
            w.held_to_a_fresh_run(&c, &THREE, allow_holes);
            let c = w.with_the_record(&THREE, allow_holes).checked;
            assert_eq!(told(&c), all(&THREE, Stands), "{layout:?}, {what}");
            w.held_to_a_fresh_run(&c, &THREE, allow_holes);
        }
    }
}

// ------------------------------------------------------------------------------------------------ the order of the reports

/// THE ORDER OF THE REPORTS where roots stand by two records and others are visited: it is that of a run with no cache, whatever the order in which the roots are named. `S`, `P`, `Q` and `Y` are
/// admitted whole by the runs without the flag, and nothing that a run under the flag has visited reaches them: they stand under it by their plain lines. `H`, `U`, `X` and `V` state a hole or
/// rest on one, and stand by the flag's. Then `V` and `Y` are edited, and are visited: `V` brings `U`, and `Y` brings `P`, and what those reach, into the loop. `Q` still stands by the one record
/// and `X` by the other.
#[test]
fn the_reports_of_roots_that_stand_by_two_records_have_the_order_of_a_run_with_no_cache() {
    use crate::judged::Of;
    let s = "pub data M : Type 0 where\n  m : M\n";
    let p = "from S use M, m\n\npub p : M\np = m\n";
    let q = "from S use M\nfrom P use p\n\npub q : M\nq = p\n";
    let y = "from S use M\nfrom P use p\n\npub y : M\ny = p\n";
    let t = "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n";
    let h = "from T use N\n\npub f : N\nf = ?\n";
    let u = "from T use N\nfrom H use f\n\npub x : N\nx = f\n";
    let x = "from T use N\nfrom U use x\n\npub xx : N\nxx = x\n";
    let v = "from T use N\nfrom U use x\n\npub v : N\nv = x\n";
    let texts = [
        ("Q", q),
        ("T", t),
        ("X", x),
        ("P", p),
        ("H", h),
        ("Y", y),
        ("S", s),
        ("U", u),
        ("V", v),
    ];
    let every = texts.map(|(name, _)| name);
    let names =
        |c: &LibraryChecked| -> Vec<String> { c.modules.iter().map(|m| m.name.clone()).collect() };
    for layout in LAYOUTS {
        for turn in 0..2 * every.len() {
            let mut roots = every.to_vec();
            roots.rotate_left(turn / 2);
            if turn % 2 == 1 {
                roots.reverse();
            }
            // (A world for each order: a module that the loop has once come to under the flag has a line in the flag's record from then on.)
            let mut w = world(&format!("order-{turn}"), layout, &texts);
            w.run(&every);
            w.run(&every);
            w.settle_under(&every, allow_holes);
            let (plain, of_the_flag) = (w.cache(WITH), w.cache_of_the_flag(WITH));
            for name in ["S", "P", "Q", "Y"] {
                // (in one directory the flag's record has taken a copy)
                crate::judged::forget(&of_the_flag.dir, Of::WithHoles, name);
                assert!(
                    has_a_line(&plain, Of::Plain, name)
                        && !has_a_line(&of_the_flag, Of::WithHoles, name),
                    "PREMISE, {layout:?}: {name} stands by its plain line"
                );
            }
            for name in ["H", "U", "X", "V"] {
                assert!(
                    has_a_line(&of_the_flag, Of::WithHoles, name),
                    "PREMISE, {layout:?}: {name} stands by a line of the flag's record"
                );
            }
            // all standing; then with two of them edited
            for edited in [false, true] {
                if edited {
                    w.set("V", &commented(v));
                    w.set("Y", &commented(y));
                }
                let c = w.run_under(&roots, allow_holes);
                let said = told(&c);
                let at = format!("{layout:?}, {roots:?}, edited: {edited}: {said:?}");
                assert_eq!(names(&c), names(&w.fresh(&roots, allow_holes)), "{at}");
                for (name, how) in &said {
                    let out_of_reach = ["Q", "X"].contains(&name.as_str());
                    assert_eq!(stands(*how), !edited || out_of_reach, "{at}");
                }
            }
        }
    }
}
