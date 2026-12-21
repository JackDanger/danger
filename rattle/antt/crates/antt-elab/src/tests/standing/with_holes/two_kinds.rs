// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs with the flag and runs without it over one directory, by turns and at one time.

use super::*;

// ------------------------------------------------------------------------------------------------ runs of two kinds over one directory

/// Two definitions with one value, and a third that is the one or the other.
fn picks(which: &str, more: &str) -> String {
    format!(
        "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nabbrev pub aa : N\naa = zero\n\nabbrev pub bb : N\nbb = zero\n\nabbrev pub good : N\ngood = {which}\n{more}"
    )
}
/// Its proof goes through the body of `good`, and so through that of `aa` or of `bb`: its checked file has other reads for the one than for the other, and the same length.
const READS_A_BODY: &str = "from H use N, zero, good\n\npub p : Id N good zero\np = refl\n";

/// A PLAIN RUN DOES NOT STAND OVER A FILE THAT A RUN UNDER THE FLAG WROTE. One directory. `U` reads a body of `H`. A plain run. Then that body is changed and a hole is dug elsewhere in `H`, and a
/// run under the flag makes `U` again: its file has the same length and other reads. The edit is undone. `U` is again what its plain line said, and a file of the right length lies at its place;
/// but its checksum is not the line's. So `U` is visited, and its own file comes back. And the other way about: a plain run between two runs under the flag.
#[test]
fn a_root_does_not_stand_over_a_file_that_a_run_of_the_other_kind_wrote() {
    for (test, first, between, dug) in [
        (
            "plain-flag-plain",
            plainly as Under,
            allow_holes as Under,
            "\npub other : N\nother = ?\n",
        ),
        (
            "flag-plain-flag",
            allow_holes as Under,
            plainly as Under,
            "",
        ),
    ] {
        let was = picks("aa", "");
        let mut w = world(test, OneDirectory, &[("H", &was), ("U", READS_A_BODY)]);
        let roots = ["H", "U"];
        w.settle_under(&roots, first);
        let file = |w: &World| std::fs::read(w.cache(WITH).path_of("U")).expect("its checked file");
        let judged = file(&w);
        w.set("H", &picks("bb", dug));
        let c = w.run_under(&roots, between);
        assert!(
            c.module("U").expect("reported").file_written,
            "PREMISE, {test}"
        );
        assert!(
            file(&w) != judged && file(&w).len() == judged.len(),
            "PREMISE, {test}: another file of the same length, {} and {} bytes",
            file(&w).len(),
            judged.len()
        );
        w.set("H", &was);
        let said = told(&w.run_under(&roots, first));
        assert!(!stands(of(&said, "U")), "{test}: {said:?}");
        assert!(file(&w) == judged, "{test}: {said:?}");
        w.settle_under(&roots, first);
    }
}

/// The same IN TWO FOLDERS, where no run under the flag may touch the plain record, which lies below. The plain runs leave `U`'s file and its line in their folder. A body is changed and a hole is dug: the run
/// under the flag makes `U` again, and puts its file, of the same length and with other reads, into its own folder. The edit is undone. `U`'s plain line holds again; but the file that this run
/// would meet first is the one in its own folder, of which that line says nothing. So `U` does not stand by it: it is visited, as on the road without the records.
#[test]
fn in_two_folders_a_root_does_not_stand_by_a_line_from_below_over_a_file_of_the_flags_own_folder() {
    let was = picks("aa", "");
    let mut w = world(
        "stale-above",
        TwoFolders,
        &[("H", &was), ("U", READS_A_BODY)],
    );
    let roots = ["H", "U"];
    w.settle(&roots);
    assert_eq!(flagged(&w, &roots), all(&roots, Stands));
    let judged = std::fs::read(w.cache(WITH).path_of("U")).expect("its checked file");
    w.set("H", &picks("bb", "\npub other : N\nother = ?\n"));
    w.run_under(&roots, allow_holes);
    let above = std::fs::read(w.cache_of_the_flag(WITH).path_of("U")).expect("PREMISE: a file");
    assert!(
        above != judged && above.len() == judged.len(),
        "PREMISE: another file of the same length, {} and {} bytes",
        above.len(),
        judged.len()
    );
    w.set("H", &was);
    let said = flagged(&w, &roots);
    assert!(!stands(of(&said, "U")), "{said:?}");
    w.settle_under(&roots, allow_holes);
}

/// IN TWO FOLDERS A ROOT WHOSE OWN CHECKED FILE IS GONE IS VISITED, as in one directory ([`super::a_root_whose_checked_file_is_gone_is_visited_and_the_file_comes_back`]), also where an older file of the module
/// lies below. The plain run leaves `D`'s file in its folder. A comment in `D`: the run under the flag makes `D` again, and puts its file into its own folder. It has the length of the older one: a
/// comment moves hashes, and no length. Then that file is taken away, and the flag's record stays. The line speaks of the file that is gone, and not of the one below, which is another text's: so
/// `D` does not stand over that one. It is visited, and its file comes back.
#[test]
fn in_two_folders_a_root_whose_own_file_is_gone_does_not_stand_over_a_file_below() {
    let mut w = world("gone-above", TwoFolders, &FOUR_TEXTS);
    w.settle(&FOUR);
    w.set("D", &commented(D));
    w.settle_under(&FOUR, allow_holes);
    let (above, below) = (
        w.cache_of_the_flag(WITH).path_of("D"),
        w.cache(WITH).path_of("D"),
    );
    let [made, older] = [&above, &below].map(|at| std::fs::read(at).expect("PREMISE: a file"));
    assert!(
        made != older && made.len() == older.len(),
        "PREMISE: two files of one length, {} and {} bytes",
        made.len(),
        older.len()
    );
    for road in [WITH, WITHOUT] {
        std::fs::remove_file(w.cache_of_the_flag(road).path_of("D")).expect("it lay there");
    }
    let said = flagged(&w, &FOUR);
    assert!(!stands(of(&said, "D")), "{said:?}");
    assert!(
        std::fs::read(&above).is_ok_and(|now| now == made),
        "the file has come back"
    );
    w.settle_under(&FOUR, allow_holes);
}

/// The flag's record has a line for `A`, over its file in the plain folder below. A plain run puts the file of another text there, of the same length, and the edit is undone.
#[test]
fn in_two_folders_a_root_does_not_stand_over_another_texts_file_below() {
    let mut w = world("exchanged-below", TwoFolders, &FOUR_TEXTS);
    w.settle(&FOUR);
    w.set("B", &commented(B));
    w.settle_under(&FOUR, allow_holes);
    let file = |w: &World| std::fs::read(w.cache(WITH).path_of("A")).expect("its checked file");
    let judged = file(&w);
    w.set("A", &commented(A));
    w.run_under(&FOUR, plainly);
    assert!(
        file(&w) != judged && file(&w).len() == judged.len(),
        "PREMISE: another file of the same length"
    );
    w.set("A", A);
    let c = w.run_under(&FOUR, allow_holes);
    assert_eq!(of(&told(&c), "A"), Made);
    assert!(c.first_attempt.is_none());
}

/// The same with a file of `U`'s own text and head, which has read another body of `H`.
#[test]
fn in_two_folders_a_root_does_not_stand_over_a_file_below_with_other_reads() {
    let was = picks("zero", "");
    let mut w = world(
        "reads-below",
        TwoFolders,
        &[("H", &was), ("U", READS_A_BODY)],
    );
    let roots = ["H", "U"];
    w.settle(&roots);
    std::fs::remove_file(w.record()).expect("it lies there");
    w.run_under(&roots, allow_holes);
    w.set("H", &picks("let n = zero in n", ""));
    w.run_under(&roots, plainly);
    w.set("H", &was);
    assert_eq!(of(&flagged(&w, &roots), "U"), Made);
}

/// A PLAIN RUN GOES BY THE FLAG'S LINES where no hole lies beneath. `D` and what is edited beside the hole stand at once. `W` reaches a hole, and `K` a refused body that stands by its signature:
/// without the flag they lie over files in part, which their lines do not say.
#[test]
fn a_plain_run_goes_by_the_lines_of_the_flag_where_no_hole_is_beneath() {
    let refused = H.replace("f = ?", "f = N");
    let k = W.replace("from H ", "from R ");
    let texts = [("H", H), ("W", W), ("R", &refused), ("K", &k), ("D", D)];
    let roots = texts.map(|(name, _)| name);
    let mut w = world("lent-back", OneDirectory, &texts);
    for text in [D.to_string(), commented(D)] {
        w.set("D", &text);
        w.run_under(&roots, allow_holes);
        let c = w.run_under(&roots, plainly);
        assert!(c.stood.contains(&"D".to_string()));
        assert_eq!(c.stood.len() == 1, text == D, "{:?}", c.stood);
    }
}

// ------------------------------------------------------------------------------------------------ the second place

/// It brings the name with the hole and uses the other: it is admitted whole by both kinds of run, and their files have other reads.
const BRINGS_IT: &str = "from H use N, good, f\n\npub b : N\nb = good\n";
/// It stands above all the others.
const TOP: &str = "from H use N\nfrom U use x\nfrom W use w\nfrom B use b\n\npub t : N\nt = w\n\npub s : N\ns = x\n";
const SIX: [&str; 6] = ["H", "U", "W", "G", "B", "T"];

fn six(test: &str) -> World {
    let texts = [H, U, W, HOLED_ABOVE, BRINGS_IT, TOP];
    let texts: Vec<_> = SIX.into_iter().zip(texts).collect();
    world(test, OneDirectory, &texts)
}

/// The modules that the check made from their texts.
fn made(c: &LibraryChecked) -> Vec<&str> {
    let made = (c.modules.iter()).filter(|m| m.origin.taken_from_its_file().is_none());
    made.map(|m| m.name.as_str()).collect()
}

/// The modules that have a file at their second place.
fn at_second_places(w: &World) -> Vec<&'static str> {
    let there = |name: &&str| w.cache(WITH).second_place_of(name).is_file();
    SIX.into_iter().filter(there).collect()
}

/// After a run under the flag, the first plain run makes what the holes touch and files it at the second places. From then on nothing is visited, whichever kind of run
/// comes, and the files at the first places keep their bytes.
#[test]
fn after_a_run_under_the_flag_a_plain_run_makes_what_holes_touch_once() {
    let w = six("second-once");
    w.run_under(&SIX, allow_holes);
    let first = |w: &World| SIX.map(|name| std::fs::read(w.cache(WITH).path_of(name)).ok());
    let of_the_flag = first(&w);
    let touched = ["H", "U", "G", "B", "T"];
    assert_eq!(made(&w.run_under(&SIX, plainly)), touched);
    assert_eq!(at_second_places(&w), touched);
    for under in [plainly, allow_holes, allow_holes, plainly, allow_holes] {
        assert_eq!(w.run_under(&SIX, under as Under).stood.len(), SIX.len());
        assert!(first(&w) == of_the_flag);
    }
}

/// The plain run is first. The run under the flag keeps the files in part that it replaces, so the next plain run makes only the module whose whole file went.
#[test]
fn a_run_under_the_flag_keeps_the_files_in_part_that_it_replaces() {
    let w = six("second-kept");
    w.run(&SIX);
    w.run_under(&SIX, allow_holes);
    assert_eq!(at_second_places(&w), ["H", "U", "G", "T"]);
    assert_eq!(made(&w.run_under(&SIX, plainly)), ["B"]);
    assert_eq!(w.run_under(&SIX, plainly).stood.len(), SIX.len());
}

/// An edit above the holes: the plain run makes the edited module alone, with the record and (but for the refusals, which only the record keeps) without it.
#[test]
fn above_an_edit_a_plain_run_takes_the_files_at_the_second_places() {
    let mut w = six("second-edit");
    w.run_under(&SIX, allow_holes);
    w.run(&SIX);
    w.set("T", &commented(TOP));
    assert_eq!(made(&w.run_under(&SIX, plainly)), ["T"]);
    let without = w.without_the_record(&SIX, plainly).checked;
    assert_eq!(made(&without), ["H"]);
}

/// The holes are filled: the plain run takes the files that the run under the flag left above them, where they hold.
#[test]
fn once_the_holes_are_filled_a_plain_run_takes_the_files_at_the_first_places() {
    let mut w = six("second-filled");
    w.run_under(&SIX, allow_holes);
    w.run(&SIX);
    w.set("H", &H.replace("f = ?", "f = zero"));
    w.set("G", &HOLED_ABOVE.replace("g = ?", "g = refl"));
    let c = w.run_under(&SIX, plainly);
    assert_eq!(verdict(&c), Verdict::Accepted);
    for name in ["B", "T"] {
        let at = &c.module(name).expect("reported").checked_file_at;
        assert!(!made(&c).contains(&name) && *at == Some(w.cache(WITH).path_of(name)));
    }
    assert!(!at_second_places(&w).contains(&"H"));
}

/// A whole file that rests on no file in part is not taken from a second place, though it holds: a host looks for such a file at the first. Here `B` has one there, gets a hole of its own and
/// loses it again, while the hole beneath it is filled.
#[test]
fn a_whole_file_over_whole_files_is_not_taken_from_a_second_place() {
    let mut w = six("second-whole");
    let roots = ["H", "B"];
    w.run_under(&roots, allow_holes);
    let h = |other: &str| {
        H.replace(
            "f = ?",
            &format!("f = zero\n\npub other : N\nother = {other}"),
        )
    };
    w.set("H", &h("?").replace("pub f", "abbrev pub f"));
    w.run_under(&["H"], allow_holes);
    w.run(&roots);
    assert_eq!(at_second_places(&w), roots, "PREMISE");
    w.set("B", &format!("{BRINGS_IT}\npub c : N\nc = ?\n"));
    w.run_under(&roots, allow_holes);
    w.set("B", BRINGS_IT);
    w.set("H", &h("zero").replace("pub f", "abbrev pub f"));
    assert_eq!(made(&w.run_under(&roots, plainly)), roots);
    assert_eq!(at_second_places(&w), [""; 0]);
}

/// `B` asks for a name that `H` lacks, and each kind of run files the refusal at its own place. Then `H` gets the name. The plain run's file of `B` now states no refusal,
/// and the file at the first place still does. `B` names a path in its text, which the visit reads off the file that it goes by.
#[test]
fn a_plain_run_takes_its_own_file_where_the_first_still_states_a_refusal() {
    let mut w = six("second-refusal");
    let roots = ["H", "B"];
    w.set("B", "from H use N, f, more\n\npub b : N\nb = H.good\n");
    w.run_under(&roots, allow_holes);
    w.run(&roots);
    w.set("H", &format!("{H}\npub more : N\nmore = zero\n"));
    w.run(&roots);
    assert_eq!(at_second_places(&w), ["B"], "PREMISE");
    let without = w.without_the_record(&roots, plainly).checked;
    assert_eq!(made(&without), ["H"]);
}

/// The same where a marker lies at the first place: `H` gets a probe, so that a run under the flag can file neither it nor `B`.
#[test]
fn a_plain_run_takes_its_own_file_where_a_marker_lies_at_the_first() {
    let mut w = six("second-marker");
    let roots = ["H", "B"];
    w.set("B", "from H use N, f\n\npub b : N\nb = H.good\n");
    w.run_under(&roots, allow_holes);
    w.run(&roots);
    w.set("H", &format!("{H}\nmore : N\nmore = {{! zero !}}\n"));
    w.run_under(&roots, allow_holes);
    let first = std::fs::read(w.cache(WITH).path_of("B")).expect("a marker");
    assert!(
        first.starts_with(crate::artifact::SOURCE_ONLY_MARK.as_bytes())
            && at_second_places(&w) == roots,
        "PREMISE"
    );
    assert_eq!(made(&w.run_under(&roots, plainly)), ["H"]);
}

/// Files that a plain run under a higher limit has put at the second places give way to those of a run under a lower one.
#[test]
fn at_a_second_place_a_file_gives_way_to_one_made_under_lower_limits() {
    let w = six("second-limits");
    for under in [allow_holes, more_steps, plainly] {
        w.run_under(&SIX, under as Under);
    }
    assert_eq!(w.run_under(&SIX, plainly).stood.len(), SIX.len());
}

/// A module that a plain run cannot file leaves the files of the runs under the flag as they are, and what stands above it too.
#[test]
fn a_module_with_no_file_at_either_place_leaves_what_stands_above_it() {
    let w = six("second-none");
    w.run_under(&SIX, allow_holes);
    let first = |w: &World| SIX.map(|name| std::fs::read(w.cache(WITH).path_of(name)).ok());
    let of_the_flag = first(&w);
    FAULT.set(Some(crate::session::Fault {
        declaration: "H".to_string(),
        at: crate::session::FaultAt::FileNotReadBack,
    }));
    for _ in 0..2 {
        w.with_the_record(&SIX, plainly);
        assert!(first(&w) == of_the_flag);
    }
    FAULT.set(None);
    let c = w.with_the_record(&SIX, plainly).checked;
    w.held_to_a_fresh_run(&c, &SIX, plainly);
    assert_eq!(
        w.with_the_record(&SIX, plainly).checked.stood.len(),
        SIX.len()
    );
}

/// Both records are settled, and a run for a caller that wants the session comes between an edit and its undoing, with the flag or without it. After the undoing the module is visited by a
/// run of either kind, and its own file comes back.
#[test]
fn no_line_of_either_record_holds_over_what_a_run_that_goes_by_no_record_makes() {
    fn wanted_with_holes(opts: CheckOptions) -> CheckOptions {
        session_wanted(allow_holes(opts))
    }
    for (test, between) in [
        ("wanted", session_wanted as Under),
        ("wanted-holes", wanted_with_holes as Under),
    ] {
        for after in [plainly as Under, allow_holes as Under] {
            let mut w = world(test, OneDirectory, &FOUR_TEXTS);
            // (over a settled record of the one kind a run of the other makes no lines of its own)
            w.settle_under(&FOUR, allow_holes);
            let of_the_flag = std::fs::read(w.record_of_the_flag()).expect("its record");
            std::fs::remove_file(w.record_of_the_flag()).expect("removed");
            w.settle(&FOUR);
            std::fs::write(w.record_of_the_flag(), of_the_flag).expect("written");
            let of_both = [crate::judged::Of::Plain, crate::judged::Of::WithHoles];
            for of in of_both {
                assert!(
                    has_a_line(&w.cache(WITH), of, "D"),
                    "PREMISE, {test}: {of:?}"
                );
            }
            let file = |w: &World| std::fs::read(w.cache(WITH).path_of("D")).expect("its file");
            let judged = file(&w);
            w.set("D", &format!("{D}\npub data W : Type 0 where\n  w : W\n"));
            w.run_under(&FOUR, between);
            assert!(file(&w) != judged, "PREMISE, {test}");
            w.set("D", D);
            let said = told(&w.run_under(&FOUR, after));
            assert!(
                !stands(of(&said, "D")) && file(&w) == judged,
                "{test}: {said:?}"
            );
        }
    }
}

/// A copy of the one record under the name of the other is read as no record: each begins with words of its own. So a plain record that is carried to the flag's place lets nothing stand there, and
/// the other way about. It costs one run of visits.
#[test]
fn a_copy_of_the_one_record_under_the_others_name_is_read_as_none() {
    use crate::judged::{Of, Record};
    for (test, settled, other) in [
        ("plain-as-flag", plainly as Under, allow_holes as Under),
        ("flag-as-plain", allow_holes as Under, plainly as Under),
    ] {
        let w = world(test, OneDirectory, &FOUR_TEXTS);
        w.settle_under(&FOUR, settled);
        let (from, to, read_as) = match w.allows_holes(settled) {
            false => (w.record(), w.record_of_the_flag(), Of::WithHoles),
            true => (w.record_of_the_flag(), w.record(), Of::Plain),
        };
        std::fs::rename(&from, &to).expect("moved");
        assert_eq!(
            Record::read_of(&w.cache(WITH).dir, read_as).names(),
            0,
            "{test}"
        );
        assert_eq!(
            told(&w.run_under(&FOUR, other)),
            all(&FOUR, Unopened),
            "{test}"
        );
        assert_eq!(
            told(&w.run_under(&FOUR, other)),
            all(&FOUR, Stands),
            "{test}"
        );
    }
}

// ------------------------------------------------------------------------------------------------ two runs at once

/// One check of modules held in memory, with nothing held of it: for a check beside which another one runs over the same directory.
fn bare(texts: Texts, dirs: Dirs, roots: &[&str], under: Under) -> LibraryChecked {
    let Texts::Memory(texts) = texts else {
        panic!("the modules are held in memory")
    };
    let roots: Vec<String> = roots.iter().map(|root| root.to_string()).collect();
    antt_terms::with_large_stack(move |stack| {
        let mut resolve = MemoryModules(texts.into_iter().collect());
        check_modules(&roots, &mut resolve, options(&dirs, stack, under))
            .expect("the session opens")
    })
}

/// TWO RUNS AT ONE TIME over one directory, one without the flag and one under it, after each of a row of edits that dig a hole, fill it, and change a comment. Each writes checked files at the same places,
/// in whatever order the threads come to it. Neither panics, and each says what a fresh run says. Whatever they leave, the runs that follow, one at a time, say
/// what fresh runs say too. So also in two folders, where the run without the flag writes into the directory that the other one reads below its own.
#[test]
fn two_runs_at_once_one_of_each_kind_say_what_fresh_runs_say_and_so_do_the_next() {
    let filled = H.replace("f = ?", "f = zero");
    let roots = ["H", "U", "W", "G", "D"];
    for layout in LAYOUTS {
        let texts = [("H", H), ("U", U), ("W", W), ("G", HOLED_ABOVE), ("D", D)];
        let mut w = world("at-once", layout, &texts);
        for round in 0..18 {
            let text = [
                H.to_string(),
                commented(H),
                filled.clone(),
                commented(&filled),
            ];
            w.set("H", &text[round % 4]);
            if round % 5 == 4 {
                w.set(
                    "D",
                    &if round % 2 == 0 {
                        commented(D)
                    } else {
                        D.to_string()
                    },
                );
            }
            let kinds = [plainly as Under, allow_holes as Under];
            let answers = std::thread::scope(|scope| {
                let runs = kinds.map(|under| {
                    let (texts, dirs) = (w.texts.clone(), w.dirs(WITH, under));
                    scope.spawn(move || bare(texts, dirs, &roots, under))
                });
                runs.map(|run| {
                    run.join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
                })
            });
            for (c, under) in answers.iter().zip(kinds) {
                w.held_to_a_fresh_run(c, &roots, under);
            }
            for under in [
                allow_holes as Under,
                plainly as Under,
                allow_holes as Under,
                plainly as Under,
            ] {
                let c = w.with_the_record(&roots, under).checked;
                w.held_to_a_fresh_run(&c, &roots, under);
            }
        }
    }
}
