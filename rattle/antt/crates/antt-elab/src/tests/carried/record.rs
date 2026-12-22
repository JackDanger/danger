// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A check over parts goes by the record of what was judged.

use super::*;

type Library = Vec<(&'static str, String)>;

/// `Aa` with `t`, a lemma on it, an axiom and a refusal; and the step `own` over it, which passes them on.
fn lower(room: &Room, own: &'static str, t: &str) -> Library {
    let a = format!(
        "{HEAD}abbrev pub t : N\nt = {t}\n\npub is : Path N t ({t})\nis = λ _. t\n\naxiom pub given : N\n\npub ill : N\nill = N\n"
    );
    let aa = vec![("Aa.Top", a)];
    step(room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let top: &'static str = format!("{own}.Top").leak();
    let b = "pub from Aa.Top use N, z, s, Path, t, is, given, ill\n";
    let b = vec![(top, b.to_string())];
    let made = step(
        room,
        own,
        &[top],
        vec![("Aa", aa), (own, b.clone())],
        &["Aa"],
    );
    assert!(matches!(made.carried, Some(Ok(_))), "{}", brief(&made));
    b
}

/// A check of `Cc` that carries nothing: whether `Cc.Top` stood. It says what a check from an empty directory says.
fn stands(room: &Room, text: &str, lower: &[(&'static str, &Library)]) -> bool {
    let run = |own: &'static str| {
        let c = vec![("Cc.Top", text.to_string())];
        let below: Vec<&str> = lower.iter().map(|(library, _)| *library).collect();
        let lower = lower.iter().map(|(library, it)| (*library, (*it).clone()));
        let handed = lower.chain([("Aa", Vec::new()), ("Cc", c)]).collect();
        step_as(room, own, &["Cc.Top"], handed, &below, false)
    };
    let told = |c: &LibraryChecked| {
        let rows = |m: &crate::session::ModuleReport| -> Vec<String> {
            let said = m
                .decls
                .iter()
                .filter(|d| d.status != crate::session::Status::Admitted);
            said.map(|d| format!("{} {:?} {}", d.name, d.status, d.errors.len()))
                .collect()
        };
        let of = c
            .modules
            .iter()
            .map(|m| (m.name.clone(), m.verdict(), rows(m)));
        let axioms: Vec<String> = c.axioms().iter().map(|it| it.whole_name()).collect();
        format!(
            "{:?} {axioms:?} {:?}",
            of.collect::<Vec<_>>(),
            rested_on(c, "Cc.Top")
        )
    };
    let _ = std::fs::remove_dir_all(room.0.join("Fresh"));
    let (kept, fresh) = (run("Cc"), run("Fresh"));
    assert_eq!(told(&kept), told(&fresh));
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    let top = kept.module("Cc.Top").expect("reported");
    matches!(top.checked_file, Held(StandsAsJudged))
}

#[test]
fn a_root_stands_over_parts_while_nothing_that_is_carried_moves() {
    let uses = "from Bb.Top use N, z, s, Path, t, is, given, ill\n\npub x : N\nx = given\n\n";
    for (flag, more) in [
        (false, "pub p : Path N t z\np = is\n"),
        (false, "pub p : Path N t (s z)\np = λ _. s z\n"),
        (false, "pub p : N\np = ill\n"),
        (true, "pub p : Path N t z\np = ?\n"),
    ] {
        let (room, text) = (Room::new("record-stands"), format!("{uses}{more}"));
        for t in ["z", "s z", "z"] {
            let b = lower(&room, "Bb", t);
            HOLES.set(flag);
            let stood = [(); 2].map(|()| stands(&room, &text, &[("Bb", &b)]));
            HOLES.set(false);
            assert_eq!(stood, [false, true], "{t}: {more}");
        }
    }
}

/// The lower steps run again after a check has made its key, so it reads parts of which the key does not speak. Then they go back: after the check, or before it ends.
#[test]
fn no_line_is_made_over_parts_that_came_after_the_key() {
    let (there, back): (Meanwhile, Meanwhile) =
        (|r| _ = lower(r, "Bb", "s z"), |r| _ = lower(r, "Bb", "z"));
    let text = "from Bb.Top use N, z, s, Path, t\n\npub p : Path N t (s z)\np = λ _. s z\n";
    for at_the_end in [|_: &Room| {}, back] {
        let room = Room::new("record-meanwhile");
        let b = lower(&room, "Bb", "z");
        MEANWHILE.set(Some([there, at_the_end]));
        let c = vec![("Cc.Top", text.to_string())];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let raced = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        assert!(raced.module("Cc.Top").expect("reported").accepted());
        back(&room);
        assert!(!stands(&room, text, &[("Bb", &b)]));
    }
}

/// A lemma that has stood over the old parts would come on trust beside the new ones, and prove `s z` equal to `z`.
#[test]
fn what_stood_is_judged_again_over_parts_that_came_after_the_key() {
    let room = Room::new("record-stood");
    let b = lower(&room, "Bb", "z");
    let run = |top: &str| {
        let low = "from Bb.Top use N, z, Path, t\n\npub p : Path N t z\np = λ _. z\n";
        let c = vec![("Cc.Low", low.to_string()), ("Cc.Top", top.to_string())];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let c = step_as(&room, "Cc", &["Cc.Low", "Cc.Top"], handed, &["Bb"], false);
        c.module("Cc.Top").expect("reported").accepted()
    };
    assert!(run("from Bb.Top use N, z\n\npub x : N\nx = z\n"));
    MEANWHILE.set(Some([|r| _ = lower(r, "Bb", "s z"), |_| {}]));
    assert!(!run(
        "from Bb.Top use N, z, s, Path\nfrom Cc.Low use p\n\npub bad : Path N (s z) z\nbad = p\n"
    ));
}

/// The same, where the other output is copied over the folder file by file, and the first is copied back before the check ends.
#[test]
fn what_stood_is_judged_again_over_parts_that_were_laid_in_place() {
    fn lay(room: &Room, state: &str) {
        for (file, bytes) in files(&room.0.join(state)) {
            std::fs::write(room.0.join("Bb").join(file), bytes).expect("written");
        }
    }
    let room = Room::new("record-in-place");
    lower(&room, "Bb", "s z");
    std::fs::rename(room.0.join("Bb"), room.0.join("then")).expect("moved");
    lower(&room, "Bb", "z");
    std::fs::rename(room.0.join("Bb"), room.0.join("first")).expect("moved");
    let b = lower(&room, "Bb", "z");
    let run = |top: &str| {
        let low = "from Bb.Top use N, z, Path, t\n\npub p : Path N t z\np = λ _. z\n";
        let c = vec![("Cc.Low", low.to_string()), ("Cc.Top", top.to_string())];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let c = step_as(&room, "Cc", &["Cc.Low", "Cc.Top"], handed, &["Bb"], false);
        c.module("Cc.Top").expect("reported").accepted()
    };
    assert!(run("from Bb.Top use N, z\n\npub x : N\nx = z\n"));
    MEANWHILE.set(Some([|r| lay(r, "then"), |r| lay(r, "first")]));
    let bad =
        "from Bb.Top use N, z, s, Path\nfrom Cc.Low use p\n\npub bad : Path N (s z) z\nbad = p\n";
    assert_eq!([run(bad), run(bad)], [false, false]);
}

/// `Aa` with `t` in a module of its own; and the step `Bb`, with a statement `Q` about `t` and a lemma `u` that holds only where `t` is `s z`.
fn lower_with_a_statement(room: &Room, t: &str) -> Library {
    let c = format!("from Aa.Base use N, z, s\n\nabbrev pub t : N\nt = {t}\n");
    let aa = vec![("Aa.Base", HEAD.to_string()), ("Aa.C", c)];
    step(room, "Aa", &["Aa.C"], vec![("Aa", aa.clone())], &[]);
    let q = "from Aa.Base use N, z, Path\nfrom Aa.C use t\n\nunfoldable pub Q : Type 0\nQ = Path N t z\n";
    let u = "from Aa.Base use N, z, s, Path\nfrom Bb.Q use Q\n\npub u : Q → Path N (s z) z\nunfolding Q\nu q = q\n";
    let x = "pub from Aa.Base use N, z, s, Path\npub from Aa.C use t\n";
    let b = [("Bb.Q", q), ("Bb.U", u), ("Bb.X", x)];
    let b = Vec::from_iter(b.map(|(name, text)| (name, text.to_string())));
    let handed = vec![("Aa", aa), ("Bb", b.clone())];
    step(room, "Bb", &["Bb.Q", "Bb.U", "Bb.X"], handed, &["Aa"]);
    b
}

/// The lower steps run again after the old part was read, and before the turn of `Bb.Q`, which no line names. `Cc.Up` is right in both states.
#[test]
fn a_right_text_is_accepted_though_the_lower_steps_run_meanwhile() {
    let room = Room::new("record-raced");
    let b = lower_with_a_statement(&room, "z");
    let run = |roots: &[&str], more: &str| {
        let top = format!("from Bb.X use N, t\n\npub x : N\nx = t\n{more}");
        let up = "from Bb.Q use Q\n\npub R : Type 0\nR = Q\n".to_string();
        let c = vec![("Cc.Top", top), ("Cc.Up", up)];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        step_as(&room, "Cc", roots, handed, &["Bb"], false).accepted()
    };
    assert!(run(&["Cc.Top"], ""));
    MEANWHILE.set(Some([|_| {}, |r| _ = lower_with_a_statement(r, "s z")]));
    assert!(run(&["Cc.Top", "Cc.Up"], "-- edited\n"));
}

/// A copy of another output over the folder is cut off before the part with `t` and the sum. `Cc.Low` stands over the old `t`, and `Bb.U` is read as it was made over the new.
#[test]
fn lists_were_held_together_only_for_the_files_of_that_run() {
    let room = Room::new("record-half-laid");
    lower_with_a_statement(&room, "s z");
    let then = files(&room.0.join("Bb"));
    let b = lower_with_a_statement(&room, "z");
    let run = |more: &str| {
        let low = "from Bb.X use z\nfrom Bb.Q use Q\n\npub p : Q\nunfolding Q\np = λ _. z\n";
        let uses = "from Bb.X use N, z, s, Path\nfrom Bb.U use u\nfrom Cc.Low use p\n\n";
        let top = format!("{uses}pub bad : Path N (s z) z\nbad = u p\n{more}");
        let c = vec![("Cc.Low", low.to_string()), ("Cc.Top", top)];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let c = step_as(&room, "Cc", &["Cc.Low", "Cc.Top"], handed, &["Bb"], false);
        ["Cc.Low", "Cc.Top"].map(|m| c.module(m).expect("reported").accepted())
    };
    assert_eq!(run(""), [true, false]);
    let comes = |file: &Path| !file.ends_with("sum") && !file.ends_with("Aa.C.oantt");
    for (file, bytes) in then.iter().filter(|it| comes(&it.0)) {
        std::fs::write(room.0.join("Bb").join(file), bytes).expect("written");
    }
    assert_eq!(run("-- edited\n"), [false, false]);
}

/// A copy of another output over the folder is cut off before the sum alone. A run under the flag has judged `Cc.Low` over the old part, and a run without it has recorded the new one: the line that is lent from the first run's record spares no read.
#[test]
fn a_lent_line_spares_no_read_of_another_part() {
    let room = Room::new("record-lent-part");
    lower_with_a_statement(&room, "s z");
    let then = files(&room.0.join("Bb"));
    let b = lower_with_a_statement(&room, "z");
    let run = |roots: &[&str]| {
        let beside = "from Bb.X use N, t\n\npub x : N\nx = t\n";
        let low = "from Bb.X use N, z, Path, t\n\npub p : Path N t z\np = λ _. z\n";
        let top =
            "from Bb.X use N, z, s, Path\nfrom Cc.Low use p\n\npub bad : Path N (s z) z\nbad = p\n";
        let c = [("Cc.Beside", beside), ("Cc.Low", low), ("Cc.Top", top)];
        let c = Vec::from_iter(c.map(|(name, text)| (name, text.to_string())));
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        step_as(&room, "Cc", roots, handed, &["Bb"], false).accepted()
    };
    HOLES.set(true);
    assert!(run(&["Cc.Low"]));
    HOLES.set(false);
    for (file, bytes) in then.iter().filter(|it| !it.0.ends_with("sum")) {
        std::fs::write(room.0.join("Bb").join(file), bytes).expect("written");
    }
    assert!(run(&["Cc.Beside"]));
    assert!(!run(&["Cc.Beside", "Cc.Low", "Cc.Top"]));
}

/// A check holds 128 folders open. One that it could not hold has not moved for that.
#[test]
fn a_check_over_many_steps_does_not_start_over() {
    let room = Room::new("record-many");
    let b = lower(&room, "Bb", "z");
    let more = Vec::from_iter((0..130).map(|n| format!("Dd{n}")));
    for step in &more {
        let folder = room.0.join(step).join("carried");
        std::fs::create_dir_all(&folder).expect("a folder");
        std::fs::write(folder.join("sum"), "").expect("written");
    }
    let starts_over = |steps: usize| {
        let c = vec![(
            "Cc.Top",
            "from Bb.Top use N, z\n\npub x : N\nx = z\n".into(),
        )];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let mut below = vec!["Bb"];
        below.extend(more[..steps].iter().map(String::as_str));
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &below, false);
        c.first_attempt.is_some()
    };
    assert_eq!([0, 130, 130].map(starts_over), [false; 3]);
}

/// The lower steps run again after the key is made. The first declaration opens one part and is refused at the next, which has changed. Nothing is loaded after that, and the check starts over.
#[test]
fn nothing_is_loaded_after_a_part_was_refused() {
    fn lower(room: &Room, t: &str) -> Library {
        let c = format!("from Aa.Base use N, z, s\n\nabbrev pub t : N\nt = {t}\n");
        let aa = vec![("Aa.Base", HEAD.to_string()), ("Aa.C", c)];
        step(room, "Aa", &["Aa.C"], vec![("Aa", aa.clone())], &[]);
        let q = "from Aa.Base use N, z, Path\nfrom Aa.C use t\n\nabbrev pub Q : Type 0\nQ = Path N t z\n\nabbrev pub M : Type 0\nM = N\n";
        let b = vec![("Bb.Q", q.to_string())];
        let handed = vec![("Aa", aa), ("Bb", b.clone())];
        step(room, "Bb", &["Bb.Q"], handed, &["Aa"]);
        b
    }
    let room = Room::new("record-refused-part");
    let b = lower(&room, "z");
    let run = |[one, two]: [&str; 2]| {
        let top = format!(
            "from Bb.Q use Q, M\n\npub {one} : Type 0\n{one} = Q\n\npub {two} : Type 0\n{two} = M\n"
        );
        let handed = vec![
            ("Bb", b.clone()),
            ("Aa", Vec::new()),
            ("Cc", vec![("Cc.Top", top)]),
        ];
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        (c.accepted(), c.first_attempt.is_some())
    };
    assert_eq!(run(["a", "b"]), (true, false));
    MEANWHILE.set(Some([|r| _ = lower(r, "s z"), |_| {}]));
    assert_eq!(run(["c", "d"]), (true, true));
}

/// The folder comes after the check has begun, and goes before it ends.
#[test]
fn no_part_is_read_from_a_folder_that_came_late() {
    let room = Room::new("record-late");
    let comes: Meanwhile = |r| {
        SHOWS.set(Some("Aa.Top"));
        STATEMENTS_ALONE.set(true);
        step(
            r,
            "Aa",
            &["Aa.Top"],
            vec![("Aa", vec![("Aa.Top", HEAD.into())])],
            &[],
        );
    };
    let goes: Meanwhile = |r| _ = std::fs::remove_dir_all(r.0.join("Aa/carried"));
    let run = || {
        let c = vec![(
            "Cc.Top",
            "from Aa.Top use N, z\n\npub x : N\nx = z\n".into(),
        )];
        let handed = vec![("Aa", Vec::new()), ("Cc", c)];
        step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false).accepted()
    };
    MEANWHILE.set(Some([comes, goes]));
    assert_eq!([run(), run()], [false; 2]);
    comes(&room);
    assert!(run());
    goes(&room);
    assert!(!run());
}

/// Over parts too, an own module that rests on the same holes as before is not loaded for its rows. It says what a check from an empty directory says.
#[test]
fn what_rests_on_the_same_holes_is_not_loaded_over_parts() {
    let room = Room::new("record-holes");
    let b = lower(&room, "Bb", "z");
    let uses = "from Bb.Top use N, z, t, given\n";
    let mid = format!("{uses}from Cc.Low use h\n\npub m : N\nm = h\n\npub g : N\ng = given\n");
    let steps = [
        ("?", "", "m", false),
        ("?", "\npub more : N\nmore = t\n", "m", true),
        ("?", "\npub other : N\nother = ?\n", "m", true),
        ("?", "", "g", true),
        ("given", "", "m", false),
        ("?", "", "m", false),
    ];
    HOLES.set(true);
    for (h, more, top, left) in steps {
        let run = |own: &'static str| {
            let c = vec![
                ("Cc.Low", format!("{uses}\npub h : N\nh = {h}\n{more}")),
                ("Cc.Mid", mid.clone()),
                (
                    "Cc.Top",
                    format!("{uses}from Cc.Mid use m, g\n\npub x : N\nx = {top}\n"),
                ),
            ];
            let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Cc", c)];
            step_as(
                &room,
                own,
                &["Cc.Low", "Cc.Mid", "Cc.Top"],
                handed,
                &["Bb"],
                false,
            )
        };
        let told = |c: &LibraryChecked| -> Vec<String> {
            let rows = (c.modules.iter()).flat_map(|m| m.decls.iter().map(move |d| (m, d)));
            (rows.filter(|(_, d)| d.stands_in() || !d.depends_on_holes.is_empty()))
                .map(|(m, d)| {
                    let on = (&d.depends_on_holes, &d.depends_on_axioms, &m.rests_on);
                    format!("{} {} {:?} {on:?}", m.name, d.name, m.verdict())
                })
                .collect()
        };
        let _ = std::fs::remove_dir_all(room.0.join("Fresh"));
        let (kept, fresh) = (run("Cc"), run("Fresh"));
        assert_eq!(told(&kept), told(&fresh), "{h} {more} {top}");
        let left_out = kept.globals.lookup("Cc.Mid.m").is_none();
        assert_eq!(left_out, left, "{h} {more} {top}");
        assert!(kept.first_attempt.is_none());
    }
    HOLES.set(false);
}

/// An own file above an edit has held over these very parts, so nothing of them enters to judge it. Over parts of another state what its reads name enters, and they are asked again: also where a run for another root
/// has renewed the parts' lines, or a run under `--allow-holes` has replaced the file.
#[test]
fn what_has_held_over_the_same_parts_is_not_asked_of_them_again() {
    let room = Room::new("record-held-over");
    let top =
        "from Bb.Top use N, z, Path, t\nfrom Cc.Low use l\n\npub p : Path N t z\np = λ _. z\n";
    let side = "from Bb.Top use N, t\n\npub y : N\ny = t\n";
    let (mut edit, mut state) = (0, "");
    for (t, root, flag, entered) in [
        ("z", "Cc.Top", false, true),
        ("z", "Cc.Top", false, false),
        ("s z", "Cc.Side", false, true),
        ("s z", "Cc.Top", false, true),
        ("z", "Cc.Top", true, true),
        ("z", "Cc.Top", false, false),
        ("s z", "Cc.Top", true, true),
        ("z", "Cc.Top", false, true),
        ("s z", "Cc.Top", false, true),
    ] {
        if std::mem::replace(&mut state, t) != t {
            lower(&room, "Bb", t);
        }
        edit += 1;
        let low = format!("pub data L : Type 0 where\n  l : L\n-- {edit}\n");
        let b = "pub from Aa.Top use N, z, s, Path, t, is, given, ill\n".to_string();
        let c = vec![
            ("Cc.Low", low),
            ("Cc.Side", side.into()),
            ("Cc.Top", top.into()),
        ];
        let handed = vec![("Aa", Vec::new()), ("Bb", vec![("Bb.Top", b)]), ("Cc", c)];
        HOLES.set(flag);
        let c = step_as(&room, "Cc", &[root], handed, &["Bb"], false);
        HOLES.set(false);
        let admitted = c.module(root).expect("reported").all_admitted();
        assert_eq!(admitted, t == "z" || root == "Cc.Side", "run {edit}");
        let came = c.globals.lookup("Aa.Top.t").is_some();
        assert_eq!(came, entered, "run {edit}");
        assert!(c.globals.lookup("Aa.Top.is").is_none(), "run {edit}");
    }
}

/// A part rests on an axiom of `Lib`, which becomes a hole of the same type. A run under `--allow-holes` writes the file of `Cc.Top`, which so names no axiom. The axiom comes back, and the part's bytes have not moved.
#[test]
fn an_axiom_beneath_a_part_is_told_though_it_was_a_hole_when_the_file_was_written() {
    let room = Room::new("record-axiom-back");
    let [axiom, hole] =
        ["axiom pub ax : U\n", "pub ax : U\nax = ?\n"].map(|it| format!("{LIB}\n{it}"));
    LIB_NOW.set(axiom.clone());
    let aa = vec![(
        "Aa.Top",
        "from Lib use U, ax\n\nabbrev pub by : U\nby = ax\n".to_string(),
    )];
    let bb = vec![("Bb.Top", "pub from Aa.Top use by\n".to_string())];
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let handed = vec![("Aa", aa), ("Bb", bb.clone())];
    step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    for (lib, flag) in [(hole, true), (axiom, false)] {
        let top = "from Lib use U\nfrom Bb.Top use by\n\npub t : U\nt = by\n".to_string();
        let handed = vec![
            ("Aa", Vec::new()),
            ("Bb", bb.clone()),
            ("Cc", vec![("Cc.Top", top)]),
        ];
        LIB_NOW.set(lib);
        HOLES.set(flag);
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        HOLES.set(false);
        assert_eq!(rested_on(&c, "Cc.Top").is_empty(), flag, "{}", brief(&c));
    }
    LIB_NOW.set(LIB.to_string());
}

/// In `Bb.P` a note shows what `search` has found, with a name to which no path leads. No way goes through `Bb.D`, which `Bb.A` imports and does not use, so the file of `Bb.P`
/// states nothing of it. The import goes: the file stands, and the step above, which never comes to `Bb.D`, can use it.
#[test]
fn a_file_states_nothing_of_a_module_through_which_no_way_goes() {
    let room = Room::new("lost-from-reach");
    let a = step(&room, "Aa", &["Aa.Nat"], vec![("Aa", aa(AA_NAT))], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let hid = "from Aa.Nat use N\n\npub data T : Type 0 where\n  t : N → T\n";
    let o = "from Aa.Nat use one\nfrom Bb.O.Hid use T, t\n\nabbrev pub U : Type 0\nU = T\n\npub v : T\nv = t one\n\npub data E (A : Type 0) : A → Type 0 where\n\nabbrev pub W : Type 0\nW = E T (t one)\n";
    let tries =
        "from Bb.O use E, W\nfrom Bb.A use a\n\nabbrev q : ((x : U) → E _ x) → W\nq f = search\n";
    let one = |name: &str, above: &str, body: &str| {
        format!("from Bb.O use U\n{above}\npub {name} : U\n{name} = {body}\n")
    };
    for (idle, made) in [("from Bb.D use d\n", true), ("", false)] {
        let b = vec![
            ("Bb.O.Hid", hid.to_string()),
            ("Bb.O", o.to_string()),
            ("Bb.D", one("d", "from Bb.O use v\n", "v")),
            ("Bb.G", one("g", "from Bb.D use d\n", "d")),
            ("Bb.A", one("a", &format!("from Bb.O use v\n{idle}"), "v")),
            ("Bb.P", one("p", tries, "a")),
        ];
        let handed = vec![("Aa", aa(AA_NAT)), ("Bb", b.clone())];
        let lower = step(&room, "Bb", &["Bb.G", "Bb.P"], handed, &["Aa"]);
        assert!(lower.accepted(), "{}", brief(&lower));
        let p = lower.modules.iter().find(|m| m.name == "Bb.P");
        assert_eq!(p.expect("a root").file_written, made);
        let file = std::fs::read(room.0.join("Bb/Bb.P.oantt")).expect("written");
        assert!(!file.windows(13).any(|it| it == b"--@ saw Bb.D "));
        let top = ("Cc.Top", one("x", "from Bb.P use p\n", "p"));
        let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", vec![top])];
        let upper = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        assert!(upper.accepted(), "{}", brief(&upper));
    }
}

/// A plug-in asks whether a name was admitted, and builds by the answer: of a module of the same step, of a lower step's file, and of a part. Its module is made again when the answer turns.
#[test]
fn a_plugin_asks_whether_a_name_was_admitted() {
    let bb: Library = vec![(
        "Bb.Top",
        "pub from Aa.Top use N, z, Path, early, late\n".into(),
    )];
    for (below, via) in [(None, "Aa"), (Some("Aa"), "Aa"), (Some("Bb"), "Bb")] {
        let room = Room::new("record-admitted");
        // (last under `--allow-holes`, where the hole stands by its signature, but for a part's)
        for (late, flag) in [
            ("N", false),
            ("s z", false),
            ("?", false),
            ("s z", false),
            ("?", true),
        ] {
            let a =
                format!("abbrev pub early : N\nearly = z\n\nabbrev pub late : N\nlate = {late}\n");
            let mut aa: Library = vec![("Aa.Top", format!("{HEAD}{a}"))];
            if below.is_some() {
                step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
            }
            if below == Some("Bb") {
                let both = vec![("Aa", std::mem::take(&mut aa)), ("Bb", bb.clone())];
                step(&room, "Bb", &["Bb.Top"], both, &["Aa"]);
            }
            let uses = format!("from {via}.Top use N, z, Path\nfrom Cc.Top use picks\n");
            let cc = vec![
                (
                    "Cc.Top",
                    format!("filled: picks : {via}.Top.N = {via}.Top.early"),
                ),
                (
                    "Cc.Early",
                    format!("{uses}\npub p : Path N picks z\np = λ _. z\n"),
                ),
            ];
            let handed = vec![("Aa", aa), ("Bb", bb.clone()), ("Cc", cc)];
            HOLES.set(flag);
            let c = step_as(&room, "Cc", &["Cc.Early"], handed, below.as_slice(), false);
            HOLES.set(false);
            let ok = |m: &str| c.module(m).is_some_and(|m| m.all_admitted());
            let admitted = late == "s z" || flag && via == "Aa";
            assert_eq!(
                (ok("Cc.Top"), ok("Cc.Early")),
                (true, !admitted),
                "{below:?} {late}"
            );
        }
    }
}

/// One of two lower steps is run again over another state. And a folder has parts but no sum.
#[test]
pub(super) fn nothing_stands_over_a_mix_or_without_a_sum() {
    let room = Room::new("record-mix");
    let text = "from Bb.Top use N, z, Path, t, is\nuse Dd.Top\n\npub p : Path N t z\np = is\n";
    let (b, d) = (lower(&room, "Bb", "z"), lower(&room, "Dd", "z"));
    let both = [("Bb", &b), ("Dd", &d)];
    assert_eq!([(); 2].map(|()| stands(&room, text, &both)), [false, true]);
    lower(&room, "Dd", "s z");
    assert_eq!([(); 2].map(|()| stands(&room, text, &both)), [false; 2]);
    lower(&room, "Dd", "z");
    assert_eq!([(); 2].map(|()| stands(&room, text, &both)), [false, true]);
    let sum = crate::session::FileBelow::Sum.place_in(&room.0.join("Dd"));
    std::fs::remove_file(sum).expect("written");
    assert!(!stands(&room, text, &both));
}

/// A lower step's file for which no hash is stated is forgiven that a part lacked a name. So two files of one text can both be taken, and what stands above the first does not stand
/// above the second, though the step's sum is the same.
#[test]
pub(super) fn nothing_stands_over_another_file_that_no_sum_covers() {
    let room = Room::new("record-unhashed");
    let d: Library = vec![(
        "Dd.Top",
        "filled: picks : Aa.Top.N = Aa.Top.early".to_string(),
    )];
    let made_over = |late: &str| {
        let a = format!("{HEAD}abbrev pub early : N\nearly = z\n{late}");
        let aa = vec![("Aa.Top", a)];
        step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
        let b: Library = vec![("Bb.Top", "pub from Aa.Top use N, z, Path\n".to_string())];
        let both = vec![("Aa", aa), ("Bb", b.clone())];
        SHOWS.set(Some("Aa.Top"));
        step(&room, "Bb", &["Bb.Top"], both, &["Aa"]);
        SHOWS.set(None);
        let _ = std::fs::remove_dir_all(room.0.join("Dd"));
        let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Dd", d.clone())];
        let made = step_as(&room, "Dd", &["Dd.Top"], handed, &["Bb"], false);
        assert!(made.accepted(), "{}", brief(&made));
        let file = std::fs::read(room.0.join("Dd/Dd.Top.oantt")).expect("written");
        (b, file)
    };
    let (_, over_the_first) = made_over("");
    let (b, over_the_second) = made_over("\nabbrev pub late : N\nlate = s z\n");
    let sum = crate::session::FileBelow::Sum.place_in(&room.0.join("Dd"));
    std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
    std::fs::write(sum, "the same").expect("written");
    let text =
        "from Bb.Top use N, z, Path\nfrom Dd.Top use picks\n\npub p : Path N picks z\np = λ _. z\n";
    for below in [false, true] {
        STANDS_BELOW.set(below);
        for file in [&over_the_first, &over_the_second] {
            std::fs::write(room.0.join("Dd/Dd.Top.oantt"), file).expect("written");
            let stood = [(); 2].map(|()| stands(&room, text, &[("Bb", &b), ("Dd", &d)]));
            assert_eq!(stood, [false, true]);
            // (beneath an edit it is not read, if it may stand, until it is needed)
            let edited = format!("{text}-- edited\n");
            assert!(!stands(&room, &edited, &[("Bb", &b), ("Dd", &d)]));
            let c = vec![("Cc.Top", text.to_string())];
            let handed = vec![
                ("Aa", Vec::new()),
                ("Bb", b.clone()),
                ("Cc", c),
                ("Dd", d.clone()),
            ];
            let back = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb", "Dd"], false);
            assert_eq!(back.unread, 2 * usize::from(below));
            assert!(back.first_attempt.is_none());
            // (cut behind its head)
            let cut = &file[..file.len() - 8];
            std::fs::write(room.0.join("Dd/Dd.Top.oantt"), cut).expect("written");
            assert!(!stands(&room, text, &[("Bb", &b), ("Dd", &d)]));
        }
    }
    STANDS_BELOW.set(false);
}

/// A lower module that is not read has the table that it has where it is visited, though its file brings in what its check looked at. So a file that went through that table is taken
/// when a later check first meets it.
#[test]
pub(super) fn a_lower_module_that_is_not_read_keeps_its_table() {
    let room = Room::new("record-table");
    let aa = vec![("Aa.Top", format!("{HEAD}abbrev pub t : N\nt = z\n"))];
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let b: Library = vec![("Bb.Top", "pub from Aa.Top use N, t\n".to_string())];
    let both = vec![("Aa", aa), ("Bb", b.clone())];
    step(&room, "Bb", &["Bb.Top"], both, &["Aa"]);
    let d: Library = vec![
        ("Dd.Low", "filled: x : Bb.Top.N = Bb.Top.t".to_string()),
        ("Dd.Up", "filled: walks : Bb.Top.N = Dd.Low.x".to_string()),
    ];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Dd", d)];
    let roots = ["Dd.Low", "Dd.Up"];
    let made = step_as(&room, "Dd", &roots, handed.clone(), &["Bb"], false);
    assert!(made.module("Dd.Up").expect("reported").accepted());
    let sum = crate::session::FileBelow::Sum.place_in(&room.0.join("Dd"));
    std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
    std::fs::write(sum, "the same").expect("written");
    STANDS_BELOW.set(true);
    let opens = "from Bb.Top use N\nfrom Dd.Low use x\n\nabbrev pub y : N\ny = x\n";
    let later = "from Bb.Top use N\nfrom Cc.Opens use y\nfrom Dd.Up use walks\n\nabbrev pub w : N\nw = walks\n";
    for (edit, root, unread) in [("", "Cc.Opens", 0), ("-- edited\n", "Cc.Top", 2)] {
        let c = vec![
            ("Cc.Opens", format!("{opens}{edit}")),
            ("Cc.Top", later.to_string()),
        ];
        let handed = handed.iter().cloned().chain([("Cc", c)]).collect();
        let c = step_as(&room, "Cc", &[root], handed, &["Bb", "Dd"], false);
        let top = c.module(root).expect("reported");
        assert!(top.accepted() && c.unread == unread, "{}", brief(&c));
    }
    STANDS_BELOW.set(false);
}

/// Under the flag, with the check's own plain directory below: its record is lent, and a module that was edited since is checked again.
#[test]
fn the_plain_record_is_lent_over_parts() {
    let room = Room::new("record-lent");
    lower_steps(&room, AA_NAT);
    let [b, c] = [("Bb.Top", BB), ("Cc.Top", CC)].map(|(name, text)| vec![(name, text.into())]);
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    step_as(&room, "Cc", &["Cc.Top"], handed.clone(), &["Bb"], false);
    HOLES.set(true);
    let flagged = |handed| step_as(&room, "Holes", &["Cc.Top"], handed, &["Cc", "Bb"], false);
    let (made, mut edited) = (flagged(handed.clone()), handed);
    edited[2].1[0].1.push_str("-- a comment\n");
    let edited = flagged(edited);
    HOLES.set(false);
    assert!(edited.accepted(), "{}", brief(&edited));
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    let top = made.module("Cc.Top").expect("reported");
    assert!(matches!(top.checked_file, Held(StandsAsJudged)));
}

/// A part that only a lower file's `saw` line brings in is reported where a fresh check reports it.
#[test]
fn what_a_lower_file_looked_at_keeps_its_place() {
    let room = Room::new("record-saw");
    let aa: Library = vec![
        ("Aa.Nat", AA_NAT.to_string()),
        (
            "Aa.Ax",
            "from Aa.Nat use N\n\naxiom pub given : N\n".to_string(),
        ),
        (
            "Aa.Mid",
            "from Aa.Nat use N\n\nabbrev pub m : N\nm = Aa.Ax.given\n".to_string(),
        ),
        (
            "Aa.Top",
            "pub from Aa.Mid use m\npub from Aa.Nat use N\n".to_string(),
        ),
    ];
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let b = "pub from Aa.Top use N\n\nabbrev pub y : N\ny = Aa.Top.m\n";
    let b = vec![("Bb.Top", b.to_string())];
    step(
        &room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", aa), ("Bb", b.clone())],
        &["Aa"],
    );
    let text = "from Bb.Top use N, y\n\npub x : N\nx = y\n";
    assert_eq!(
        [(); 2].map(|()| stands(&room, text, &[("Bb", &b)])),
        [false, true]
    );
    // (and it is among that file's imports when the check is over)
    let own = vec![("Dd.Top", text.to_string())];
    let handed = vec![("Bb", b), ("Aa", Vec::new()), ("Dd", own)];
    let made = step_as(&room, "Dd", &["Dd.Top"], handed, &["Bb"], false);
    assert!(
        made.imports
            .get("Bb.Top")
            .expect("reported")
            .any(|it| it == "Aa.Ax")
    );
}

/// Filled modules over parts, the check's own and a lower step's, beneath an edit and with nothing edited: the lists are those of a fresh check.
#[test]
fn filled_modules_are_left_unread_over_parts() {
    let library = |all: &[(&'static str, &str)]| -> Library {
        all.iter()
            .map(|(name, text)| (*name, text.to_string()))
            .collect()
    };
    let aa = library(&[
        ("Aa.Nat", AA_NAT),
        ("Aa.Ax", "from Aa.Nat use N\n\naxiom pub given : N\n"),
    ]);
    let bb = library(&[
        ("Bb.Face", "pub from Aa.Nat use N\n"),
        ("Bb.L1", "filled: x : Aa.Nat.N = Aa.Ax.given"),
        ("Bb.L2", "filled: shut : Aa.Nat.N = Bb.L1.x"),
    ]);
    for stand in [false, true] {
        let room = Room::new("record-unread");
        step(&room, "Aa", &["Aa.Ax"], vec![("Aa", aa.clone())], &[]);
        let handed = vec![("Aa", aa.clone()), ("Bb", bb.clone())];
        step(&room, "Bb", &["Bb.Face", "Bb.L2"], handed, &["Aa"]);
        for (n, more) in ["", "", "-- one\n", "-- two\n", "-- two\n"]
            .into_iter()
            .enumerate()
        {
            let main = format!("from Bb.Face use N\nfrom Cc.L2 use x\n\npub k : N\nk = x\n{more}");
            let cc = library(&[
                ("Cc.L1", "filled: x : Bb.Face.N = Bb.L2.shut"),
                ("Cc.L2", "filled: x : Bb.Face.N = Cc.L1.x"),
                ("Cc.Main", &main),
            ]);
            let _ = std::fs::remove_dir_all(room.0.join("Fresh"));
            let [kept, fresh] = ["Cc", "Fresh"].map(|own| {
                let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc.clone())];
                STANDS_BELOW.set(stand);
                let roots = ["Cc.L1", "Cc.L2", "Cc.Main"];
                let made = step_as(&room, own, &roots, handed, &["Bb"], false);
                STANDS_BELOW.set(false);
                made
            });
            assert!(
                kept.module("Cc.Main").is_some_and(|m| m.all_admitted())
                    && kept.first_attempt.is_none(),
                "{n}: {}",
                brief(&kept)
            );
            let told = |c: &LibraryChecked| -> Vec<_> {
                let of = |m: &crate::session::ModuleReport| {
                    (m.name.clone(), m.verdict(), rested_on(c, &m.name))
                };
                c.modules.iter().map(of).collect()
            };
            assert_eq!(told(&kept), told(&fresh), "{n}");
            use crate::{artifact::Validity::*, session::CheckedFile::Held};
            let unjudged = |m: &str| {
                let how = &kept.module(m).expect("reported").checked_file;
                matches!(how, Held(StandsAsJudged | Loaded { reads: 0 }))
            };
            assert_eq!(unjudged("Cc.L1"), n > 0, "{n}");
            assert_eq!(unjudged("Bb.L2"), stand && n > 0, "{n}");
            let main = std::fs::read(room.0.join("Cc").join("Cc.Main.oantt")).expect("written");
            assert!(
                crate::artifact::Header::parse(&main)
                    .expect("parsed")
                    .head()
                    .over_parts()
            );
        }
    }
}

/// Two outputs of one step, of two states that differ only in what a row leads to. Which of them serves `Bb` changes beneath a module that is not read.
#[test]
fn two_outputs_of_one_step_are_refused() {
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    let room = Room::new("which-file");
    let k = |k: &str| format!("from Lib use N, z, s\n\nabbrev pub k : N\nk = {k}\n");
    let b = "from Lib use N, z, Path\nfrom Aa.Top use k\n\nabbrev pub T : Type 0\nT = Path N k z\n\nabbrev pub r : Path N z z\nr = λ _. z\n";
    let bb: Library = vec![("Bb.Top", b.into())];
    let mv = |a: &str, b: &str| std::fs::rename(room.0.join(a), room.0.join(b)).expect("moved");
    for to in ["Y", "X"] {
        let top = format!("pub from Aa.{to} use k\n");
        let aa = vec![("Aa.X", k("z")), ("Aa.Y", k("s z")), ("Aa.Top", top)];
        step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
        step(
            &room,
            "Bb",
            &["Bb.Top"],
            vec![("Aa", aa), ("Bb", bb.clone())],
            &["Aa"],
        );
        mv("Bb", to);
    }
    let admits = |ty: &str, below: &[&str]| {
        let main = format!(
            "from Lib use N, z, s, Path\nfrom Cc.M use x\n\npub p : Path N {ty} z\np = x\n"
        );
        let cc = vec![
            ("Cc.M", "filled: x : Bb.Top.T = Bb.Top.r".into()),
            ("Cc.Main", main),
        ];
        let handed = vec![("Aa", vec![]), ("Bb", bb.clone()), ("Cc", cc)];
        let made = step_as(&room, "Cc", &["Cc.M", "Cc.Main"], handed, below, false);
        made.module("Cc.Main").expect("reported").all_admitted()
    };
    mv("X", "Bb");
    assert!(admits("z", &["Bb"]));
    let first = admits("z", &["Bb", "Y"]);
    mv("Bb", "X");
    mv("Y", "Bb");
    let then = admits("(s z)", &["X", "Bb"]);
    LIB_NOW.set(LIB.to_string());
    assert_eq!([first, then], [false; 2]);
}

/// Two steps carry different copies of an axiom that is on no line.
#[test]
fn two_copies_of_an_axiom_on_no_line_unseat_a_kept_file() {
    let room = Room::new("two-axioms");
    let uses = "from Aa.Nat use N, z, s, Path\n\n";
    let aa = |t: &str| -> Library {
        let ax = format!("{uses}axiom pub ax : Path N z {t}\n");
        let top = format!("{uses}pub g : Path N z (s z)\ng = Aa.Ax.ax\n");
        vec![("Aa.Nat", HEAD.into()), ("Aa.Ax", ax), ("Aa.Top", top)]
    };
    let b = format!("pub {uses}pub f : Path N z (s z)\nf = Aa.Top.g\n");
    let (bb, dd) = (
        vec![("Bb.Top", b)],
        vec![("Dd.Top", "pub from Aa.Ax use ax\n".into())],
    );
    let over = |own, its: &Library, root, t| {
        step(&room, "Aa", &[root], vec![("Aa", aa(t))], &[]);
        step(
            &room,
            own,
            &[its[0].0],
            vec![("Aa", aa(t)), (own, its.clone())],
            &["Aa"],
        );
    };
    let admits = |below: &[&str]| {
        let c = "from Bb.Top use N, z, s, Path, f\n\npub bad : Path N z (s z)\nbad = f\n";
        let cc = vec![("Cc.Top", c.to_string())];
        let handed = vec![("Aa", vec![]), ("Bb", bb.clone()), ("Cc", cc)];
        let made = step_as(&room, "Cc", &["Cc.Top"], handed, below, false);
        made.module("Cc.Top").expect("reported").all_admitted()
    };
    over("Bb", &bb, "Aa.Top", "(s z)");
    assert!(admits(&["Bb"]));
    over("Dd", &dd, "Aa.Ax", "z");
    assert!(!admits(&["Bb", "Dd"]));
}

/// A lower module that stands over its file tells of the extensions that its step states under it, as where it is visited; beneath an edit too.
#[test]
fn a_lower_module_that_stands_tells_of_the_extensions_beneath_it() {
    let room = Room::new("record-natives");
    let low = "from Prim.Native.Lends use Lent, lent\nfrom Aa.Nat use N, z\n\nf : Lent → N\nf lent = z\n\npub q : N\nq = f lent\n";
    let aa: Library = vec![("Aa.Nat", HEAD.into()), ("Aa.Low", low.into())];
    let b = "pub from Aa.Nat use N\n\npub f : N\nf = Aa.Low.q\n";
    let bb: Library = vec![("Bb.Top", b.into())];
    NATIVES.set(Some(super::by_need::lends()));
    step(&room, "Aa", &["Aa.Low"], vec![("Aa", aa.clone())], &[]);
    let handed = vec![("Aa", aa), ("Bb", bb.clone())];
    step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    STANDS_BELOW.set(true);
    let run = |edit: &str| {
        let cc = format!("from Bb.Top use N, f\n\npub k : N\nk = f\n{edit}");
        let handed = vec![
            ("Aa", Vec::new()),
            ("Bb", bb.clone()),
            ("Cc", vec![("Cc.Top", cc)]),
        ];
        step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false)
    };
    let runs = [run(""), run(""), run("-- edited\n")];
    assert_eq!(runs[2].unread, 1);
    STANDS_BELOW.set(false);
    NATIVES.set(None);
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    let stood = |m: &str| {
        let report = runs[1].module(m).expect("reported");
        matches!(report.checked_file, Held(StandsAsJudged))
    };
    assert!(stood("Cc.Top") && stood("Bb.Top"), "{}", brief(&runs[1]));
    for run in &runs {
        assert!(run.cached_with_natives.iter().any(|m| m == "Bb.Top"));
    }
}

/// A lower module stands only over the file that was judged. Its file is exchanged for one of the same text and length that was made under a higher limit: the module is visited.
#[test]
pub(super) fn a_lower_module_does_not_stand_over_another_file_of_its_length() {
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    let room = Room::new("record-exchanged");
    let aa: Library = vec![("Aa.Top", HEAD.into())];
    let file = room.0.join("Aa/Aa.Top.oantt");
    let [other, judged] = [60_000_000, 50_000_000].map(|steps| {
        let _ = std::fs::remove_dir_all(room.0.join("Aa"));
        STEPS_NOW.set(Some(steps));
        step_as(
            &room,
            "Aa",
            &["Aa.Top"],
            vec![("Aa", aa.clone())],
            &[],
            false,
        );
        std::fs::read(&file).expect("written")
    });
    assert!(other != judged && other.len() == judged.len());
    let stands = || {
        let cc = vec![("Cc.Top", "from Aa.Top use N\n".to_string())];
        let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
        let made = step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false);
        assert!(made.accepted(), "{}", brief(&made));
        let top = made.module("Aa.Top").expect("reported");
        matches!(top.checked_file, Held(StandsAsJudged))
    };
    STANDS_BELOW.set(true);
    assert_eq!([stands(), stands()], [false, true]);
    std::fs::write(&file, other).expect("exchanged");
    assert!(!stands());
    STANDS_BELOW.set(false);
    STEPS_NOW.set(None);
}

/// A module is checked again from the same text, and its body now rests on an axiom, or under the flag on a hole. A root two modules above says so: wherever the file lies, whichever run
/// meets it first, and with an edit beside it. Then the root stands again.
#[test]
fn a_root_does_not_stand_over_a_file_that_came_out_otherwise() {
    let text =
        |name: &str, body: &str| format!("from Aa.Low use N\n\npub {name} : N\n{name} = {body}\n");
    let top = format!("{}\npub d : N\nd = Cc.Edit.e\n", text("c", "Aa.Mid.m"));
    // (where the file lies, whether it may stand there, and what is asked first after the turn)
    let layouts = [
        ("Aa", true, "Cc.Top"),
        ("Aa", false, "Cc.Top"),
        ("Aa", true, "Aa.Mid"),
        ("Cc", true, "Cc.Top"),
        ("Cc", true, "Aa.Turns"),
        ("Cc", true, "Cc.Side"),
    ];
    for ((lies_in, stands_below, first), (edits, holes)) in (layouts.into_iter())
        .flat_map(|it| [(false, false), (true, false), (false, true)].map(|how| (it, how)))
    {
        let other = ["axiom pub other : N", "pub other : N\nother = ?"][usize::from(holes)];
        let aa: Library = vec![
            (
                "Aa.Low",
                format!("{HEAD}abbrev pub b : N\nb = z\n\n{other}\n"),
            ),
            ("Aa.Turns", "filled: shut : Aa.Low.N = Aa.Low.b".into()),
            ("Aa.Mid", text("m", "Aa.Turns.shut")),
        ];
        let room = Room::new("record-turned");
        STANDS_BELOW.set(stands_below);
        HOLES.set(holes);
        let below: &[&str] = if lies_in == "Aa" { &["Aa"] } else { &[] };
        for (n, turns) in [false, true, false].into_iter().enumerate() {
            let edit = format!("{}-- {}\n", text("e", "Aa.Low.b"), n * usize::from(edits));
            let side = format!("{}-- {n}\n", text("s", "Aa.Mid.m"));
            let check = |own, root: &str, below: &[&str]| {
                let cc = [("Cc.Top", &top), ("Cc.Edit", &edit), ("Cc.Side", &side)];
                let cc = cc.map(|(name, text)| (name, text.clone())).into();
                let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
                let c = step_as(&room, own, &[root], handed, below, false);
                let m = c.module(root).expect("reported");
                let rests = m.decls.iter().any(|d| !d.depends_on_holes.is_empty());
                (rests || !m.rests_on.is_empty(), !c.stood.is_empty())
            };
            TURNS.set(turns);
            let _ = std::fs::remove_file(room.0.join(lies_in).join("Aa.Turns.oantt"));
            let _ = std::fs::remove_dir_all(room.0.join(lies_in).join("records"));
            if lies_in == "Aa" {
                check("Aa", "Aa.Mid", &[]);
            }
            let told = [first, "Cc.Top", "Cc.Top", "Cc.Top"].map(|root| check("Cc", root, below));
            let how = format!("{lies_in} {stands_below} {first} {edits} {holes} {n}");
            assert_eq!(told.map(|it| it.0), [turns; 4], "{how}");
            assert!(told[3].1, "{how}");
        }
    }
    HOLES.set(false);
    STANDS_BELOW.set(false);
}

/// `Cc.Lem` holds over `Cc.Syn` before the loop. Then the file of that one goes, and it is made anew with another body.
#[test]
fn a_module_does_not_hold_over_a_file_that_goes_and_comes_out_otherwise() {
    let room = Room::new("record-held-gone");
    let low = format!("{HEAD}abbrev pub b : N\nb = z\n\nabbrev pub other : N\nother = s z\n");
    let text = |name, of, is| {
        format!("from Cc.Low use N, z, s, Path\n\npub {name} : Path N {of} z\n{name} = {is}\n")
    };
    let mut cc: Library = vec![
        ("Cc.Low", low),
        ("Cc.Syn", "filled: v : Cc.Low.N = Cc.Low.b".into()),
        ("Cc.Lem", text("l", "Cc.Syn.v", "λ _. z")),
    ];
    let check = |cc: &Library| {
        let roots = Vec::from_iter(cc.iter().map(|it| it.0));
        step_as(&room, "Cc", &roots, vec![("Cc", cc.clone())], &[], false)
    };
    assert!(check(&cc).accepted() && check(&cc).accepted());
    std::fs::remove_dir_all(room.0.join("Cc/records")).expect("they go");
    cc.push(("Cc.Top", text("p", "(s z)", "Cc.Lem.l")));
    TURNS.set(true);
    GOES.set(Some("Cc.Syn.oantt"));
    let raced = check(&cc);
    GOES.set(None);
    for c in [raced, check(&cc)] {
        assert!(!c.module("Cc.Top").expect("reported").accepted());
    }
    TURNS.set(false);
}

/// A check of `Aa` alone writes its lines under another key. Then `Aa.Turns`, which no line of `Cc` names, comes out otherwise, and the lemma on it stands in as a hole.
#[test]
fn a_line_does_not_stand_over_a_file_further_down_that_came_out_otherwise() {
    let room = Room::new("record-turned-below");
    let low = format!("{HEAD}abbrev pub b : N\nb = z\n\nabbrev pub other : N\nother = s z\n");
    let text = |name, of, is| {
        format!("from Aa.Low use N, z, s, Path\n\npub {name} : Path N {of} z\n{name} = {is}\n")
    };
    let aa: Library = vec![
        ("Aa.Low", low),
        ("Aa.Turns", "filled: v : Aa.Low.N = Aa.Low.b".into()),
        ("Aa.Mid", "abbrev pub y : Aa.Low.N\ny = Aa.Turns.v\n".into()),
        ("Aa.Lem", text("l", "Aa.Mid.y", "λ _. z")),
        ("Aa.Hop", text("t", "Aa.Mid.y", "Aa.Lem.l")),
    ];
    let check = |top: &str| {
        let up = text("u", "Aa.Mid.y", "Aa.Hop.t");
        let cc = vec![("Cc.Up", up), ("Cc.Top", top.to_string())];
        let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
        step_as(&room, "Cc", &["Cc.Up", "Cc.Top"], handed, &[], false)
    };
    assert!(check("").accepted());
    let roots = Vec::from_iter(aa.iter().map(|it| it.0));
    NATIVES.set(Some(super::by_need::lends()));
    step_as(&room, "Cc", &roots, vec![("Aa", aa.clone())], &[], false);
    NATIVES.set(None);
    std::fs::remove_file(room.0.join("Cc/Aa.Turns.oantt")).expect("it goes");
    std::fs::remove_dir_all(room.0.join("Cc/records")).expect("they go");
    TURNS.set(true);
    HOLES.set(true);
    for _ in 0..2 {
        let c = check(&text("p", "(s z)", "Cc.Up.u"));
        let p = &c.module("Cc.Top").expect("reported").decls[0];
        assert_eq!(p.depends_on_holes.len(), 1);
    }
    HOLES.set(false);
    TURNS.set(false);
}

/// The same under the flag, where the root stands by a line of the directory below, which the check cannot write. It starts over once.
#[test]
fn a_lent_line_over_such_a_file_costs_one_more_attempt() {
    let room = Room::new("record-turned-lent");
    let low = format!("{HEAD}abbrev pub b : N\nb = z\n\naxiom pub other : N\n");
    let turns = "filled: shut : Aa.Low.N = Aa.Low.b".to_string();
    let top = "from Aa.Low use N\n\npub c : N\nc = Aa.Turns.shut\n".to_string();
    let check = |own, below: &[&str]| {
        let aa = vec![("Aa.Low", low.clone()), ("Aa.Turns", turns.clone())];
        let handed = vec![("Aa", aa), ("Cc", vec![("Cc.Top", top.clone())])];
        let c = step_as(&room, own, &["Cc.Top"], handed, below, false);
        (c.accepted(), c.first_attempt.is_some(), c.stood.len())
    };
    check("Dd", &[]);
    HOLES.set(true);
    assert_eq!(check("Cc", &["Dd=Cc", "Dd=Aa"]), (true, false, 1));
    TURNS.set(true);
    std::fs::remove_file(room.0.join("Dd/Aa.Turns.oantt")).expect("it goes");
    std::fs::remove_dir_all(room.0.join("Dd/records")).expect("they go");
    let told = [(); 2].map(|()| check("Cc", &["Dd=Cc", "Dd=Aa"]));
    assert_eq!(told, [(false, true, 0), (false, false, 1)]);
    TURNS.set(false);
    HOLES.set(false);
}

/// A module has a line in the directory below, and its import stands by a line of the check's own, over another file of the same text. So the module is held to what it read.
#[test]
fn a_lent_line_is_held_to_its_reads_over_another_file_of_its_import() {
    for reads_it in [false, true] {
        let room = Room::new("record-two-files");
        let low = format!("{HEAD}abbrev pub b : N\nb = z\n\naxiom pub other : N\n");
        let turns = "filled: shut : Aa.Low.N = Aa.Low.b".to_string();
        let body = ["z", "Aa.Turns.shut"][usize::from(reads_it)];
        let mid = format!("from Aa.Low use N, z\nuse Aa.Turns\n\npub m : N\nm = {body}\n");
        let top = "from Aa.Low use N\n\npub c : N\nc = Aa.Mid.m\n".to_string();
        let check = |own, roots: &[&str], below: &[&str]| {
            let aa = [("Aa.Low", &low), ("Aa.Turns", &turns), ("Aa.Mid", &mid)];
            let aa = aa.map(|(name, text)| (name, text.clone())).into();
            let handed = vec![("Aa", aa), ("Cc", vec![("Cc.Top", top.clone())])];
            step_as(&room, own, roots, handed, below, false)
        };
        check("Dd", &["Aa.Low", "Aa.Turns", "Aa.Mid"], &[]);
        HOLES.set(true);
        TURNS.set(true);
        check("Cc", &["Aa.Low", "Aa.Turns"], &[]);
        let all = ["Aa.Low", "Aa.Turns", "Aa.Mid", "Cc.Top"];
        for _ in 0..3 {
            let c = check("Cc", &all, &["Dd=Aa"]);
            let rests = |m| !c.module(m).expect("reported").rests_on.is_empty();
            assert_eq!(all.map(rests), [false, true, reads_it, reads_it]);
        }
        TURNS.set(false);
        HOLES.set(false);
    }
}

/// A root does not stand by one record over an import that stands by another, which speaks of another file of the same text: in one directory or two, whether or not something
/// imports the module, and where it holds above an edit.
#[test]
fn a_root_does_not_stand_over_a_file_of_which_another_record_speaks() {
    let low = format!("{HEAD}abbrev pub b : N\nb = z\n\naxiom pub other : N\n");
    let turns = "filled: shut : Aa.Low.N = Aa.Low.b".to_string();
    let over =
        |name: &str| format!("from Aa.Low use N\n\npub {name} : N\n{name} = Aa.Turns.shut\n");
    let (mid, side) = (over("m"), over("s"));
    let all = ["Aa.Low", "Aa.Turns", "Aa.Mid", "Aa.Side"];
    // (where and how the first check runs)
    for ((first_in, holes), (roots, edit)) in [("Dd", false), ("Cc", true), ("Cc", false)]
        .into_iter()
        .flat_map(|it| [(3, ""), (4, ""), (3, "\npub more : N\nmore = z\n")].map(|how| (it, how)))
    {
        let room = Room::new("record-two-records");
        let check = |(own, holes, turned), roots: usize, below: &[&str], edit: &str| {
            HOLES.set(holes);
            TURNS.set(turned);
            let texts = [
                format!("{low}{edit}"),
                turns.clone(),
                mid.clone(),
                side.clone(),
            ];
            let handed = vec![("Aa", all.into_iter().zip(texts).collect())];
            let c = step_as(&room, own, &all[..roots], handed, below, false);
            HOLES.set(false);
            TURNS.set(false);
            c
        };
        let first = |edit| check((first_in, holes, false), 3, &[], edit);
        let turned = |edit| {
            let _ = std::fs::remove_file(room.0.join("Cc/Aa.Turns.oantt"));
            let _ = std::fs::remove_dir_all(room.0.join("Cc/records"));
            check(("Cc", !holes, true), 2, &[], edit)
        };
        let apart = first_in == "Dd";
        match apart {
            true => (turned(""), first(edit)),
            false => (first(""), turned(edit)),
        };
        let below: &[&str] = if apart { &["Dd=Aa"] } else { &[] };
        for n in 0..3 {
            let c = check(("Cc", holes || apart, true), roots, below, edit);
            let rests = |m: &&str| !c.module(m).expect("reported").rests_on.is_empty();
            let how = format!("{first_in} {holes} {roots} {} {n}", edit.len());
            assert!(all[1..roots].iter().all(rests), "{how}");
            assert!(n < 2 || c.stood.len() == roots, "{how}");
        }
    }
}

/// A module's file is lost, and its plug-in now refuses to fill it from the same text, so it ends with no file. A root above it does not stand, by its own record or by the other.
#[test]
fn a_root_does_not_stand_over_a_module_that_ends_with_no_file() {
    let all = ["Aa.Low", "Aa.Turns", "Aa.Mid"];
    let texts = [
        format!("{HEAD}abbrev pub b : N\nb = z\n"),
        "filled: stops : Aa.Low.N = Aa.Low.b".to_string(),
        "from Aa.Low use N\n\npub m : N\nm = Aa.Turns.stops\n".to_string(),
    ];
    for (before, holes) in [
        (&[false][..], false),
        (&[false, true], false),
        (&[false, true], true),
    ] {
        let room = Room::new("record-no-file");
        let check = |holes, turned, roots: &[&str]| {
            HOLES.set(holes);
            TURNS.set(turned);
            let handed = vec![("Aa", all.into_iter().zip(texts.clone()).collect())];
            let c = step_as(&room, "Cc", roots, handed, &[], false);
            HOLES.set(false);
            TURNS.set(false);
            c
        };
        for &holes in before {
            assert!(check(holes, false, &all).accepted(), "PREMISE");
        }
        std::fs::remove_file(room.0.join("Cc/Aa.Turns.oantt")).expect("it was written");
        for n in 0..2 {
            let c = check(holes, true, &all[2..]);
            let mid = c.module("Aa.Mid").expect("reported");
            assert!(!mid.accepted(), "{before:?} {holes} {n}");
        }
    }
}

/// The same, where the module is a root that stands as stopped by the check's own record, and the root above it has a line in the other record alone, beside it or below.
#[test]
fn a_root_does_not_stand_by_a_lent_line_over_one_that_stands_as_stopped() {
    let all = ["Aa.Low", "Aa.Turns", "Aa.Mid"];
    let texts = [
        format!("{HEAD}abbrev pub b : N\nb = z\n"),
        "filled: stops : Aa.Low.N = Aa.Low.b".to_string(),
        "from Aa.Low use N\n\npub m : N\nm = Aa.Turns.stops\n".to_string(),
    ];
    // (where the first check runs, and whether under the flag)
    for (first_in, holes) in [("Dd", false), ("Cc", false), ("Cc", true)] {
        let room = Room::new("record-stands-stopped");
        let check = |(own, holes, turned), roots: &[&str], below: &[&str]| {
            HOLES.set(holes);
            TURNS.set(turned);
            let handed = vec![("Aa", all.into_iter().zip(texts.clone()).collect())];
            let c = step_as(&room, own, roots, handed, below, false);
            HOLES.set(false);
            TURNS.set(false);
            c
        };
        assert!(
            check((first_in, holes, false), &all, &[]).accepted(),
            "PREMISE"
        );
        let file = room.0.join(first_in).join("Aa.Turns.oantt");
        std::fs::remove_file(file).expect("it was written");
        let below: &[&str] = if first_in == "Dd" { &["Dd=Aa"] } else { &[] };
        check(("Cc", !holes, true), &all[1..2], below);
        let again = check(("Cc", !holes, true), &all[1..2], below);
        assert_eq!(again.stood, ["Aa.Turns"], "PREMISE");
        let c = check(("Cc", !holes, true), &all[1..], below);
        let mid = c.module("Aa.Mid").expect("reported");
        assert!(!mid.accepted(), "{first_in} {holes}");
    }
}

/// A module that its own text stops has no file in any run. That is no other result, so an edit above it does not start the check over.
#[test]
fn an_edit_above_a_module_that_is_stopped_again_starts_nothing_over() {
    let room = Room::new("record-stopped-again");
    for edit in ["", "", "\n"] {
        let texts = vec![
            ("Aa.Bad", "use Aa.Nope\n".to_string()),
            ("Aa.Mid", format!("use Aa.Bad\n{edit}")),
        ];
        let roots = ["Aa.Bad", "Aa.Mid"];
        let c = step_as(&room, "Cc", &roots, vec![("Aa", texts)], &[], false);
        assert!(!c.accepted() && c.first_attempt.is_none());
    }
}

/// `T.x` is the module's `x` while the type `T` has no such member. The type is refused, and gains the member: the reader is checked again.
#[test]
fn a_member_that_a_refused_type_gains_unseats_who_read_past_it() {
    let of_t = "from Aa.M use N, z\n\nabbrev pub x : N\nx = z\n";
    let reader = "from Aa.M use N, T\nuse Aa.T\n\nabbrev pub v : N\nv = T.x\n";
    for (head, member) in [
        ("pub data T : z where\n  a : T\n", "  x : T\n"),
        ("pub data T : nope where\n  a : T\n", "  x : T\n"),
        ("pub record T : z where\n  pub a : N\n", "  pub x : N\n"),
    ] {
        let room = Room::new("record-refused-type");
        for member in ["", "", member] {
            let m = format!("{HEAD}{head}{member}");
            let aa = vec![("Aa.M", m), ("Aa.T", of_t.into()), ("Aa.R", reader.into())];
            let c = step_as(&room, "Cc", &["Aa.R"], vec![("Aa", aa)], &[], false);
            let accepted = c.module("Aa.R").expect("reported").accepted();
            assert_eq!(accepted, member.is_empty(), "{head}");
        }
    }
}

/// Two lower steps of two states, whose lists differ on an item that is not here. No root reaches both, and the check is refused all the same, whatever has stood before.
#[test]
fn lists_are_held_together_also_of_what_stands() {
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    let uses = "from Lib use N, z, s\n";
    let aa = |a: &str| vec![("Aa.Top", format!("{uses}\nabbrev pub a : N\na = {a}\n"))];
    let top = |of| -> Library { vec![(of, format!("{uses}\npub d : N\nd = Aa.Top.a\n"))] };
    let (one, two, both) = (&["Cc.One"][..], &["Cc.Two"][..], &["Cc.One", "Cc.Two"][..]);
    let (by_a_line, by_a_path) = (
        "from Dd.Top use d\n\npub y : N\ny = d\n",
        "\npub y : N\ny = Dd.Top.d\n",
    );
    let stories = [
        vec![
            (one, by_a_line),
            (two, by_a_line),
            (both, by_a_line),
            (both, by_a_line),
        ],
        vec![(both, by_a_line); 4],
        vec![(both, ""), (both, ""), (both, by_a_path), (both, by_a_path)],
    ];
    for (as_texts, mixed) in [(true, true), (false, true), (true, false)] {
        AS_TEXTS.set(if as_texts { &["Bb", "Dd"] } else { &[] });
        STANDS_BELOW.set(!as_texts);
        for story in &stories {
            let room = Room::new("together");
            for (a, own, of) in [
                ("z", "Bb", "Bb.Top"),
                (if mixed { "s z" } else { "z" }, "Dd", "Dd.Top"),
            ] {
                step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa(a))], &[]);
                step(
                    &room,
                    own,
                    &[of],
                    vec![("Aa", aa(a)), (own, top(of))],
                    &["Aa"],
                );
            }
            let mut stood = 0;
            for (roots, text) in story {
                let cc = vec![
                    (
                        "Cc.One",
                        format!("{uses}use Bb.New\nfrom Bb.Top use d\n\npub x : N\nx = d\n"),
                    ),
                    ("Cc.Two", format!("{uses}{text}")),
                ];
                let lower = [
                    ("Aa", Vec::new()),
                    // (no step has made `Bb.New`)
                    (
                        "Bb",
                        [top("Bb.Top"), vec![("Bb.New", String::new())]].concat(),
                    ),
                    ("Dd", top("Dd.Top")),
                ];
                let handed = lower.into_iter().chain([("Cc", cc)]).collect();
                let c = step_as(&room, "Cc", roots, handed, &["Bb", "Dd"], false);
                let reaches_both = *roots == both && !text.is_empty();
                assert_eq!(c.accepted(), !(mixed && reaches_both), "{roots:?} {text}");
                assert!(mixed || c.first_attempt.is_none(), "{roots:?} {text}");
                stood = (c.stood.iter().filter(|it| it.ends_with(".Top"))).count();
            }
            assert!(mixed || stood >= 2, "what was held together stands");
        }
    }
    AS_TEXTS.set(&[]);
    STANDS_BELOW.set(false);
    LIB_NOW.set(LIB.to_string());
}

/// The same where the root over the one step has waited for an edit beneath it, and holds, while another root comes to import the other step's module.
#[test]
fn lists_are_held_together_also_beneath_a_root_that_holds_late() {
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    STANDS_BELOW.set(true);
    let uses = "from Lib use N, z, s\n";
    let top = |of| -> Library { vec![(of, format!("{uses}\npub d : N\nd = Aa.Top.a\n"))] };
    for mixed in [true, false] {
        let room = Room::new("together-late");
        let other = if mixed { "s z" } else { "z" };
        for (a, own, of) in [("z", "Bb", "Bb.Top"), (other, "Dd", "Dd.Top")] {
            let aa = vec![("Aa.Top", format!("{uses}\nabbrev pub a : N\na = {a}\n"))];
            step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
            step(&room, own, &[of], vec![("Aa", aa), (own, top(of))], &["Aa"]);
        }
        for two in ["", "", "from Dd.Top use d\n\npub y : N\ny = d\n"] {
            let one = format!("{uses}use Cc.Low\nfrom Bb.Top use d\n\npub x : N\nx = d\n");
            let low = format!("-- {}\n", two.len());
            let cc = vec![
                ("Cc.Low", low),
                ("Cc.One", one),
                ("Cc.Two", format!("{uses}{two}")),
            ];
            let lower = [
                ("Aa", Vec::new()),
                ("Bb", top("Bb.Top")),
                ("Dd", top("Dd.Top")),
            ];
            let handed = lower.into_iter().chain([("Cc", cc)]).collect();
            let roots = ["Cc.Low", "Cc.One", "Cc.Two"];
            let c = step_as(&room, "Cc", &roots, handed, &["Bb", "Dd"], false);
            assert_eq!(c.accepted(), !mixed || two.is_empty(), "{two}");
            assert!(mixed || c.first_attempt.is_none());
        }
    }
    STANDS_BELOW.set(false);
    LIB_NOW.set(LIB.to_string());
}

/// A root that was stopped has a line with no file, as a part has. It is none of the lower steps' modules: when it is mended, and comes in late over an import more, that import may have been
/// opened without its bodies.
#[test]
fn a_root_that_was_stopped_is_no_lower_module() {
    let room = Room::new("record-stopped");
    let b = lower(&room, "Bb", "z");
    let uses = "from Bb.Top use N, z\n";
    for (edit, stops) in [
        (0, "from Cc.Low use l\n\n= =\n"),
        (0, "from Cc.Low use l\n\n= =\n"),
        (1, "from Cc.Low use l\nfrom Cc.Far use f\n"),
    ] {
        let c = vec![
            ("Cc.Far", format!("{uses}\npub f : N\nf = z\n")),
            ("Cc.Low", format!("{uses}\npub l : N\nl = z\n-- {edit}\n")),
            (
                "Cc.Side",
                format!("{uses}from Cc.Far use f\n\npub s : N\ns = f\n-- {edit}\n"),
            ),
            ("Cc.Mid", format!("{uses}{stops}")),
            ("Cc.Top", "use Cc.Mid\n".to_string()),
        ];
        let roots: Vec<&str> = c.iter().map(|it| it.0).collect();
        let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Cc", c)];
        let c = step_as(&room, "Cc", &roots, handed, &["Bb"], false);
        let top = c.module("Cc.Top").expect("reported");
        assert_eq!(top.stopped.is_none(), edit == 1, "{}", brief(&c));
        assert!(c.first_attempt.is_none());
    }
}

/// Beneath an edit a lower module is left unread by a line of the other kind of run too, unless its file has been exchanged.
#[test]
fn a_lower_module_is_left_unread_by_a_line_that_is_lent() {
    AS_TEXTS.set(&["Aa"]);
    for (first, exchanged) in [(false, false), (true, false), (false, true), (true, true)] {
        let room = Room::new("record-lent-below");
        let aa: Library = vec![("Aa.Top", HEAD.into())];
        let file = room.0.join("Aa/Aa.Top.oantt");
        let [other, _] = [40_000_000, 50_000_000].map(|steps| {
            let _ = std::fs::remove_dir_all(room.0.join("Aa"));
            STEPS_NOW.set(Some(steps));
            step_as(
                &room,
                "Aa",
                &["Aa.Top"],
                vec![("Aa", aa.clone())],
                &[],
                false,
            );
            std::fs::read(&file).expect("written")
        });
        let unread = |holes: bool| {
            let cc = vec![("Cc.Top", format!("from Aa.Top use N\n-- {holes}\n"))];
            HOLES.set(holes);
            let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
            let made = step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false);
            HOLES.set(false);
            assert!(made.accepted() && made.first_attempt.is_none());
            made.unread
        };
        // (under the flag the record of the directory below lends its line at once)
        assert_eq!(unread(first), usize::from(first));
        if exchanged {
            std::fs::write(&file, other).expect("exchanged");
        }
        super::super::without_the_record(&room.0.join("Aa"));
        assert_eq!(unread(!first), usize::from(!exchanged));
        STEPS_NOW.set(None);
    }
    AS_TEXTS.set(&[]);
}

/// A lower module is read again once a file for it lies in the cache's own directory, where a visit looks first. A long name has its file in a folder of its own there.
#[test]
fn a_file_in_the_caches_own_directory_comes_before_the_one_below() {
    AS_TEXTS.set(&["Aa"]);
    for name in ["Aa.Top", format!("Aa.T{}", "o".repeat(130)).leak()] {
        let room = Room::new("record-own-first");
        let aa: Library = vec![(name, HEAD.into())];
        step_as(&room, "Aa", &[name], vec![("Aa", aa.clone())], &[], false);
        let unread = |edit: u8| {
            let cc = vec![("Cc.Top", format!("from {name} use N\n-- {edit}\n"))];
            let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
            let made = step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false);
            assert!(made.accepted() && made.first_attempt.is_none());
            made.unread
        };
        assert_eq!((unread(0), unread(1)), (0, 1));
        let at = |dir: &str| crate::session::FileBelow::Checked(name).place_in(&room.0.join(dir));
        std::fs::create_dir_all(at("Cc").parent().expect("in a folder")).expect("made");
        std::fs::copy(at("Aa"), at("Cc")).expect("copied");
        assert_eq!(unread(2), 0);
    }
    AS_TEXTS.set(&[]);
}

/// After `head`, a function `slow` that is dear to unfold and two ways to `P`; and a reader over `Bb.Top` that takes the axiom only if `slow` is unfolded before `zapp`.
fn dear_and_its_reader(head: &str) -> (String, Library) {
    let far = (0..30).fold("z".to_string(), |n, _| format!("(s {n})"));
    let dear = format!(
        "{head}abbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\nabbrev exp : N → N\nexp z = s z\nexp (s n) = dbl (exp n)\n\nabbrev run : N → N\nrun z = z\nrun (s n) = run n\n\nabbrev pub slow : N → N\nslow x = run (exp x)\n\npub data P : N → Type 0 where\n  mk : (n : N) → P n\n\npub proved : P (slow {far})\nproved = mk _\n\naxiom pub given : (n : N) → P n\n"
    );
    let reader = format!(
        "from Bb.Top use z, s, zapp, slow, P, proved, given\n\npub t : P (zapp slow {far})\nt = first_of (search proved steps 20000, search given)\n"
    );
    (dear, vec![("Cc.Top", reader)])
}

/// Checks `Cc.Top` in each of two states, over its kept directory and over an empty one. The two agree, and the states differ in the axioms.
fn kept_as_from_nothing(room: &Room, states: [&dyn Fn(&'static str) -> LibraryChecked; 2]) {
    let axioms = states.map(|check| {
        let _ = std::fs::remove_dir_all(room.0.join("New"));
        let (kept, new) = (check("Cc"), check("New"));
        let (of_kept, of_new) = (kept.axioms_rested_on(), new.axioms_rested_on());
        assert_eq!(of_kept, of_new, "{}", brief(&kept));
        of_new.len()
    });
    assert_ne!(axioms[0], axioms[1], "PREMISE");
}

/// A step orders a part's definitions otherwise than one check does. The file that was kept over the part goes when the library comes whole.
#[test]
fn a_file_kept_over_a_part_is_held_to_the_order_of_the_whole() {
    let head = format!("{HEAD}abbrev pub zapp : (N → N) → N → N\nzapp h x = h x\n\n");
    let (dear, cc) = dear_and_its_reader(&head);
    let aa = vec![("Aa.Top", dear)];
    let passed_on = "pub from Aa.Top use z, s, zapp, slow, P, proved, given\n";
    let bb = vec![("Bb.Top", passed_on.to_string())];
    let room = Room::new("record-order-of-a-part");
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let handed = vec![("Aa", aa.clone()), ("Bb", bb.clone())];
    step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    let check = |own, aa: Library, below: &[&str]| {
        let handed = vec![("Aa", aa), ("Bb", bb.clone()), ("Cc", cc.clone())];
        step_as(&room, own, &["Cc.Top"], handed, below, false)
    };
    let over_a_part = |own| check(own, Vec::new(), &["Bb"]);
    let whole = |own| check(own, aa.clone(), &["Aa", "Bb"]);
    kept_as_from_nothing(&room, [&over_a_part, &whole]);
}

/// A check's own kept file is held to the order of the parts that it compared. `Bb` comes to pass on `idle`, so more is carried, and `Aa.Dear` then stands above `Aa.App`.
#[test]
fn a_kept_file_goes_when_what_is_carried_lifts_a_part() {
    let head =
        "from Aa.Top use N, z, s\nfrom Aa.Two use two\n\nabbrev pub idle : N\nidle = two\n\n";
    let (dear, cc) = dear_and_its_reader(head);
    let one = "from Aa.Top use N, z\n\nabbrev pub one : N\none = z\n\nabbrev pub Fn : Type 0\nFn = N → N\n";
    let two = "from Aa.Top use N\nfrom Aa.One use one\n\nabbrev pub two : N\ntwo = one\n";
    let app =
        "from Aa.Top use N\nfrom Aa.One use Fn\n\nabbrev pub zapp : Fn → N → N\nzapp h x = h x\n";
    let below = [
        ("Aa.Top", HEAD),
        ("Aa.One", one),
        ("Aa.Two", two),
        ("Aa.App", app),
    ];
    let mut aa: Library = below.map(|(name, text)| (name, text.to_string())).into();
    aa.push(("Aa.Dear", dear));
    let room = Room::new("record-a-part-is-lifted");
    let roots = ["Aa.App", "Aa.Dear"];
    step(&room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
    let check = |own, more: &str| {
        let passed_on = format!(
            "pub from Aa.Top use z, s\npub from Aa.App use zapp\npub from Aa.Dear use slow, P, proved, given{more}\n"
        );
        let bb = vec![("Bb.Top", passed_on)];
        let handed = vec![("Aa", aa.clone()), ("Bb", bb.clone())];
        step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
        let handed = vec![("Aa", Vec::new()), ("Bb", bb), ("Cc", cc.clone())];
        step_as(&room, own, &["Cc.Top"], handed, &["Bb"], false)
    };
    kept_as_from_nothing(&room, [&|own| check(own, ""), &|own| check(own, ", idle")]);
}

/// Without the flag a root stands only over a file in the cache's own directory, though an earlier run judged its file below while it was no root.
#[test]
fn a_lower_steps_module_that_becomes_a_root_is_visited() {
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    AS_TEXTS.set(&["Aa"]);
    let room = Room::new("record-becomes-a-root");
    let aa: Library = vec![("Aa.Top", HEAD.into())];
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let stands = |roots: &[&str]| {
        let cc = vec![("Cc.Top", "from Aa.Top use N\n".to_string())];
        let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
        let made = step_as(&room, "Cc", roots, handed, &["Aa"], false);
        let aa = made.module("Aa.Top").expect("reported");
        matches!(aa.checked_file, Held(StandsAsJudged))
    };
    assert!(!stands(&["Cc.Top"]) && stands(&["Cc.Top"]));
    assert!(!stands(&["Cc.Top", "Aa.Top"]));
    AS_TEXTS.set(&[]);
}

/// A hashed file that is not read is held to its list all the same. Here the list is gone, and the step's sum has stayed.
#[test]
fn an_unread_file_wants_its_list() {
    let room = Room::new("list-gone");
    AS_TEXTS.set(&["Bb"]);
    let b = lower(&room, "Bb", "z");
    let accepted = |more: &str| {
        let c = vec![(
            "Cc.Top",
            format!("from Bb.Top use N, t\n\npub x : N\nx = t\n{more}"),
        )];
        let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Cc", c)];
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        c.module("Cc.Top").is_some_and(|m| m.all_admitted())
    };
    assert!(accepted("") && accepted("-- one\n"));
    let list = crate::session::FileBelow::Rests("Bb.Top").place_in(&room.0.join("Bb"));
    std::fs::remove_file(list).expect("written");
    assert!(!accepted("-- two\n"));
    AS_TEXTS.set(&[]);
}

/// Beneath an edit a hashed file's list is read when the file is first wanted.
#[test]
fn the_list_of_a_file_that_nothing_wants_is_not_read() {
    let room = Room::new("list-unread");
    STANDS_BELOW.set(true);
    let aa: Library = vec![("Aa.Top", HEAD.into())];
    let bb: Library = vec![
        (
            "Bb.Low",
            "from Aa.Top use N, z\n\npub l : N\nl = z\n".into(),
        ),
        (
            "Bb.Top",
            "pub from Aa.Top use N\n\npub t : N\nt = Bb.Low.l\n".into(),
        ),
    ];
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let handed = vec![("Aa", aa), ("Bb", bb.clone())];
    step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    let check = |more: &str, edit: usize| {
        let text = format!("from Bb.Top use N, t\n{more}\npub x : N\nx = t\n-- {edit}\n");
        let cc = vec![("Cc.Top", text)];
        let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc)];
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        (c.accepted(), c.first_attempt.is_none(), c.unread)
    };
    assert_eq!(
        [check("", 0), check("", 1)],
        [(true, true, 0), (true, true, 2)]
    );
    let list = crate::session::FileBelow::Rests("Bb.Low").place_in(&room.0.join("Bb"));
    std::fs::write(list, "").expect("written");
    assert_eq!(check("", 2), (true, true, 2));
    // (opened for its table alone)
    assert_eq!(check("use Bb.Low\n", 3), (false, false, 0));
    STANDS_BELOW.set(false);
}

/// Two steps of two states. A list that is spared is held to a file that comes, early or late, though nothing opens the file that the list is of.
#[test]
fn a_spared_list_that_nothing_opens_is_held_to_a_file_that_comes() {
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    STANDS_BELOW.set(true);
    let uses = "from Lib use N, z, s\n";
    let bb: Library = vec![("Bb.Top", format!("{uses}\npub d : N\nd = Aa.Top.a\n"))];
    let dd: Library = vec![
        ("Dd.Low", format!("{uses}\npub d : N\nd = Aa.Top.a\n")),
        (
            "Dd.Top",
            format!("{uses}from Dd.Low use d\n\npub e : N\ne = d\n"),
        ),
    ];
    let by_a_line = "from Bb.Top use d\n\npub y : N\ny = d\n";
    let by_a_path = "\npub y : N\ny = Bb.Top.d\n";
    for (mixed, comes) in [(false, by_a_path), (true, by_a_path), (true, by_a_line)] {
        let room = Room::new("spared-late");
        let other = if mixed { "s z" } else { "z" };
        for (a, own, of, lib) in [("z", "Bb", "Bb.Top", &bb), (other, "Dd", "Dd.Top", &dd)] {
            let aa = vec![("Aa.Top", format!("{uses}\nabbrev pub a : N\na = {a}\n"))];
            step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
            step(
                &room,
                own,
                &[of],
                vec![("Aa", aa), (own, lib.clone())],
                &["Aa"],
            );
        }
        for (edit, two) in ["", "", comes, comes].into_iter().enumerate() {
            let one = format!("use Dd.Top\n\n-- {edit}\n");
            let cc = vec![("Cc.One", one), ("Cc.Two", format!("{uses}{two}"))];
            let all = vec![
                ("Aa", Vec::new()),
                ("Bb", bb.clone()),
                ("Dd", dd.clone()),
                ("Cc", cc),
            ];
            let c = step_as(
                &room,
                "Cc",
                &["Cc.One", "Cc.Two"],
                all,
                &["Bb", "Dd"],
                false,
            );
            assert_eq!(c.accepted(), !mixed || two.is_empty(), "{edit} {two}");
        }
    }
    STANDS_BELOW.set(false);
    LIB_NOW.set(LIB.to_string());
}

/// A list that is gone and that no other list names is seen where the lists are compared, though nothing opens its file.
#[test]
fn a_list_that_nothing_names_is_seen_where_lists_are_compared() {
    let room = Room::new("list-gone-alone");
    STANDS_BELOW.set(true);
    let aa: Library = vec![("Aa.Top", HEAD.into())];
    let bb: Library = vec![
        (
            "Bb.Low",
            "from Aa.Top use N, z\n\npub l : N\nl = z\n".into(),
        ),
        (
            "Bb.Top",
            "use Bb.Low\npub from Aa.Top use N, z\n\npub t : N\nt = z\n".into(),
        ),
    ];
    let dd: Library = vec![(
        "Dd.Top",
        "from Aa.Top use N, z\n\npub d : N\nd = z\n".into(),
    )];
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    step(
        &room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", aa.clone()), ("Bb", bb.clone())],
        &["Aa"],
    );
    step(
        &room,
        "Dd",
        &["Dd.Top"],
        vec![("Aa", aa), ("Dd", dd.clone())],
        &["Aa"],
    );
    let starts_over = |two: &str, edit: usize| {
        let one = format!("from Bb.Top use N, t\n\npub x : N\nx = t\n-- {edit}\n");
        let cc = vec![("Cc.One", one), ("Cc.Two", two.to_string())];
        let handed = vec![
            ("Aa", Vec::new()),
            ("Bb", bb.clone()),
            ("Dd", dd.clone()),
            ("Cc", cc),
        ];
        let c = step_as(
            &room,
            "Cc",
            &["Cc.One", "Cc.Two"],
            handed,
            &["Bb", "Dd"],
            false,
        );
        c.first_attempt.is_some()
    };
    assert!(!starts_over("", 0) && !starts_over("", 1));
    let list = crate::session::FileBelow::Rests("Bb.Low").place_in(&room.0.join("Bb"));
    std::fs::write(list, "").expect("written");
    assert!(!starts_over("", 2));
    assert!(starts_over(
        "\npub y : Type 1\ny = let k = Dd.Top.d in Type 0\n",
        3
    ));
    STANDS_BELOW.set(false);
}

/// Beneath an edit a part that stands is not read. Its list is held to the others' all the same, where a file comes, early or late, with which no run has compared it.
#[test]
fn a_part_that_is_not_read_is_held_to_a_file_that_comes() {
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    STANDS_BELOW.set(true);
    let uses = "from Lib use N, z, s\n";
    let top = |of| -> Library { vec![(of, format!("{uses}\npub d : N\nd = Aa.Top.a\n"))] };
    let lower = [("Bb", "Bb.Top", None), ("Dd", "Dd.Top", Some("Aa.Top"))];
    for (mixed, two) in [
        (false, "from Bb.Top use d\n\npub y : N\ny = d\n"),
        (true, "from Bb.Top use d\n\npub y : N\ny = d\n"),
        (false, "\npub y : N\ny = Bb.Top.d\n"),
        (true, "\npub y : N\ny = Bb.Top.d\n"),
    ] {
        let room = Room::new("unread-part");
        let other = if mixed { "s z" } else { "z" };
        for (a, (own, of, shows)) in ["z", other].into_iter().zip(lower) {
            let aa = vec![("Aa.Top", format!("{uses}\nabbrev pub a : N\na = {a}\n"))];
            step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
            SHOWS.set(shows);
            step(&room, own, &[of], vec![("Aa", aa), (own, top(of))], &["Aa"]);
            SHOWS.set(None);
        }
        for (edit, two) in ["", "", "", two, two].into_iter().enumerate() {
            let one = format!("{uses}from Aa.Top use a\n\npub x : N\nx = a\n-- {edit}\n");
            let cc = vec![("Cc.One", one), ("Cc.Two", format!("{uses}{two}"))];
            let lower = lower.map(|(own, of, _)| (own, top(of)));
            let all = [("Aa", Vec::new()), ("Cc", cc)].into_iter().chain(lower);
            let roots = ["Cc.One", "Cc.Two"];
            let c = step_as(&room, "Cc", &roots, all.collect(), &["Bb", "Dd"], false);
            assert_eq!(c.accepted(), !mixed || two.is_empty(), "{edit} {two}");
            assert!(mixed || c.first_attempt.is_none(), "{edit} {two}");
            assert!(edit == 0 || edit > 2 || c.unread_parts > 0, "{edit}");
        }
    }
    STANDS_BELOW.set(false);
    LIB_NOW.set(LIB.to_string());
}

/// A part that stands outside the graph, and that no earlier run held to the others, enters for its list. Once all have been held together it stays out.
#[test]
fn a_part_that_stands_outside_the_graph_enters_for_its_list() {
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    STANDS_BELOW.set(true);
    let uses = "from Lib use N, z, s\n";
    let over = format!(
        "{uses}from Aa.Low use a\n\npub d : Id N a a\nd = refl\n\nabbrev pub e : N\ne = z\n"
    );
    let aa: Library = vec![
        ("Aa.Low", format!("{uses}\nabbrev pub a : N\na = z\n")),
        ("Aa.One", over.clone()),
        ("Aa.Two", over),
    ];
    let top = |of| -> Library { vec![(of, format!("{uses}\npub e : N\ne = z\n"))] };
    let room = Room::new("parts-outside");
    let roots = ["Aa.Low", "Aa.One", "Aa.Two"];
    step(&room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
    for (own, of, shown) in [("Bb", "Bb.Top", "Aa.One"), ("Dd", "Dd.Top", "Aa.Two")] {
        SHOWS.set(Some(shown));
        let handed = vec![("Aa", aa.clone()), (own, top(of))];
        step(&room, own, &[of], handed, &["Aa"]);
        SHOWS.set(None);
    }
    let cc = |n: &str| format!("{uses}from Aa.{n} use e\n\npub x : N\nx = e\n");
    let run = |roots: &[&str]| {
        let handed = vec![
            ("Aa", Vec::new()),
            ("Bb", top("Bb.Top")),
            ("Dd", top("Dd.Top")),
            ("Cc", vec![("Cc.One", cc("One")), ("Cc.Two", cc("Two"))]),
        ];
        let c = step_as(&room, "Cc", roots, handed, &["Bb", "Dd"], false);
        assert!(c.accepted(), "{}", brief(&c));
        c.unread_parts
    };
    run(&["Cc.One"]);
    run(&["Cc.Two"]);
    let both = ["Cc.One", "Cc.Two"];
    assert_eq!([run(&both) > 0, run(&both) > 0], [true, false]);
    STANDS_BELOW.set(false);
    LIB_NOW.set(LIB.to_string());
}

/// A copy of another output over the folder brings the part with `t`, and not the sum. `Cc.Low` stands over the old `t`, and the part is first read when the edit wants it.
#[test]
fn a_part_that_is_read_late_is_held_to_its_line() {
    let room = Room::new("part-read-late");
    lower_with_a_statement(&room, "s z");
    let then = files(&room.0.join("Bb"));
    let b = lower_with_a_statement(&room, "z");
    let run = |top: &str| {
        let low = "from Bb.X use N, z, Path, t\n\npub p : Path N t z\np = λ _. z\n";
        let c = vec![("Cc.Low", low.to_string()), ("Cc.Top", top.to_string())];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let c = step_as(&room, "Cc", &["Cc.Low", "Cc.Top"], handed, &["Bb"], false);
        let top = c.module("Cc.Top").expect("reported").accepted();
        (top, c.first_attempt.map(|it| it.module))
    };
    STANDS_BELOW.set(true);
    let kept = (run(""), files(&room.0.join("Cc")));
    assert_eq!(kept.0, (true, None));
    let lay = |dir: &str, (at, bytes): &(std::path::PathBuf, Vec<u8>)| {
        std::fs::write(room.0.join(dir).join(at), bytes).expect("written")
    };
    let stays = |at: &std::path::Path| at.ends_with("sum") || at.to_string_lossy().contains("Bb.X");
    (then.iter().filter(|it| !stays(&it.0))).for_each(|it| lay("Bb", it));
    // (for its items; and, with `Bb.Q`, which no line names, for its list alone)
    let bad =
        "from Bb.X use N, z, s, Path\nfrom Cc.Low use p\n\npub bad : Path N (s z) z\nbad = p\n";
    let listed = "use Cc.Low\nfrom Bb.Q use Q\n\npub R : Type 0\nR = Q\n";
    let after = [bad, listed].map(|top| {
        kept.1.iter().for_each(|it| lay("Cc", it));
        run(top)
    });
    STANDS_BELOW.set(false);
    let over = || Some("Aa.C".to_string());
    assert_eq!(after, [(false, over()), (true, over())]);
}

/// What parts say of the `mod` lines is kept for the next check. A child that is not `pub` stays so, also one that comes with another state of the lower steps.
#[test]
fn a_child_that_parts_tell_as_private_stays_private() {
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    let room = Room::new("lines-by-parts");
    let text = |name, is| format!("from Lib use N, z\n\nabbrev pub {name} : N\n{name} = {is}\n");
    let bb: Library = vec![("Bb.Top", "pub use Aa.Face as f\n".to_string())];
    for carried in ["Aa.Face.Kid.k", "Aa.Face.Hid.k"] {
        let aa = vec![
            ("Aa.Face", text("top", carried)),
            ("Aa.Face.Kid", text("k", "z")),
            ("Aa.Face.Hid", text("k", "z")),
        ];
        let roots = ["Aa.Face", "Aa.Face.Kid", "Aa.Face.Hid"];
        step(&room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
        let handed = vec![("Aa", aa), ("Bb", bb.clone())];
        step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
        for child in ["Kid", "Hid", "Kid", "Hid"] {
            let cc = vec![("Cc.Top", format!("use Aa.Face.{child}\n"))];
            let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc)];
            let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
            assert_eq!(c.accepted(), child == "Kid", "{carried} {}", brief(&c));
        }
    }
    LIB_NOW.set(LIB.to_string());
}

/// While a part or the folder of parts cannot be read, a check takes no child from them, and keeps and carries nothing. The next check goes by what the parts say.
#[test]
fn parts_that_cannot_be_read_leave_no_mark() {
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    let text = |name, is| format!("from Lib use N, z\n\nabbrev pub {name} : N\n{name} = {is}\n");
    let aa = vec![
        ("Aa.Face", text("top", "Aa.Face.Hid.k")),
        ("Aa.Face.Kid", text("k", "z")),
        ("Aa.Face.Hid", text("k", "Aa.Face.Kid.k")),
    ];
    let bb: Library = vec![("Bb.Top", text("b", "Aa.Face.top"))];
    for unread in ["Aa.Face.Hid.oantt", "Aa.Face.Kid.oantt", "long"] {
        for carries in [false, true] {
            let room = Room::new("unread");
            step(&room, "Aa", &["Aa.Face"], vec![("Aa", aa.clone())], &[]);
            let handed = vec![("Aa", aa.clone()), ("Bb", bb.clone())];
            step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
            let run = |child| {
                let cc = vec![("Cc.Top", format!("use Aa.Face.{child}\n"))];
                let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc)];
                step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], carries)
            };
            // (a file where a folder is wanted, or a folder where a file is)
            let (at, aside) = (room.0.join("Bb/carried").join(unread), room.0.join("x"));
            match unread {
                "long" => std::fs::write(&at, ""),
                _ => std::fs::rename(&at, &aside).and_then(|()| std::fs::create_dir(&at)),
            }
            .expect("changed");
            let first = run("Kid");
            match unread {
                "long" => std::fs::remove_file(&at),
                _ => std::fs::remove_dir(&at).and_then(|()| std::fs::rename(&aside, &at)),
            }
            .expect("changed back");
            let later = ["Kid", "Hid"].map(|child| run(child).accepted());
            let carried = matches!(first.carried, Some(Ok(_)));
            let all = (first.accepted(), carried, later);
            assert_eq!(all, (false, false, [true, false]), "{unread} {carries}");
        }
    }
    LIB_NOW.set(LIB.to_string());
}

/// `Aa.Unstated.M` comes in by a part's line. While the text above it cannot be read, nobody knows that it is private.
#[test]
fn a_step_that_cannot_read_a_mod_line_carries_nothing() {
    let text = |name, of| format!("from Aa.Nat use N\n\nabbrev pub {name} : N\n{name} = {of}\n");
    for read in [true, false] {
        let room = Room::new("line-unread");
        let aa = |up: &str| {
            vec![
                ("Aa.Nat", HEAD.to_string()),
                ("Aa.Unstated", up.to_string()),
                ("Aa.Unstated.M", text("x", "Aa.Nat.z")),
            ]
        };
        let up = "mod M\npub from Aa.Unstated.M use x\n";
        step(&room, "Aa", &["Aa.Unstated"], vec![("Aa", aa(up))], &[]);
        let zz = vec![("Zz.Q", text("q", "Aa.Unstated.x"))];
        SHOWS.set(Some("Zz.Q"));
        STATEMENTS_ALONE.set(true);
        step(
            &room,
            "Zz",
            &["Zz.Q"],
            vec![("Aa", aa(up)), ("Zz", zz)],
            &["Aa"],
        );
        SHOWS.set(None);
        STATEMENTS_ALONE.set(false);
        let handed = vec![
            ("Aa", aa(if read { up } else { WANTING })),
            ("Zz", Vec::new()),
            ("Bb", vec![("Bb.X", text("h", "Zz.Q.q"))]),
        ];
        let made = step(&room, "Bb", &["Bb.X"], handed, &["Aa", "Zz"]);
        assert!(made.accepted(), "{}", brief(&made));
        assert_eq!(
            matches!(made.carried, Some(Ok(_))),
            read,
            "{:?}",
            made.carried
        );
    }
}

/// A step that cannot list its own directory does not know which files of earlier runs lie there.
#[test]
fn a_step_that_cannot_list_its_directory_carries_nothing() {
    let room = Room::new("own-unlisted");
    std::fs::create_dir_all(room.0.join("Aa")).expect("made");
    std::fs::write(room.0.join("Aa/long"), "").expect("written");
    let handed = vec![("Aa", vec![("Aa.Nat", HEAD.to_string())])];
    let made = step(&room, "Aa", &["Aa.Nat"], handed, &[]);
    assert!(matches!(made.carried, Some(Err(_))), "{:?}", made.carried);
}

/// A comment comes into `Bb.Low`, and its step is run again. `Up.Top` lies over it, and holds only if no hash is stated for it and its plug-in lets it stand below.
#[test]
fn a_lower_module_holds_only_by_its_reads_and_its_plugins_leave() {
    for (hashed, leave) in [(false, true), (true, true), (false, false)] {
        let room = Room::new("lower-holds");
        let handed = |more: &str| {
            let text =
                |of: &str, name| format!("from {of} use N, v\n\npub {name} : N\n{name} = v\n");
            let up = text("Bb.Low", "u");
            vec![
                ("Aa", Vec::new()),
                (
                    "Bb",
                    vec![("Bb.Low", format!("{HEAD}pub v : N\nv = z\n{more}"))],
                ),
                ("Up", vec![("Up.Top", up)]),
                ("Cc", vec![("Cc.Top", "from Up.Top use u\n".to_string())]),
            ]
        };
        let step_with_no_hash = |own, root, more: &str, below: &[&str]| {
            step_as(&room, own, &[root], handed(more), below, false);
            let sum = crate::session::FileBelow::Sum.place_in(&room.0.join(own));
            std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
            std::fs::write(sum, "nothing").expect("written");
        };
        STANDS_BELOW.set(leave);
        step_with_no_hash("Bb", "Bb.Low", "", &[]);
        match hashed {
            true => _ = step(&room, "Up", &["Up.Top"], handed(""), &["Bb"]),
            false => step_with_no_hash("Up", "Up.Top", "", &["Bb"]),
        }
        let check = |more| step_as(&room, "Cc", &["Cc.Top"], handed(more), &["Bb", "Up"], false);
        assert!(check("").accepted());
        step_with_no_hash("Bb", "Bb.Low", "-- a comment\n", &[]);
        let c = check("-- a comment\n");
        STANDS_BELOW.set(false);
        let held = c.stood.iter().any(|it| it == "Up.Top");
        assert!(c.accepted() && held == (leave && !hashed), "{}", brief(&c));
    }
}

/// What an archive with no hashes may hold is in no key. A root stands when that changes; a module whose file is held no longer is made again.
#[test]
fn an_archive_with_no_hashes_goes_by_the_heads_of_its_files() {
    archive::over_archives(&[|| {
        let room = Room::new("no-hashes");
        let of = |name: &'static str| vec![(name, HEAD.to_string())];
        let cc = vec![("Cc.Top", "from Bb.Top use N\n".to_string())];
        let handed = [
            ("Aa", vec![]),
            ("Bb", of("Bb.Top")),
            ("Gg", of("Gg.Top")),
            ("Cc", cc),
        ];
        for (own, root) in [("Bb", "Bb.Top"), ("Gg", "Gg.Top")] {
            step_as(&room, own, &[root], handed.to_vec(), &[], false);
            let sum = crate::session::FileBelow::Sum.place_in(&room.0.join(own));
            std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
            std::fs::write(sum, "nothing").expect("written");
        }
        let runs = [["Bb", "Gg"], ["Bb", "Gg"], ["Bb", "Gg=Zz"], ["Bb=Zz", "Gg"]].map(|below| {
            let c = step_as(&room, "Cc", &["Cc.Top"], handed.to_vec(), &below, false);
            let made = c.module("Bb.Top").expect("reported").file_written;
            (
                c.accepted() && c.stood.iter().any(|it| it == "Cc.Top"),
                made,
            )
        });
        assert_eq!(runs[1..], [(true, false), (true, false), (true, true)]);
    }]);
}

/// A step's file that was written over parts is not asked how names are written, so it stands when a table comes. But not once it lies in a folder that is no step's.
#[test]
fn a_table_unseats_a_steps_file_only_where_it_is_no_steps_any_more() {
    let hid = "from Ab.Top use N\n\npub data T : Type 0 where\n  t0 : N → T\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\n◌≡◌ a b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
               pub P : T → T\nP x = x\n\npub law : (x : T) → P x ≡ x\nunfolding P\nlaw x = λ _. x\n\n\
               abbrev pub G : (R : T → T → Type 0) (a b : T) → Type 0\nG R a b = R (P a) (P b)\n\nabbrev pub H : (R : T → T → Type 0) (a b : T) → Type 0\nH R a b = R a (P b)\n";
    let main = "from Bb.Up use T, law, G, H\nuse Ab.Top\n\nabbrev pub first : (R : T → T → Type 0) (a b : T) → H R a b → G R a b\nfirst R a b h = rw law h\n";
    let up = "pub from Bb.Up.Hid use T, ◌≡◌, law, G, H\n";
    let of = |texts: &[(&'static str, &str)]| {
        Vec::from_iter(texts.iter().map(|it| (it.0, it.1.to_string())))
    };
    let (aa, ab) = (
        of(&[("Aa.Top", HEAD)]),
        of(&[("Ab.Top", "pub from Aa.Top use N\n")]),
    );
    let bb = of(&[("Bb.Up", up), ("Bb.Up.Hid", hid), ("Bb.Main", main)]);
    let row = crate::passes::Row {
        module: "Bb.Up.Hid".into(),
        item: Some("P".into()),
        holder: "face.F".into(),
        private_to: None,
        unfoldable: false,
        gives_its_levels: false,
        spelling: "P".into(),
    };
    STANDS_BELOW.set(true);
    for (goes, below) in [
        (false, &["Bb"][..]),
        (true, &["Bb"]),
        (false, &["Px=Bb", "Bb"]),
    ] {
        let room = Room::new("table-over-a-step");
        step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
        let (a, b) = (("Aa", aa.clone()), ("Ab", ab.clone()));
        step(
            &room,
            "Ab",
            &["Ab.Top"],
            vec![a.clone(), b.clone()],
            &["Aa"],
        );
        let over_parts = vec![("Aa", vec![]), b.clone(), ("Bb", bb.clone())];
        step(&room, "Bb", &["Bb.Main"], over_parts, &["Ab"]);
        let stands = |below: &[&str]| {
            let cc = ("Cc", of(&[("Cc.Top", "from Bb.Main use first\n")]));
            let handed = vec![a.clone(), b.clone(), ("Bb", bb.clone()), cc];
            let c = step_as(&room, "Cc", &["Cc.Top"], handed, below, false);
            c.stood.iter().any(|it| it == "Bb.Main")
        };
        assert!(!stands(&["Bb"]) && stands(&["Bb"]));
        std::fs::create_dir_all(room.0.join("Px")).expect("made");
        std::fs::copy(
            room.0.join("Bb/Bb.Main.oantt"),
            room.0.join("Px/Bb.Main.oantt"),
        )
        .expect("copied");
        if goes {
            std::fs::remove_dir_all(room.0.join("Bb/carried")).expect("it was there");
        }
        PASSES.set(vec![crate::passes::Table::Bytes(
            crate::passes::table([row.clone()]).into(),
        )]);
        assert_eq!(stands(below), !goes && below.len() == 1);
        PASSES.set(Vec::new());
    }
    STANDS_BELOW.set(false);
}

/// A walk of edits over three steps: `Aa` comes as parts, `Bb` as files of which no hash is stated, and `Cc` is checked over them with the record, without it, and from nothing.
/// `Bb` is mostly made again after an edit. It gives the number of runs in which a module of `Bb` was visited and one above it was not.
fn walk_over_a_plain_step(start: u64, steps: usize) -> usize {
    let room = Room::new(&format!("plain-walk-{start}"));
    let aa = vec![("Aa.Top", format!("{HEAD}abbrev pub t : N\nt = z\n"))];
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let face: Library = vec![("Ab.Top", "pub from Aa.Top use N, z, s, Path, t\n".into())];
    let both = vec![("Aa", aa), ("Ab", face.clone())];
    step(&room, "Ab", &["Ab.Top"], both, &["Aa"]);
    let head = "from Ab.Top use N, z, s, Path, t\n";
    let low = |v: &str, w: &str, end: &str| {
        format!("{head}\npub v : N\nv = {v}\n\nabbrev pub w : N\nw = {w}\n{end}")
    };
    let lows = || {
        let ends = ["", "", "\naxiom pub ax : N\n", "\npub bad : N\nbad = N\n"];
        let ws = ["z", "t", "let n = z in n", "s z"];
        (0..8)
            .map(|n| low(["z", "s z"][n % 2], ws[n / 2], ends[n * 3 % 4]))
            .collect::<Vec<_>>()
    };
    let reads = |of: &str| {
        format!("{head}from {of} use v, w\n\npub m : N\nm = v\n\npub p : Path N w z\np = λ _. z\n")
    };
    let names = |of: &str| format!("{head}from {of} use m\n\npub m2 : N\nm2 = m\n");
    let covers = "pub Bb : record { Low : record { v : Type 1 } }\nBb = record { Low = record { v = Type 0 } }\n";
    let tree: Vec<(&'static str, Vec<String>)> = vec![
        ("Bb.Low", lows()),
        ("Bb.Two", lows()),
        (
            "Bb.Row",
            ["Low", "Two"]
                .map(|of| format!("pub use Bb.{of} as R\n"))
                .to_vec(),
        ),
        (
            "Bb.Mid",
            vec![reads("Bb.Low"), reads("Bb.Two"), reads("Bb.Row.R")],
        ),
        (
            "Bb.Up",
            vec![
                names("Bb.Mid"),
                format!("{}-- a comment\n", names("Bb.Mid")),
            ],
        ),
        (
            "Bb.Fill",
            vec![
                "filled: x : Ab.Top.N = Bb.Up.m2".into(),
                "filled: x : Ab.Top.N = Bb.Low.v".into(),
            ],
        ),
        (
            "Cc.Over",
            vec![format!(
                "{head}from Bb.Up use m2\nfrom Bb.Fill use x\n\npub o : N\no = m2\n\npub q : N\nq = x\n"
            )],
        ),
        ("Cc.Sees", vec![reads("Bb.Low"), reads("Bb.Row.R")]),
        (
            "Cc.In",
            vec!["pub u : Type 1\nu = Type 0\n".into(), covers.into()],
        ),
        (
            "Cc.Path",
            vec!["from Cc.In use *\n\npub a : Type 1\na = let k = Bb.Low.v in Type 0\n".into()],
        ),
        (
            "Cc.Top",
            vec![format!(
                "{head}from Cc.Over use o\nfrom Cc.Sees use m\n\npub top : N\ntop = o\n\npub too : N\ntoo = m\n"
            )],
        ),
    ];
    let mut now: Vec<usize> = vec![0; tree.len()];
    let mut state = start;
    let mut next = |below: usize| {
        state = (state.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
        (state >> 33) as usize % below
    };
    let edited = [0, 0, 0, 1, 1, 2, 3, 4, 5, 7, 8];
    let mut met = 0;
    STANDS_BELOW.set(true);
    for n in 0..steps {
        for _ in 0..usize::from(n > 0) * (1 + next(3)) {
            let at = edited[next(edited.len())];
            now[at] = next(tree[at].1.len());
        }
        let of = |library: &str| -> Library {
            let its = tree
                .iter()
                .zip(&now)
                .filter(|(it, _)| it.0.starts_with(library));
            its.map(|(it, &at)| (it.0, it.1[at].clone())).collect()
        };
        let handed = |own: bool| {
            let all = [
                ("Aa", Vec::new()),
                ("Ab", face.clone()),
                ("Bb", of("Bb")),
                ("Cc", of("Cc")),
            ];
            all[..3 + usize::from(own)].to_vec()
        };
        let roots = |library: &str| -> Vec<&str> { of(library).iter().map(|it| it.0).collect() };
        if n % 7 != 6 {
            step_as(&room, "Bb", &roots("Bb"), handed(false), &["Ab"], false);
            let sum = crate::session::FileBelow::Sum.place_in(&room.0.join("Bb"));
            std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
            std::fs::write(sum, "nothing").expect("written");
        }
        let _ = std::fs::remove_dir_all(room.0.join("Fresh"));
        let _ = std::fs::remove_file(room.0.join("Twin").join(crate::judged::FILE));
        let [kept, twin, fresh] = ["Cc", "Twin", "Fresh"]
            .map(|own| step_as(&room, own, &roots("Cc"), handed(true), &["Ab", "Bb"], false));
        let told = |c: &LibraryChecked| {
            let of = |m: &crate::session::ModuleReport| {
                let amiss = m
                    .decls
                    .iter()
                    .filter(|d| d.status != crate::session::Status::Admitted);
                let amiss: Vec<String> = amiss
                    .map(|d| format!("{} {:?}", d.name, d.status))
                    .collect();
                (
                    m.name.clone(),
                    m.verdict(),
                    amiss,
                    m.stopped.is_some(),
                    rested_on(c, &m.name),
                )
            };
            let mut all: Vec<_> = c.modules.iter().map(of).collect();
            all.sort_by(|a, b| a.0.cmp(&b.0));
            format!("{all:?} {}", c.accepted())
        };
        let idle = |c: &LibraryChecked| -> std::collections::BTreeSet<String> {
            c.opened_for_nothing
                .iter()
                .map(|m| m.name.clone())
                .collect()
        };
        assert_eq!(told(&kept), told(&fresh), "from {start}, step {n}: {now:?}");
        assert_eq!(told(&kept), told(&twin), "from {start}, step {n}: {now:?}");
        assert!(
            idle(&kept).is_subset(&idle(&twin)),
            "from {start}, step {n}: {now:?} {:?} {:?}",
            idle(&kept),
            idle(&twin)
        );
        let stood = |name: &str| kept.stood.iter().any(|it| it == name);
        met += usize::from(stood("Bb.Up") && !stood("Bb.Low") && kept.module("Bb.Low").is_some());
    }
    STANDS_BELOW.set(false);
    met
}

#[test]
fn a_walk_over_a_plain_step_says_what_a_fresh_run_says() {
    assert!(walk_over_a_plain_step(1, 30) > 0);
}

#[test]
#[ignore = "it takes minutes of processor time: run it after a change to crates/antt-elab/src/session/standing/above.rs"]
fn longer_walks_over_a_plain_step_say_what_a_fresh_run_says() {
    std::thread::scope(|scope| {
        let walks: Vec<_> = (2..14)
            .map(|start| scope.spawn(move || walk_over_a_plain_step(start, 120)))
            .collect();
        let ended: Vec<_> = walks.into_iter().map(|walk| walk.join().ok()).collect();
        assert!(ended.iter().all(Option::is_some), "{ended:?}");
        eprintln!("{ended:?}");
    });
}

type Lying = std::collections::BTreeMap<PathBuf, (Vec<u8>, std::time::SystemTime)>;

/// All that lies under `dir`, with its date.
fn lying_in(dir: &Path) -> Lying {
    let mut all = Lying::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(dir) = todo.pop() {
        for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let (path, meta) = (entry.path(), entry.metadata().expect("it lies there"));
            match meta.is_dir() {
                true => todo.push(path),
                false => {
                    let when = meta.modified().expect("a date");
                    all.insert(path.clone(), (std::fs::read(&path).expect("read"), when));
                }
            }
        }
    }
    all
}

/// `dir` holds `these` and nothing else.
fn lay(dir: &Path, these: &Lying) {
    let _ = std::fs::remove_dir_all(dir);
    for (path, (bytes, _)) in these {
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("made");
        std::fs::write(path, bytes).expect("written");
    }
}

/// A step is killed between two of its writes, at each place, and is made again. The check above goes by what was left, and says what a check from nothing says.
/// (The folder of parts comes whole, or is gone: it is written aside, and what lay there goes first.)
#[test]
fn a_step_that_was_killed_between_two_writes_and_made_again_is_as_if_it_was_not() {
    let room = Room::new("killed");
    let both_steps = |t: &str| {
        let aa = vec![("Aa.Top", format!("{HEAD}abbrev pub t : N\nt = {t}\n"))];
        step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
        let bb: Library = vec![
            (
                "Bb.Low",
                format!("from Aa.Top use N, z, s\n\nabbrev pub l : N\nl = {t}\n"),
            ),
            (
                "Bb.Top",
                format!(
                    "pub from Aa.Top use N, z, Path\nfrom Aa.Top use s\nfrom Bb.Low use l\n\nabbrev pub w : N\nw = l\n\npub is : Path N l ({t})\nis = λ _. l\n"
                ),
            ),
        ];
        let handed = vec![("Aa", aa), ("Bb", bb.clone())];
        let made = step(&room, "Bb", &["Bb.Low", "Bb.Top"], handed, &["Aa"]);
        assert!(matches!(made.carried, Some(Ok(_))), "{}", brief(&made));
        bb
    };
    let bb = both_steps("z");
    let text = "from Bb.Top use N, z, Path, w\n\npub c : Path N w z\nc = λ _. z\n";
    stands(&room, text, &[("Bb", &bb)]);
    stands(&room, text, &[("Bb", &bb)]);
    let (own, cc) = (room.0.join("Bb"), room.0.join("Cc"));
    let (was, above) = (lying_in(&own), lying_in(&cc));
    let bb = both_steps("s z");
    let now = lying_in(&own);
    let parts = own.join("carried");
    let is_new = |path: &&PathBuf| was.get(*path).is_none_or(|it| it.0 != now[*path].0);
    let mut written: Vec<&PathBuf> = now
        .keys()
        .filter(is_new)
        .filter(|it| !it.starts_with(&parts))
        .collect();
    written.sort_by_key(|path| now[*path].1);
    assert!(written.len() >= 2, "{written:?}");
    for (killed_at, parts_are) in
        (0..=written.len()).flat_map(|k| [(k, "old"), (k, "gone"), (k, "new")])
    {
        let mut left = was.clone();
        for path in &written[..killed_at] {
            left.insert((*path).clone(), now[*path].clone());
        }
        left.retain(|path, _| !path.starts_with(&parts) || parts_are == "old");
        if parts_are == "new" {
            left.extend(
                now.iter()
                    .filter(|(path, _)| path.starts_with(&parts))
                    .map(|(p, it)| (p.clone(), it.clone())),
            );
        }
        lay(&own, &left);
        lay(&cc, &above);
        both_steps("s z");
        let parts_in = |all: &Lying| -> Vec<(PathBuf, Vec<u8>)> {
            let parts = all.iter().filter(|(path, _)| path.starts_with(&parts));
            parts
                .map(|(path, it)| (path.clone(), it.0.clone()))
                .collect()
        };
        assert!(
            parts_in(&lying_in(&own)) == parts_in(&now),
            "{killed_at} writes, the parts {parts_are}: made again, the step leaves other parts"
        );
        stands(&room, text, &[("Bb", &bb)]);
    }
}

/// The file of a step's own module reached another library, and no longer does. It cannot be judged apart, and over parts not in the session either, so it is made again, and a refusal that it states goes.
#[test]
fn a_file_that_reaches_other_libraries_than_its_module_is_made_again_over_parts() {
    let e: Library = vec![("Ee.Top", "pub data T : Type 0 where\n  e : T\n".to_string())];
    let over_e = format!(
        "from Ee.Top use T, e\n\n{HEAD}k : T → N\nk _ = s z\n\nabbrev pub t : N\nt = k e\n"
    );
    let alone = format!("{HEAD}abbrev pub t : N\nt = z\n");
    let b = "pub from Aa.Top use N, z, t, Path\n\npub y : Path N t z\ny = λ _. z\n";
    let b: Library = vec![("Bb.Top", b.to_string())];
    for carries in [false, true] {
        let room = Room::new("record-reaches");
        step(&room, "Ee", &["Ee.Top"], vec![("Ee", e.clone())], &[]);
        let made = [&over_e, &alone].map(|text| {
            let a: Library = vec![("Aa.Top", text.clone())];
            let handed = vec![("Ee", e.clone()), ("Aa", a.clone())];
            step(&room, "Aa", &["Aa.Top"], handed, &["Ee"]);
            let handed = vec![("Ee", Vec::new()), ("Aa", a), ("Bb", b.clone())];
            step_as(&room, "Bb", &["Bb.Top"], handed, &["Aa"], carries).accepted()
        });
        assert_eq!(made, [false, true], "carries: {carries}");
    }
}

/// A text that keeps its imports calls no leaf unused while it has a given child. So its file goes with the last of them.
#[test]
fn the_file_of_a_text_goes_with_its_last_given_child() {
    let top = "from Aa.Nat use N, one, z\n\npub p : N\np = one\n".to_string();
    let kid = "from Aa.Nat use N, z\n\npub k : N\nk = z\n".to_string();
    let room = Room::new("record-last-child");
    step(&room, "Aa", &["Aa.Nat"], vec![("Aa", aa(AA_NAT))], &[]);
    KEEPS.set(true);
    let told = [true, false].map(|with_a_child| {
        let mut b: Library = vec![("Bb.P", top.clone())];
        b.extend(with_a_child.then(|| ("Bb.P.K", kid.clone())));
        let roots: Vec<&str> = b.iter().map(|(name, _)| *name).collect();
        let handed = vec![("Aa", aa(AA_NAT)), ("Bb", b.clone())];
        let made = step(&room, "Bb", &roots, handed, &["Aa"]);
        made.module("Bb.P").expect("reported").unused.len()
    });
    KEEPS.set(false);
    assert_eq!(told, [0, 1]);
}

/// The files of a step's folder. The part of one module cannot be opened the first so many times.
#[derive(Debug)]
struct Flaky(PathBuf, &'static str, std::sync::atomic::AtomicUsize);

impl crate::session::Archive for Flaky {
    fn open(&self, file: FileBelow<'_>) -> std::io::Result<(u64, Box<dyn std::io::Read + '_>)> {
        use std::sync::atomic::Ordering::SeqCst;
        let fails = || (self.2.try_update(SeqCst, SeqCst, |n| n.checked_sub(1))).is_ok();
        if matches!(file, FileBelow::Part(name) if name == self.1) && fails() {
            return Err(std::io::ErrorKind::TimedOut.into());
        }
        let bytes = std::fs::read(file.place_in(&self.0))?;
        Ok((bytes.len() as u64, Box::new(std::io::Cursor::new(bytes))))
    }
    fn parts(&self) -> Vec<String> {
        let all = files(&self.0.join("carried")).into_iter();
        all.filter_map(|it| Some(it.0.to_str()?.strip_suffix(".oantt")?.to_string()))
            .collect()
    }
}

/// `below`, through [`Flaky`] if it is `Bb`'s folder.
pub(super) fn flaky(below: Below, (of, times): (&'static str, usize)) -> Below {
    if !below.dir.ends_with("Bb") {
        return below;
    }
    let archive = Flaky(below.dir.clone(), of, times.into());
    Below {
        dir: below.dir.join("archive"),
        archive: Some(Arc::new(archive)),
        ..below
    }
}

/// A read ahead that fails is told to nobody and made again. A copy that can never be read is not passed over, and a private child stays private.
#[test]
fn a_read_ahead_that_fails_is_made_again() {
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    let text = |name, is| format!("from Lib use N, z\n\nabbrev pub {name} : N\n{name} = {is}\n");
    let aa = vec![
        ("Aa.Face", text("top", "Aa.Face.Hid.k")),
        ("Aa.Face.Kid", text("k", "z")),
        ("Aa.Face.Hid", text("k", "Aa.Face.Kid.k")),
    ];
    let room = Room::new("flaky");
    step(&room, "Aa", &["Aa.Face"], vec![("Aa", aa.clone())], &[]);
    let [bb, dd] = [("Bb", "Bb.Top"), ("Dd", "Dd.Top")].map(|(own, top)| {
        let it: Library = vec![(top, text("b", "Aa.Face.top"))];
        let handed = vec![("Aa", aa.clone()), (own, it.clone())];
        step(&room, own, &[top], handed, &["Aa"]);
        (own, it)
    });
    let run = |child: &str, below: &[&str], fails: (&'static str, usize)| {
        // (`Cc.First` leads to the parts by lines alone, so they are read ahead of the first look at them)
        let first = ("Cc.First", "from Bb.Top use b\n".to_string());
        let cc = vec![first, ("Cc.Top", format!("use Aa.Face.{child}\n"))];
        let handed = vec![("Aa", Vec::new()), bb.clone(), dd.clone(), ("Cc", cc)];
        _ = std::fs::remove_dir_all(room.0.join("Cc"));
        FLAKY.set(Some(fails));
        DRAWS.set(Some(1));
        let c = step(&room, "Cc", &["Cc.First", "Cc.Top"], handed, below);
        DRAWS.set(None);
        FLAKY.set(None);
        (c.accepted(), matches!(c.carried, Some(Ok(_))))
    };
    for below in [&["Bb"][..], &["Bb", "Dd"]] {
        for fails in ["Aa.Face", "Aa.Face.Hid"] {
            let by_times = |child| [0, 2, 99].map(|times| run(child, below, (fails, times)));
            let kid = [(true, true), (true, true), (false, false)];
            assert_eq!(by_times("Kid"), kid, "{fails}");
            assert!(by_times("Hid").iter().all(|it| !it.0), "{fails}");
        }
    }
    LIB_NOW.set(LIB.to_string());
}
