// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The roots that wait above an edit. [`World::run`] holds each root that is not visited to a visit, which must take its file, and to a fresh run.

use super::*;

/// A chain over `Low`. `Mid` names `v` and does not unfold it; `Top` reads `Mid` alone; `Sees` goes by the body of `w`.
const LOW: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub v : N\nv = z\n\nabbrev pub w : N\nw = z\n";
const MID: &str = "from Low use N, v\n\npub m : N\nm = v\n";
const TOP: &str = "from Mid use m\nfrom Low use N\n\npub t : N\nt = m\n";
const SEES: &str = "from Low use N, z, w\n\npub p : Id N w z\np = refl\n";
const CHAIN: [&str; 4] = ["Low", "Mid", "Top", "Sees"];

fn chain(test: &str) -> World {
    let w = World::memory(
        test,
        &[("Low", LOW), ("Mid", MID), ("Top", TOP), ("Sees", SEES)],
    );
    w.settle(&CHAIN);
    w
}

/// An edit stops at the modules that read nothing which it moves. What holds is not read beneath a later edit.
#[test]
fn an_edit_stops_where_nothing_that_was_read_has_moved() {
    let mut w = chain("above-stops");
    w.set("Low", &LOW.replace("v = z", "v = s z"));
    let c = w.run_under(&CHAIN, plainly);
    assert_eq!(c.stood, ["Mid", "Top", "Sees"]);
    assert_eq!(w.run(&CHAIN), all(&CHAIN, Stands));
    w.set("Low", &LOW.replace("w = z", "w = s z"));
    w.set("Top", &format!("{TOP}-- a comment\n"));
    let c = w.run_under(&CHAIN, plainly);
    assert_eq!((of(&told(&c), "Sees"), c.unread), (Refused, 1));
    assert!(c.first_attempt.is_none());
}

/// A run that was asked for `Low` alone has renewed its line. The lines above were not made over that one.
#[test]
fn nothing_holds_over_a_line_that_another_run_has_renewed() {
    let mut w = chain("above-renewed");
    w.set("Low", &LOW.replace("w = z", "w = s z"));
    w.run(&["Low"]);
    let said = w.run(&CHAIN);
    assert!(
        of(&said, "Sees") == Refused && kept(of(&said, "Mid")),
        "{said:?}"
    );
}

/// `Mid` comes to import a module more: what stands above holds, unless it now reaches another library. `Mid` loses the import: all above is visited, also where a run for `Mid` alone came first.
#[test]
fn an_import_that_comes_or_goes_beneath() {
    let named = |text: &str| text.replace("from ", "from l.");
    let (mid, top) = (named(MID), named(TOP));
    let over = "from l.Top use t\nfrom l.Low use N\n\npub o : N\no = t\n";
    let roots = ["l.Low", "l.More", "x.Else", "l.Mid", "l.Top", "l.Over"];
    let texts = [LOW, D, D, &mid, &top, over];
    let mut w = World::memory(
        "above-imports",
        &roots.into_iter().zip(texts).collect::<Vec<_>>(),
    );
    w.settle(&roots);
    let with = |module: &str| format!("from {module} use U, u\n{mid}\nk : U\nk = u\n");
    for (text, alone, held) in [
        (with("l.More"), false, true),
        (mid.clone(), false, false),
        (with("l.More"), false, true),
        (mid.clone(), true, false),
        (with("x.Else"), false, false),
    ] {
        w.set("l.Mid", &text);
        if alone {
            w.run(&["l.Mid"]);
        }
        let said = w.run(&roots);
        let above = ["l.Top", "l.Over"].map(|name| stands(of(&said, name)));
        assert_eq!(above, [held; 2], "{text}: {said:?}");
    }
}

/// An import that comes is no loss, also if its module is new.
#[test]
fn a_new_module_beneath_unseats_nothing() {
    let named = |text: &str| text.replace("from ", "from l.");
    let texts = [
        ("l.Low", LOW),
        ("l.Mid", &named(MID)),
        ("l.Top", &named(TOP)),
    ];
    let mut w = World::memory("above-new", &texts);
    w.settle(&["l.Low", "l.Mid", "l.Top"]);
    w.set("l.New", D);
    w.set(
        "l.Mid",
        &format!("from l.New use U, u\n{}\nk : U\nk = u\n", named(MID)),
    );
    let c = w.run_under(&["l.Low", "l.New", "l.Mid", "l.Top"], plainly);
    assert_eq!(c.stood, ["l.Top"]);
}

/// Nothing is fetched for a line that may be stale. `M` looked at `Q`, which is no root, through a row of `Face`. One edit points the row elsewhere and breaks `Q`.
#[test]
fn a_module_that_is_no_root_is_not_fetched_for_a_root_that_waits() {
    let q = "pub x : Type 1\nx = Type 0\n";
    let m = "from l.Face.R use x\n\npub m : Type 1\nm = x\n";
    let texts = [
        ("l.Q", q),
        ("l.Q2", q),
        ("l.Face", "pub use l.Q as R\n"),
        ("l.M", m),
    ];
    for roots in [&["l.Face", "l.M"][..], &["l.M"]] {
        let mut w = World::memory("above-stale", &texts);
        w.settle(roots);
        w.set("l.Face", "pub use l.Q2 as R\n");
        w.set("l.Q", "pub x : Type 0\nx = Type 0\n");
        let c = w.run_under(roots, plainly);
        assert!(c.accepted() && c.opened_for_nothing.is_empty());
    }
}

/// Two rows change places, and no import comes or goes. `M` goes through one of them, by a leaf that it does not use, to a child that is broken behind the other.
#[test]
fn a_row_that_comes_to_denote_another_module_unseats_what_goes_through_it() {
    let face = |a: &str, b: &str| format!("pub use l.P as {a}\npub use l.Q as {b}\n");
    let (x, broken) = (
        "pub x : Type 1\nx = Type 0\n",
        "pub x : Type 0\nx = Type 0\n",
    );
    let texts = [
        ("l.P", "pub mod C\n"),
        ("l.P.C", x),
        ("l.Q", "pub mod C\n"),
        ("l.Q.C", broken),
        ("l.Face", &face("R", "S")),
        ("l.M", "from l.Face.R.C use x\n"),
    ];
    let mut w = World::memory("above-rows", &texts);
    let roots = ["l.P", "l.P.C", "l.Q", "l.Face", "l.M"];
    w.settle(&roots);
    w.set("l.Face", &face("S", "R"));
    assert!(!w.run_under(&roots, plainly).accepted());
}

/// A note of `user.Main` shows a name that is out of its reach. A module two imports down comes to pass that name on.
#[test]
fn a_note_follows_what_a_module_further_down_passes_on() {
    let home = "pub data T : Type 0 where\n  t0 : T\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\n◌≡◌ a b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
                pub P : T → T\nP x = x\n\npub law : (x : T) → P x ≡ x\nunfolding P\nlaw x = λ _. x\n";
    let shapes = "pub from home.A use T, ◌≡◌, law, P\nuse home.A as A\n\nabbrev pub G : (R : T → T → Type 0) (a b : T) → Type 0\nG R a b = R (A.P a) (A.P b)\n\n\
                  abbrev pub H : (R : T → T → Type 0) (a b : T) → Type 0\nH R a b = R a (A.P b)\n";
    let main = "from face.S use T, law, G, H\nfrom face.More use other\n\nabbrev k : T\nk = other\n\n\
                abbrev first : (R : T → T → Type 0) (a b : T) → H R a b → G R a b\nfirst R a b h = rw law h\n";
    let deep = "from home.A use T, t0\n\npub d : T\nd = t0\n";
    let laid = [
        ("home/antt-project.json", r#"{"name": "home", "src": "."}"#),
        (
            "face/antt-project.json",
            r#"{"name": "face", "src": ".", "mounts": {"home": "../home"}}"#,
        ),
        (
            "antt-project.json",
            r#"{"name": "user", "src": "user", "mounts": {"face": "face"}}"#,
        ),
        ("home/Lib.antt", "pub mod A\n"),
        ("home/A.antt", home),
        ("face/Lib.antt", "pub mod S\npub mod More\npub mod D\n"),
        ("face/S.antt", shapes),
        (
            "face/More.antt",
            "from home.A use T\nfrom face.D use d\n\npub other : T\nother = d\n",
        ),
        ("face/D.antt", deep),
        ("user/Lib.antt", "pub mod Main\n"),
        ("user/Main.antt", main),
    ];
    let mut w = World::disk("above-written", "antt-project.json", "user", &laid);
    w.texts = Texts::Project(w.at("antt-project.json"));
    w.run(&[]);
    w.set("face/D.antt", &format!("{deep}-- a comment\n"));
    assert_eq!(of(&w.run(&[]), "user.Main"), Stands);
    w.set("face/D.antt", &format!("pub from home.A use P\n{deep}"));
    assert_eq!(of(&w.run(&[]), "user.Main"), Made);
}

/// A note of `Main` shows a name that is out of its reach, until a host's table tells of a module that passes it on. The table unseats `Main` alone, also where an edit beneath comes with it.
#[test]
fn a_table_that_comes_unseats_only_what_writes_names() {
    fn with_a_table(opts: CheckOptions) -> CheckOptions {
        let row = crate::passes::Row {
            module: "Up.A".into(),
            item: Some("P".into()),
            holder: "face.F".into(),
            private_to: None,
            unfoldable: false,
            gives_its_levels: false,
            spelling: "P".into(),
        };
        let passes = vec![crate::passes::Table::Bytes(
            crate::passes::table([row]).into(),
        )];
        CheckOptions { passes, ..opts }
    }
    fn and_another(opts: CheckOptions) -> CheckOptions {
        let mut opts = with_a_table(opts);
        (opts.passes).push(crate::passes::Table::Bytes(crate::passes::table([]).into()));
        opts
    }
    let a = "pub data T : Type 0 where\n  t0 : T\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\n◌≡◌ a b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
             pub P : T → T\nP x = x\n\npub law : (x : T) → P x ≡ x\nunfolding P\nlaw x = λ _. x\n\n\
             abbrev pub G : (R : T → T → Type 0) (a b : T) → Type 0\nG R a b = R (P a) (P b)\n\nabbrev pub H : (R : T → T → Type 0) (a b : T) → Type 0\nH R a b = R a (P b)\n";
    let main = "from Up use T, law, G, H\n\nabbrev first : (R : T → T → Type 0) (a b : T) → H R a b → G R a b\nfirst R a b h = rw law h\n";
    let up = "mod A\npub from Up.A use T, ◌≡◌, law, G, H\n";
    let (side, roots) = ("from Up use T\n", ["Up", "Up.A", "Main", "Side"]);
    for edit in ["", "-- a comment\n"] {
        let texts = [("Up", up), ("Up.A", a), ("Main", main), ("Side", side)];
        let mut w = World::memory("above-tables", &texts);
        w.settle(&roots);
        w.set("Up.A", &format!("{a}{edit}"));
        let said = told(&w.run_under(&roots, with_a_table));
        assert_eq!((of(&said, "Main"), of(&said, "Side")), (Made, Stands));
        // (and a table that leaves the answer alone costs one visit)
        let again =
            [and_another, and_another].map(|it| of(&told(&w.run_under(&roots, it)), "Main"));
        assert_eq!(again, [Unopened, Stands]);
    }
}

/// A failed attempt of a tactic is not worded, so it does not ask how a name is written. A table that gives the name another way leaves the module standing.
#[test]
fn a_table_does_not_unseat_a_module_for_an_attempt_that_failed() {
    fn with_a_table(opts: CheckOptions) -> CheckOptions {
        let row = crate::passes::Row {
            module: "O.Hid".into(),
            item: Some("T".into()),
            holder: "face.F".into(),
            private_to: None,
            unfoldable: false,
            gives_its_levels: false,
            spelling: "T".into(),
        };
        let passes = vec![crate::passes::Table::Bytes(
            crate::passes::table([row]).into(),
        )];
        CheckOptions { passes, ..opts }
    }
    let hid = "pub data T : Type 0 where\n  t : T\n";
    let o = "mod Hid\nfrom O.Hid use T, t\n\nabbrev pub U : Type 0\nU = T\n\npub v : T\nv = t\n\npub data E (A : Type 0) : A → Type 0 where\n";
    let p = "from O use E, v\n\nq : E _ v → E _ v\nq y = first_of (cc, search)\n";
    let roots = ["O.Hid", "O", "P"];
    let w = World::memory("no-words", &[("O.Hid", hid), ("O", o), ("P", p)]);
    w.settle(&roots);
    assert_eq!(of(&told(&w.run_under(&roots, with_a_table)), "P"), Stands);
}

/// A refusal that the record keeps, and a goal, follow a table too.
#[test]
fn a_kept_refusal_and_a_goal_follow_a_table() {
    fn with_a_table(opts: CheckOptions) -> CheckOptions {
        let row = crate::passes::Row {
            module: "Up.A".into(),
            item: Some("P".into()),
            holder: "face.F".into(),
            private_to: None,
            unfoldable: false,
            gives_its_levels: false,
            spelling: "P".into(),
        };
        let passes = vec![crate::passes::Table::Bytes(
            crate::passes::table([row]).into(),
        )];
        allow_holes(CheckOptions { passes, ..opts })
    }
    let a = "pub data T : Type 0 where\n  t0 : T\n\npub P : T → Type 0\nP x = T\n\nabbrev pub Q : T → Type 0\nQ x = P x\n";
    for body in ["x", "?"] {
        let main = format!("from Up use T, Q\n\nu : (x : T) → Q x\nu x = {body}\n");
        let up = "mod A\npub from Up.A use T, Q\n";
        let w = World::memory("above-words", &[("Up", up), ("Up.A", a), ("Main", &main)]);
        let rows = |under| {
            format!(
                "{:?}",
                w.run_under(&["Main"], under)
                    .module("Main")
                    .expect("reported")
                    .decls
            )
        };
        let said =
            [allow_holes, allow_holes, with_a_table].map(|under| rows(under).contains("face.F"));
        assert_eq!(said, [false, false, true], "{body}");
    }
}

/// A module that only passes a name on tells of an axiom that comes two modules down, as a root and beneath one.
#[test]
fn an_axiom_that_comes_beneath_reaches_what_passes_a_name_on() {
    let (face, top) = ("pub from Mid use m\n", "use Face\n");
    for roots in [&["Low", "Mid", "Face", "Top"][..], &["Top", "Low"]] {
        let texts = [("Low", LOW), ("Mid", MID), ("Face", face), ("Top", top)];
        let mut w = World::memory("above-axiom", &texts);
        w.settle(roots);
        w.set(
            "Low",
            &LOW.replace("pub v : N\nv = z", "axiom ax : N\n\npub v : N\nv = ax"),
        );
        let c = w.run_under(roots, plainly);
        assert_eq!(c.module("Face").expect("reported").rests_on.len(), 1);
    }
}

/// Which edge of a cycle fails goes by the order of the roots, whether a `use` line closes it or a path.
#[test]
fn a_cycle_is_told_as_a_run_over_all_roots_tells_it() {
    for closes in ["from Top use t\n", ""] {
        for roots in [
            CHAIN,
            ["Top", "Sees", "Mid", "Low"],
            ["Mid", "Low", "Top", "Sees"],
        ] {
            let mut w = chain("above-cycle");
            let name = if closes.is_empty() { "Top.t" } else { "t" };
            w.set("Low", &format!("{closes}{LOW}\nk : N\nk = {name}\n"));
            for _ in 0..2 {
                assert!(!w.run_under(&roots, plainly).accepted());
            }
            w.set("Low", LOW);
            assert!(w.run_under(&roots, plainly).accepted());
        }
    }
}

/// The same where the module that closes the cycle has waited for an edit beneath it.
#[test]
fn a_cycle_that_is_met_late_has_all_roots_read_in_their_order() {
    for roots in [CHAIN, ["Top", "Sees", "Mid", "Low"]] {
        let mut w = chain("above-cycle-late");
        w.set("Low", &format!("{LOW}-- a comment\n"));
        w.set("Mid", &format!("from Top use t\n{MID}"));
        let c = w.with_the_record(&roots, plainly).checked;
        assert!(c.first_attempt.is_some(), "PREMISE");
        let stops = |c: &LibraryChecked| -> Vec<_> {
            let stopped = c.modules.iter().map(|m| m.stopped.as_ref());
            (stopped.map(|e| Some(e?.words().into_owned()))).collect()
        };
        assert_eq!(stops(&c), stops(&w.fresh(&roots, plainly)));
        let next = w.with_the_record(&roots, plainly).checked;
        assert!(next.first_attempt.is_none());
        assert_eq!(stops(&next), stops(&c));
    }
}

/// Roots that waited and cannot be loaded are reported in the order of the roots.
#[test]
fn a_root_that_waited_and_cannot_be_loaded_keeps_its_place() {
    let mut w = chain("above-gone");
    w.set("Low", &format!("{LOW}-- a comment\n"));
    w.remove("Top");
    let said = w.run(&["Low", "Top", "Nowhere", "Mid", "Sees"]);
    let names: Vec<&str> = said.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(names, ["Low", "Mid", "Sees", "Top", "Nowhere"]);
}

/// A module with skipped declarations alone is visited once the refusal beneath it is one at the step limit: its class goes by where its names led.
#[test]
fn what_is_skipped_over_a_limit_does_not_hold() {
    fn few(opts: CheckOptions) -> CheckOptions {
        let limits = opts.limits.with_max_steps(2_000);
        CheckOptions { limits, ..opts }
    }
    let big = "abbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\nabbrev big : N\nbig = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (s z))))))))))\n";
    let low = |proof: &str| format!("{LOW}\n{big}\npub bad : Id N big (dbl big)\nbad = {proof}\n");
    let waits = "from Low use bad\n\nabbrev pub k : Type 1\nk = let it = bad in Type 0\n";
    let mut w = World::memory("above-limit", &[("Low", &low("z")), ("Waits", waits)]);
    let roots = ["Low", "Waits"];
    w.run_under(&roots, few);
    for (proof, held) in [("s z", true), ("refl", false), ("z", false), ("s z", true)] {
        w.set("Low", &low(proof));
        let said = told(&w.run_under(&roots, few));
        assert_eq!(stands(of(&said, "Waits")), held, "{proof}: {said:?}");
    }
}

/// What stood by the lines of the other kind of run has lines of its own from then on, so it can hold above the next edit.
#[test]
fn a_line_that_was_lent_is_kept() {
    for (first, then) in [
        (plainly as Under, allow_holes as Under),
        (allow_holes, plainly),
    ] {
        let mut w = World::memory("above-lent", &[("Low", LOW), ("Mid", MID), ("Top", TOP)]);
        let roots = ["Low", "Mid", "Top"];
        w.settle_under(&roots, first);
        assert_eq!(w.run_under(&roots, then).stood, roots);
        w.set("Low", &format!("{LOW}-- a comment\n"));
        assert_eq!(w.run_under(&roots, then).stood, ["Mid", "Top"]);
    }
}

/// Under `--allow-holes`: a hole is dug, and filled, under a body two modules down. `Top` names neither the hole nor its module's other definitions.
#[test]
fn a_hole_that_comes_beneath_reaches_what_rests_on_it() {
    let mut w = chain("above-hole");
    w.settle_under(&CHAIN, allow_holes);
    for (v, rests) in [("?", true), ("s z", false), ("?", true)] {
        w.set("Low", &LOW.replace("v = z", &format!("v = {v}")));
        let c = w.run_under(&CHAIN, allow_holes);
        let top = &c.module("Top").expect("reported").decls;
        assert_eq!(top.iter().any(|d| d.depends_on_holes == ["Low.v"]), rests);
    }
}

/// `x.J` is no root and has a refusal. `A` names it by a path until an edit brings a name that covers the path's first word, so it is loaded for a path that is then dropped. `R` imports it, and holds only after `l.C` has been made again.
#[test]
fn what_a_root_that_holds_imports_counts_though_a_dropped_path_brought_it() {
    let j = "pub t : Type 1\nt = Type 0\n\npub bad : Type 0\nbad = Type 0\n";
    let covers =
        "pub x : record { J : record { t : Type 1 } }\nx = record { J = record { t = Type 0 } }\n";
    let c = "from l.Low use N, z, w\n\npub c : N\nc = z\n\np : Id N w z\np = refl\n";
    let r = "from l.C use c\nfrom x.J use t\nfrom l.Low use N\n\npub r : Type 1\nr = t\n\npub k : N\nk = c\n";
    let texts = [
        ("x.J", j),
        (
            "l.A",
            "mod In\nfrom l.A.In use *\n\npub a : Type 1\na = x.J.t\n",
        ),
        ("l.A.In", D),
        ("l.Low", LOW),
        ("l.C", c),
        ("l.R", r),
    ];
    let mut w = World::memory("above-dropped", &texts);
    w.covers_paths = true;
    let roots = ["l.A", "l.A.In", "l.Low", "l.C", "l.R"];
    w.settle(&roots);
    w.set("l.A.In", covers);
    w.set("l.Low", &LOW.replace("w = z", "w = let n = z in n"));
    let c = w.run_under(&roots, plainly);
    assert!(c.stood == ["l.R"] && !c.accepted());
}

/// Says where a walk was when a comparison failed.
struct At(u64, usize);

impl Drop for At {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!("the walk from {} stopped at step {}", self.0, self.1);
        }
    }
}

/// A walk of up to five edits at a step, over a library `x` whose modules are seldom roots and are often refused. Names come and go that cover paths into `x`, and chains are made again above `l.Low`.
/// It gives the number of runs in which a root stood and something was opened for nothing.
fn walk_over_a_dependency(start: u64, steps: usize) -> usize {
    let t = "pub t : Type 1\nt = Type 0\n";
    let ends = [
        "",
        "\npub bad : Type 0\nbad = Type 0\n",
        "\naxiom pub ax : Type 0\n",
        "\npub h : Type 1\nh = ?\n",
    ];
    let dependency = || ends.map(|end| format!("{t}{end}")).to_vec();
    let field = |of: &str| {
        format!(
            "pub x : record {{ {of} : record {{ t : Type 1 }} }}\nx = record {{ {of} = record {{ t = Type 0 }} }}\n"
        )
    };
    let names = |of: &str, by: &str| {
        format!("mod In\nfrom l.{by}.In use *\n\npub a : Type 1\na = x.{of}.t\n")
    };
    let low = ["z", "let n = z in n", "let n = z in let m = n in m", "s z"]
        .map(|w| LOW.replace("w = z", &format!("w = {w}")));
    let reads = |of: &str| {
        format!(
            "from l.Low use N, z\nfrom l.{of} use w\n\npub c : N\nc = z\n\np : Id N w z\np = refl\n"
        )
    };
    let passes = "from l.Low use N\nuse l.Low as L\n\nabbrev pub w : N\nw = L.w\n";
    let over = |c: &str, x: &str| {
        format!(
            "from l.{c} use c\nfrom x.{x} use t\nfrom l.Low use N\n\npub r : Type 1\nr = t\n\npub k : N\nk = c\n"
        )
    };
    // (a class of the dependency, with an instance whose mark and value move)
    let class = |mark: &str, value: &str| {
        format!(
            "pub record Cl : Type 2 where\n  pub v : Type 1\n\nabbrev pub get : ⦃c : Cl⦄ → Type 1\nget ⦃c⦄ = c.v\n\n{mark}abbrev pub i : Cl\ni = record {{ v = {value} }}\n"
        )
    };
    let look = "from x.Cl use get, i\n\nabbrev pub a : Type 1\na = get\n";
    let tree: Vec<(&str, Vec<String>)> = vec![
        ("x.J", dependency()),
        ("x.K", dependency()),
        (
            "x.Via",
            ["J", "K"]
                .map(|of| format!("pub from x.{of} use t\n"))
                .to_vec(),
        ),
        ("l.A", vec![names("J", "A")]),
        ("l.A.In", vec![D.into(), field("J")]),
        ("l.B", vec![names("Via", "B"), names("K", "B")]),
        ("l.B.In", vec![D.into(), field("Via"), field("K")]),
        ("l.Low", low.to_vec()),
        (
            "l.Passes",
            vec![passes.into(), format!("{passes}-- a comment\n")],
        ),
        ("l.C", vec![reads("Low")]),
        ("l.D", vec![reads("Passes")]),
        ("l.R", vec![over("C", "J"), over("C", "Via")]),
        ("l.S", vec![over("D", "K"), over("D", "Via")]),
        (
            "l.Top",
            vec![
                "from l.R use r\n\npub top : Type 1\ntop = r\n".into(),
                "from l.S use r\n\npub top : Type 1\ntop = r\n".into(),
            ],
        ),
        (
            "x.Cl",
            vec![
                class("instance ", "Type 0"),
                class("", "Type 0"),
                class("instance ", "Type 0 → Type 0"),
            ],
        ),
        ("l.Look", vec![look.into(), format!("{look}-- a comment\n")]),
        (
            "l.Computes",
            vec!["from l.Look use a\n\npub p : Id (Type 1) a (Type 0)\np = refl\n".into()],
        ),
    ];
    let at_first: Vec<(&str, &str)> = tree
        .iter()
        .map(|(name, texts)| (*name, &texts[0][..]))
        .collect();
    let mut w = World::memory(&format!("above-walk-{start}"), &at_first);
    w.covers_paths = true;
    w.layout = [Layout::OneDirectory, Layout::TwoFolders][usize::from(start.is_multiple_of(3))];
    let flagged = if start.is_multiple_of(3) { 2 } else { 6 };
    let mut state = start;
    let mut next = |below: usize| {
        state = (state.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
        (state >> 33) as usize % below
    };
    // (by their places in the list: the names that cover and `l.Low` are edited most)
    let edited = [0, 1, 2, 4, 4, 4, 5, 6, 6, 6, 7, 7, 7, 7, 8, 11, 12, 13];
    // (the class and its readers go by the step, so that the rest of the walk draws what it drew without them)
    let drawn = tree.len() - 3;
    let mut met = 0;
    for step in 0..steps {
        let at = At(start, step);
        for _ in 0..1 + next(5) {
            let (name, texts) = &tree[edited[next(edited.len())]];
            w.set(name, &texts[next(texts.len())]);
        }
        let (name, texts) = &tree[drawn + step % 2];
        w.set(name, &texts[step / 2 % texts.len()]);
        let (mask, from) = (next(1 << drawn), next(drawn));
        let mut roots: Vec<&str> = (0..drawn)
            .map(|k| (k + from) % drawn)
            .filter(|&k| match step % 6 {
                5 => mask & (1 << k) != 0 || k == from,
                _ => k >= 3,
            })
            .map(|k| tree[k].0)
            .collect();
        roots.extend(tree[drawn..].iter().map(|it| it.0));
        let under: Under = if step % 9 > flagged {
            allow_holes
        } else {
            plainly
        };
        let c = w.run_under(&roots, under);
        met += usize::from(!c.stood.is_empty() && !c.opened_for_nothing.is_empty());
        drop(at);
    }
    met
}

#[test]
fn a_walk_over_a_dependency_says_what_a_fresh_run_says() {
    assert!(walk_over_a_dependency(1, 40) > 0);
}

#[test]
#[ignore = "it takes minutes of processor time: run it after a change to crates/antt-elab/src/session/standing/above.rs or crates/antt-elab/src/session/standing.rs"]
fn longer_walks_over_a_dependency_say_what_a_fresh_run_says() {
    std::thread::scope(|scope| {
        let walks: Vec<_> = (2..20)
            .map(|start| scope.spawn(move || walk_over_a_dependency(start, 150)))
            .collect();
        let failed = walks
            .into_iter()
            .filter_map(|walk| walk.join().err())
            .count();
        assert_eq!(failed, 0, "walks that failed");
    });
}

/// The texts of the walk over promises. What is edited is a body that a later body cites, one that a signature names, and what lies beneath them, so that a promise is kept in one run and
/// broken in the next, or comes to rest on another axiom, or on a hole.
mod promised {
    pub const HEAD: &str = "from Base use ℕ, zero, suc, up, ◌≡◌, rfl\n";
    pub const BASE: [&str; 2] = ["up zero = zero\nup (suc n) = suc (up n)\n", "up n = n\n"];
    pub const LOW: [&str; 8] = [
        "pub lw : ℕ\nlw = zero\n",
        "unfoldable pub lw : ℕ\nlw = suc zero\n",
        "abbrev pub lw : ℕ\nlw = zero\n",
        "axiom pub lw : ℕ\n",
        "pub lw : ℕ\nlw = ?\n",
        "axiom ax : ℕ\n\npub lw : ℕ\nlw = ax\n",
        "pub lw : ℕ → ℕ\nlw q = q\n",
        "pub lw : ℕ\nlw = ℕ\n",
    ];
    pub const FIRST: [&str; 5] = [
        "pub a : ℕ\na = zero\n",
        "pub a : ℕ\na = ℕ\n",
        "pub a : ℕ\na = lw\n",
        "pub a : (q : ℕ) → up q ≡ q\nunfolding up\na q = rfl\n",
        "pub a : ℕ\nunfolding lw\na = lw\n",
    ];
    pub const SECOND: [&str; 6] = [
        "pub b : ℕ\nb = a\n",
        "pub b : ℕ\nb = let u = a in zero\n",
        "pub b : a ≡ a\nb = rfl\n",
        "pub b : ℕ\nunfolding a\nb = a\n",
        "abbrev pub b : ℕ\nb = a\n",
        "pub b : (q : ℕ) → up q ≡ q\nb q = a q\n",
    ];
    pub const THIRD: [&str; 5] = [
        "pub c : ℕ\nc = b\n",
        "pub c : a ≡ zero\nunfolding a\nc = rfl\n",
        "pub c : ℕ\nc = ?\n",
        "ruleset S = (a)\n\npub c : (q : ℕ) → up q ≡ q\nc q = simp S rfl\n",
        "pub c : ℕ\nc = go\n  where\n    go : ℕ\n    go = b\n",
    ];
    pub const TOP: [&str; 4] = [
        "from M use a\n\npub t : ℕ\nt = a\n",
        "pub t : ℕ\nt = M.c\n",
        "from M use a\n\npub t : a ≡ zero\nunfolding a\nt = rfl\n",
        "from M use b\n\npub t : ℕ\nunfolding b\nt = b\n",
    ];
}

/// A walk that keeps and breaks promises, with every body that may be promised promised, held to a fresh run on one thread.
/// The standing walks check on one thread, and the oracle of threads holds one text at a time to one thread, so neither has a promise that an edit has moved.
#[test]
fn a_promise_that_an_edit_breaks_says_what_one_thread_says() {
    use promised::*;
    let base = |n: usize| {
        format!(
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : ℕ → ℕ → Type 0\na ≡ b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub rfl : {{a : ℕ}} → a ≡ a\nrfl {{a = a}} = λ _. a\n\nunfoldable pub up : ℕ → ℕ\n{}",
            BASE[n]
        )
    };
    let low = |n: usize| format!("{HEAD}\n{}", LOW[n]);
    let m = |s: [usize; 3]| {
        format!(
            "{HEAD}from Low use lw\n\n{}\n{}\n{}",
            FIRST[s[0]], SECOND[s[1]], THIRD[s[2]]
        )
    };
    let top = |n: usize| format!("{HEAD}{}", TOP[n]);
    let (mut moved, mut accepted) = (0, 0);
    HELPED.set(Some(0));
    for start in 1..9u64 {
        let mut state = start;
        let mut next = |below: usize| {
            state = (state.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
            (state >> 33) as usize % below
        };
        // (half the walks begin with proofs that go by `up`, which an edit of `Base` moves under a body that a hand checked)
        let mut s = [[0; 3], [3, 5, 0]][start as usize % 2];
        let texts = [base(1), low(0), m(s), top(0)];
        let named: Vec<(&str, &str)> = ["Base", "Low", "M", "Top"]
            .iter()
            .copied()
            .zip(texts.iter().map(String::as_str))
            .collect();
        let mut w = World::memory(&format!("promised-{start}"), &named);
        let mut before = None;
        for step in 0..14 {
            let at = At(start, step);
            let under: Under = [plainly, allow_holes][next(2)];
            let with = w.with_the_record(&["M", "Top"], under).checked;
            w.held_to_a_fresh_run(&with, &["M", "Top"], under);
            accepted += usize::from(with.accepted());
            moved += usize::from(before.is_some_and(|it| it != with.accepted()));
            before = Some(with.accepted());
            match next(6) {
                0 | 5 => w.set("Base", &base(next(BASE.len()))),
                1 => w.set("Low", &low(next(LOW.len()))),
                4 => w.set("Top", &top(next(TOP.len()))),
                _ => {
                    let k = next(3);
                    s[k] = next([FIRST.len(), SECOND.len(), THIRD.len()][k]);
                    w.set("M", &m(s));
                }
            }
            drop(at);
        }
    }
    HELPED.set(None);
    assert!(
        moved >= 6 && accepted >= 10,
        "{moved} moved, {accepted} accepted"
    );
}
