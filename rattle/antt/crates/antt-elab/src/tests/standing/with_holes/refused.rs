// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A refusal under the flag: its module has a checked file in part, as on the road without the flag.

use super::*;

fn filled(term: &str) -> String {
    H.replace("f = ?", &format!("f = {term}"))
}

/// A blank that nothing decides, alone or beside a hole: the definition stands in by its signature, the verdict stays a refusal, and what rests on it says so, from the cache too.
#[test]
fn a_body_with_an_undecided_blank_stands_in_and_stays_refused() {
    let first = "first : N → N → N\nfirst a b = a\n\npub f : N";
    for (term, status) in [
        ("first zero _", Status::Unsolved),
        ("first (first zero _) ?", Status::HasHoles),
    ] {
        for layout in LAYOUTS {
            let h = filled(term).replace("pub f : N", first);
            let w = world("blank", layout, &[("H", &h), ("U", U), ("W", W)]);
            for run in 1..=3 {
                let c = w.run_under(&THREE, allow_holes);
                assert_eq!(verdict(&c), Verdict::RejectedUser, "{layout:?}, run {run}");
                let (f, x) = (&row(&c, "H", "f")[0], &row(&c, "U", "x")[0]);
                assert!(f.stands_in_refused() && f.status == status, "{f:?}");
                assert_eq!((f.obligations.len(), x.status), (1, Status::Admitted));
                assert_eq!(x.depends_on_refused, ["H.f"]);
            }
            let c = w.run_under(&THREE, plainly);
            assert_eq!(row(&c, "U", "x")[0].status, Status::Skipped, "{layout:?}");
            let c = w.run_under(&THREE, allow_holes);
            assert_eq!(row(&c, "U", "x")[0].depends_on_refused, ["H.f"]);
        }
    }
}

/// THE AUTHOR'S LOOP AT ONE HOLE. A term that is refused takes the hole's place: the definition stands in by its signature as it did, and what rests on it says so. Another
/// such term has nothing above it made. Then the hole comes back, and then a term that is admitted.
#[test]
fn while_a_hole_is_filled_by_a_refused_term_only_its_module_is_made_again() {
    for layout in LAYOUTS {
        let mut w = world(
            "refused",
            layout,
            &[("H", &filled("zero")), ("U", U), ("W", W)],
        );
        w.settle_under(&THREE, plainly);
        w.set("H", H);
        w.settle_under(&THREE, allow_holes);
        w.set("H", &filled("N"));
        flagged(&w, &THREE);
        for run in 2..=3 {
            let c = w.run_under(&THREE, allow_holes);
            assert_eq!(verdict(&c), Verdict::RejectedUser, "{layout:?}");
            let said = told(&c);
            assert_eq!(
                THREE.map(|name| of(&said, name)),
                [Refused, Stands, Stands],
                "{layout:?}, run {run}"
            );
            let (f, x) = (&row(&c, "H", "f")[0], &row(&c, "U", "x")[0]);
            assert!(f.stands_in_refused() && !f.errors.is_empty(), "{f:?}");
            assert_eq!(x.depends_on_holes, ["H.f"]);
            assert_eq!(x.depends_on_refused, ["H.f"]);
        }
        let c = w.run_under(&THREE, plainly);
        assert_eq!(row(&c, "U", "x")[0].status, Status::Skipped, "{layout:?}");
        // (a name that is not in scope)
        w.set("H", &filled("nowhere"));
        let c = w.run_under(&THREE, allow_holes);
        assert_eq!(row(&c, "U", "x")[0].depends_on_refused, ["H.f"]);
        w.set("H", &filled("suc"));
        let said = flagged(&w, &THREE);
        for name in ["U", "W"] {
            let how = of(&said, name);
            assert!(stands(how) || kept(how), "{layout:?}: {said:?}");
        }
        w.set("H", H);
        let c = w.run_under(&THREE, allow_holes);
        assert_eq!(verdict(&c), Verdict::AcceptedWithHoles, "{layout:?}");
        assert_eq!(row(&c, "U", "x")[0].depends_on_holes, ["H.f"]);
        assert!(row(&c, "U", "x")[0].depends_on_refused.is_empty());
        w.set("H", &filled("suc zero"));
        let c = w.run_under(&THREE, allow_holes);
        assert_eq!(verdict(&c), Verdict::Accepted, "{layout:?}");
    }
}

/// A declaration with a hole, and a kept refusal, rest on what the kernel read to check an `unfold … in` of theirs, though the elaborator compared nothing there.
/// With nothing edited the first stands.
#[test]
fn what_is_not_admitted_reads_what_the_check_of_a_form_read() {
    let below = |s: &str| {
        format!(
            "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nunfoldable pub s : N\ns = {s}\n"
        )
    };
    let above = |rest: &str| {
        format!(
            "from H use N, zero, s\n\nx : (a c : N) → Id N a c → Id N s zero × N\nx a c e = (unfold s in refl, {rest})\n"
        )
    };
    let (zero, roots) = (below("zero"), ["H", "U", "V"]);
    for layout in LAYOUTS {
        let texts = [("H", &*zero), ("U", &above("?")), ("V", &above("rw e c"))];
        let mut w = world("form", layout, &texts);
        let errors = |w: &World| {
            let c = w.run_under(&roots, allow_holes);
            let errors = ["U", "V"].map(|module| row(&c, module, "x")[0].errors.len());
            (errors, of(&told(&c), "U"))
        };
        assert_eq!(errors(&w).0, [0, 1], "{layout:?}");
        errors(&w);
        assert_eq!(errors(&w), ([0, 1], Stands), "{layout:?}");
        w.set("H", &below("suc zero"));
        assert_eq!(errors(&w).0, [1, 2], "{layout:?}");
    }
}

/// ONE MODULE HAS A HOLE AND A REFUSAL, and one reader rests on the hole in one declaration and waits for the refusal in another. The reader stands with both rows. A run without the flag takes
/// neither file, and tells the hole as a refusal.
#[test]
fn a_reader_of_a_hole_and_of_a_refusal_stands_with_both_rows() {
    let both = format!("{H}\npub bad : N N\nbad = N\n");
    let reads = "from H use N, f, bad\n\npub x : N\nx = f\n\npub y : N\ny = bad\n";
    let above = "from U use x\nfrom H use N\n\npub v : N\nv = x\n";
    let roots = ["H", "U", "V"];
    for layout in LAYOUTS {
        let w = world("both", layout, &[("H", &both), ("U", reads), ("V", above)]);
        flagged(&w, &roots);
        for run in 2..=3 {
            let c = w.run_under(&roots, allow_holes);
            let said = told(&c);
            assert_eq!(
                roots.map(|name| of(&said, name)),
                [Refused, StandsInPart, Stands],
                "{layout:?}, run {run}"
            );
            assert_eq!(assumed(&c), ["H.f"], "{layout:?}");
            assert_eq!(row(&c, "U", "x")[0].depends_on_holes, ["H.f"]);
            assert_eq!(row(&c, "U", "y")[0].status, Status::Skipped);
            assert_eq!(row(&c, "V", "v")[0].depends_on_holes, ["H.f"]);
        }
        let c = w.run_under(&roots, plainly);
        assert!(assumed(&c).is_empty(), "{layout:?}");
        assert_eq!(row(&c, "V", "v")[0].status, Status::Skipped);
        flagged(&w, &roots);
    }
}

/// Over one directory a run without the flag leaves a file with holes alone only while it is of the module's text. Once a refused term has the hole's place, that run files the module in part.
#[test]
fn a_plain_run_files_in_part_over_a_file_with_holes_of_another_text() {
    let texts = [("H", H), ("U", U), ("W", W)];
    let mut w = world("another-text", OneDirectory, &texts);
    w.settle_under(&THREE, allow_holes);
    w.set("H", &filled("N"));
    w.run(&THREE);
    let said = w.run(&THREE);
    assert_eq!(
        THREE.map(|name| of(&said, name)),
        [Refused, StandsInPart, Stands]
    );
}

/// A probe stands in by its signature and keeps an error as data, which no file holds. Its module has no file under the flag, and the run leaves the file in part of a run without the flag alone.
#[test]
fn a_module_with_a_probe_has_no_file_under_the_flag() {
    let probed = filled("{! zero !}");
    let texts = [("H", &*probed), ("U", U), ("W", W)];
    let w = world("probe", OneDirectory, &texts);
    let place = || std::fs::read(w.cache(WITH).path_of("H")).expect("something lies there");
    w.run(&THREE);
    let plain = place();
    for _ in 0..2 {
        let c = w.run_under(&THREE, allow_holes);
        let h = c.module("H").expect("reported");
        assert!(matches!(h.origin, ModuleOrigin::SourceOnly(_)), "{h:?}");
        assert!(place() == plain);
    }
}

/// A user that is stuck on a refused abbreviation says why, on every road, and is admitted once that is mended.
#[test]
fn what_is_stuck_on_a_refused_body_says_so() {
    let h =
        |body| format!("pub data N : Type 0 where\n  zero : N\n\nabbrev pub f : N\nf = {body}\n");
    let user = "from H use N, zero, f\n\npub x : Id N f zero\nx = refl\n";
    let texts = [("H", &*h("N")), ("U", user)];
    let mut w = world("stuck", OneDirectory, &texts);
    for edit in ["", "", "-- a comment\n"] {
        w.set("U", &format!("{user}{edit}"));
        let c = w.run_under(&["H", "U"], allow_holes);
        let said = row(&c, "U", "x")[0].errors[0].message.to_string();
        assert!(said.contains("since it was refused"), "{said}");
    }
    w.set("H", &h("zero"));
    assert!(w.run_under(&["H", "U"], allow_holes).accepted());
}

/// A tactic's refusal begins with what did not compute, be it behind another definition, from nothing and over a cache. A call that does not ask for a refused lemma's body does not name it.
#[test]
fn a_tactic_that_is_stuck_on_a_refused_body_says_so_first() {
    let h = |f| {
        format!(
            "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nabbrev pub Path : N → N → Type 0\nPath a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub f : N\nf = {f}\n\nabbrev pub g : N\ng = suc f\n\npub wrong : (n : N) → Path (suc (suc n)) (suc n)\nwrong n = N\n"
        )
    };
    let user = "from H use N, zero, suc, Path, g, wrong\n\npub x : Path g (suc zero)\nx = cc\n\npub y : Path (suc (suc zero)) zero\ny = search wrong\n";
    let mut w = world("stuck-call", OneDirectory, &[("H", &*h("N")), ("U", user)]);
    for (f, begins) in [
        (
            "N",
            "`f` stands by its signature alone, since it was refused",
        ),
        ("?", "`f` stands by its signature alone, since it or its"),
    ] {
        w.set("H", &h(f));
        for _ in 0..2 {
            let c = w.run_under(&["H", "U"], allow_holes);
            let said = |name| row(&c, "U", name)[0].errors[0].message.to_string();
            assert!(
                said("x").replace("H.", "").starts_with(begins),
                "{}",
                said("x")
            );
            assert!(!said("y").contains("signature"), "{}", said("y"));
        }
    }
    w.set("H", &h("zero"));
    let c = w.run_under(&["H", "U"], allow_holes);
    assert_eq!(row(&c, "U", "x")[0].status, Status::Admitted);
}

/// A clause that does not scope is told so in the check of one file, also below or beside a use of a `where` function.
#[test]
fn a_clause_that_does_not_scope_is_told_beside_a_where_block() {
    let go = "  where\n    go : N → N\n    go m = m\n";
    for clauses in [
        format!("f n = go n\n{go}go n = n\n"),
        format!("f z = go z\n{go}f (s n) = nowhere\n"),
        format!("f n = s (go n) nowhere\n{go}"),
    ] {
        let text = format!("data N : Type 0 where\n  z : N\n  s : N → N\n\nf : N → N\n{clauses}");
        let (kind, stands) = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let c = crate::session::check_with(&text, "M", &mut crate::session::NoModules, opts);
            let f = c.decls.iter().find(|d| d.name == "f").expect("reported");
            (f.errors[0].kind.clone(), f.stands_in_refused())
        });
        assert_eq!(kind, crate::elab::error::ElabErrorKind::Scope, "{clauses}");
        assert!(stands, "{clauses}");
    }
}

/// A written definition that a tactic refused is taken from its record after an edit beneath it, with the flag and without, and fares as from nothing. The record of a
/// run without the flag does not serve a run with it, in which the definition stands by its signature. Nor is a refusal kept whose words tell a hole from a refused body.
#[test]
fn a_tactics_refusal_is_taken_from_its_record_after_an_edit_beneath_it() {
    let h = |f: &str, more: &str| {
        format!(
            "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nabbrev pub Path : N → N → Type 0\nPath a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\n{f}\n{more}"
        )
    };
    let user = "from H use N, zero, suc, Path, f\n\npub x : Path f (suc zero)\nx = cc\n\npub y : Path f (suc zero)\ny = x\n";
    let f = |body: &str| format!("abbrev pub f : N\nf = {body}\n");
    let (more, axiom) = (
        "\nabbrev pub k : N\nk = zero\n",
        "axiom pub f : N\n".to_string(),
    );
    let mut w = world(
        "kept",
        OneDirectory,
        &[("H", &*h(&f("zero"), "")), ("U", user)],
    );
    let said = |c: &LibraryChecked| {
        let rows = ["x", "y"].map(|name| row(c, "U", name)[0].clone());
        rows.map(|d| {
            (
                d.status,
                d.assumed,
                d.steps,
                format!("{:?}", d.errors),
                d.depends_on_refused,
            )
        })
    };
    for (text, holes, kept) in [
        (h(&f("zero"), ""), false, false),
        (h(&f("zero"), more), false, true),
        (h(&f("zero"), ""), true, false),
        (h(&f("zero"), more), true, true),
        (h(&axiom, ""), true, false),
        (h(&axiom, more), true, true),
        (h(&f("?"), ""), true, false),
        (h(&f("N"), ""), true, false),
        (h(&f("suc zero"), ""), true, false),
    ] {
        w.set("H", &text);
        let under = if holes { allow_holes } else { plainly };
        let warm = w.run_under(&["H", "U"], under);
        let x = &row(&warm, "U", "x")[0];
        let installed = matches!(x.record, crate::session::RecordUse::Installed { .. });
        assert_eq!(installed, kept, "{text}{holes} {:?}", x.record);
        let fresh = world("kept-fresh", OneDirectory, &[("H", &*text), ("U", user)]);
        assert_eq!(
            said(&warm),
            said(&fresh.run_under(&["H", "U"], under)),
            "{text}"
        );
    }
}

/// A body that does not scope is told so, though its signature waits for a refusal below.
#[test]
fn a_body_that_does_not_scope_is_told_under_a_signature_that_waits() {
    let texts = [
        ("H", "pub T : Type 0 Type 0\nT = Type 0\n"),
        ("U", "from H use T\n\npub g : T\ng = nowhere\n"),
    ];
    let w = world("waits", OneDirectory, &texts);
    for under in [allow_holes, plainly] {
        let c = w.run_under(&["H", "U"], under);
        assert_eq!(row(&c, "U", "g")[0].status, Status::Rejected);
    }
}

/// Which refusals stand in by their signatures: by what becomes of a user, from nothing and over what that run kept.
#[test]
fn a_body_that_is_refused_for_its_authors_error_stands_in() {
    let n = "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\n";
    let user = "from H use N, f\n\npub x : N → N\nx = f\n";
    for (f, stands) in [
        ("pub f : N → N\nf n = N\n", true),
        ("pub f : N → N\nf zero = zero\n", true),
        ("pub f : N → N\nf n = f n\n", true),
        (
            "pub f : N → N\nf n = g n\n  where\n    g : N → N\n    g m = nowhere\n",
            true,
        ),
        (
            "pub f : N → N\nf n = k _\n  where\n    k : Type 0 → N\n    k a = n\n",
            true,
        ),
        (
            "pub f : N → N\nf n = k _ {! n !}\n  where\n    k : Type 0 → N → N\n    k a m = m\n",
            false,
        ),
        ("abbrev pub f : N → N\nf n = suc ? ?\n", true),
        ("pub f : N → N N\nf n = n\n", false),
        ("pub f : N → N\n", false),
        (
            "mutual\n  pub f : N → N\n  f n = g n\n\n  g : N → N\n  g n = N\n",
            false,
        ),
        ("bad : N N\nbad = zero\n\npub f : N → N\nf n = bad\n", false),
    ] {
        let texts = [("H", &*format!("{n}{f}")), ("U", user)];
        let w = world("stands-in", OneDirectory, &texts);
        for _ in 0..2 {
            let c = w.run_under(&["H", "U"], allow_holes);
            assert_eq!(verdict(&c), Verdict::RejectedUser, "{f}");
            let x = &row(&c, "U", "x")[0];
            assert_eq!(x.depends_on_refused == ["H.f"], stands, "{f}{x:?}");
            assert_eq!(x.status == Status::Skipped, !stands, "{f}{x:?}");
        }
    }
}
