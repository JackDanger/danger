// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! LOADING BY NEED (`crate::by_need`): a check whose caller wants nothing of the session afterward loads, of a cached module that it opens, the data
//! declarations, the records and the definitions that are asked for. What such a run says and writes is what a run says and writes that loads every module whole. Each text here
//! is run both ways, over copies of one cache. (Over some sixty kinds of edit of a whole library: `tests/filled.rs`, whose runs that leave files unopened load by need; there
//! all that was left out enters at the end, and the kernel and the table are held to a whole load's.)

use super::axioms::{Room, over, run_over};
use super::filled::{files, said};
use crate::session::{CheckOptions, LibraryChecked, ModuleOrigin};

/// The definitions that the kernel holds, by name.
fn definitions(c: &LibraryChecked) -> Vec<String> {
    (c.globals.defs().iter().flatten())
        .map(|d| d.name.to_string())
        .collect()
}

fn holds(c: &LibraryChecked, name: &str) -> bool {
    definitions(c).iter().any(|d| d == name)
}

/// `before` is checked into a cache. Then `after` is checked over a copy of the cache by need, and over another with every module loaded whole. The two say the same and
/// leave the same files. The run by need is handed back, then the whole one.
fn both_ways(
    tag: &str,
    before: &[(&str, &str)],
    after: &[(&str, &str)],
    roots: &[&str],
) -> (LibraryChecked, LibraryChecked) {
    let room = Room::new(&format!("by-need-{tag}"));
    let [filled, lean, full] = ["filled", "lean", "full"].map(|dir| room.0.join(dir));
    let cold = run_over(before, roots, over(filled.clone(), true));
    let refused = |line: &String| line.contains("Rejected") || !line.contains("stopped None");
    assert!(
        !said(&cold).iter().any(refused),
        "PREMISE: {:#?}",
        said(&cold)
    );
    super::edits::copy_dir(&filled, &lean);
    super::edits::copy_dir(&filled, &full);
    let by_need = run_over(after, roots, over(lean.clone(), false));
    let whole = run_over(after, roots, over(full.clone(), true));
    assert_eq!(said(&by_need), said(&whole));
    assert!(files(&lean) == files(&full), "the two leave other files");
    (by_need, whole)
}

const A: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = z\n\nabbrev pub y : N\ny = s x\n\nabbrev pub lone : N\nlone = s z\n";

/// Of a module that is opened, what is asked for enters with what it mentions, and the rest stays out. The data declaration is in from the opening.
#[test]
fn what_nobody_asks_for_stays_out() {
    let b = "from A use N, y, lone\n\nabbrev pub b : N\nb = y\n";
    let edited = format!("{b}\nabbrev pub c : N\nc = b\n");
    let (before, after) = ([("A", A), ("B", b)], [("A", A), ("B", &*edited)]);
    let (by_need, whole) = both_ways("stays-out", &before, &after, &["A", "B"]);
    assert!(by_need.first_attempt.is_none() && by_need.accepted());
    for (name, there) in [("A.y", true), ("A.x", true), ("A.lone", false)] {
        assert_eq!(holds(&by_need, name), there, "{name}");
        assert!(holds(&whole, name), "{name}");
    }
    assert!(by_need.globals.lookup_data("A.N").is_some());
}

/// A tactic that ends for want of hypotheses has missed no body, so the check doesn't start over.
#[test]
fn a_call_that_wants_hypotheses_has_missed_no_body() {
    let b = "from A use N, z, s\n\nabbrev T : N → Type 0\nT _ = let M = N in M\n\nabbrev keep : {X Y : Type 0} → X → Y → X\nkeep a b = a\n\n\
        record D (X : Type 0) : Type 0 where\n  value : X\n\ninstance abbrev dn : D N\ndn = record { value = z }\n\n\
        abbrev dflt : {X : Type 0} ⦃d : D X⦄ → X\ndflt ⦃d⦄ = d.value\n\nabbrev l : N → Path (Type 0) N N\nl _ = λ _. N\n";
    let v =
        "\nv : N × T z\nv = let b = z in let w = dflt in rw l (keep (z, z) (let q : N = w in q))\n";
    let (before, after) = ([("A", A), ("B", b)], [("A", A), ("B", &*format!("{b}{v}"))]);
    let (by_need, _) = both_ways("wants", &before, &after, &["B"]);
    assert!(by_need.first_attempt.is_none());
    assert!(said(&by_need).concat().contains("RewriteUndetermined"));
}

/// A module with named blocks, or with a row for another's, is opened when it is needed, like any other.
#[test]
fn a_module_with_named_blocks_is_opened_by_need() {
    let a = "pub mod X where\n  pub data T : Type 0 where\n";
    let (b, c) = ("pub use A.X\n", "use B\n\npub c : Type 0\nc = B.X.T\n");
    for (d, opens) in [("from C use c\n", false), ("d : Type 0\nd = B.X.T\n", true)] {
        let before = [("A", a), ("B", b), ("C", c), ("D", "")];
        let after = [("A", a), ("B", b), ("C", c), ("D", d)];
        let (by_need, _) = both_ways("blocks", &before, &after, &["C", "D"]);
        assert!(by_need.first_attempt.is_none() && by_need.accepted());
        assert_eq!(unopened(&by_need).contains(&"A"), !opens, "{d}");
    }
}

/// A name that a module passes on opens its own module alone, also where the text is refused or has a hole. A qualifier wants all names. No check starts over.
#[test]
fn a_name_that_is_passed_on_opens_its_own_module() {
    let one = |name: &str| {
        format!(
            "pub data {name}T : Type 0 where\n\nunfoldable pub {name} : Type 0\n{name} = Unit {{0}}\n\npub record {name}-r : Type 0 where\n  pub v : Unit {{0}}\n"
        )
    };
    let (a, b) = (one("a"), one("b"));
    let face = "pub from A use a, a-r\nunfoldable pub from B use b\npub from B use b-r as a-w\n\npub mod In where\n  pub from B use bT\n";
    for (k, (text, opens_b)) in [
        ("from F use a\n\nx : Type 0\nx = a\n", false),
        ("from F use a-r\n\nx : a-r → Unit {0}\nx = a-r.v\n", false),
        ("x : Type 0\nx = F.a\n", false),
        ("from F use a, aa\n", false),
        ("from F use a\n\nx : a\nx = nope\n", false),
        ("pub from F use a\n\npub ruleset r = (a)\n", false),
        ("from F.In use bT\n\nx : Type 0\nx = bT\n", true),
        ("use F\n\nx : Type 0\nx = F.a\n", true),
        ("from F use b\n\nx : b\nx = tt\n", true),
        ("from F use a\n\nx : Type 0\nx = a.w\n", false),
    ]
    .into_iter()
    .enumerate()
    {
        let before = [("A", &*a), ("B", &*b), ("F", face), ("U", "")];
        let after = [("A", &*a), ("B", &*b), ("F", face), ("U", text)];
        let (by_need, _) = both_ways(&format!("passed-on-{k}"), &before, &after, &["F", "U"]);
        let opened = by_need.globals.lookup_data("B.bT").is_some();
        let started_over = by_need.first_attempt.is_some();
        assert_eq!((opened, started_over), (opens_b, false), "{text}");
    }
}

/// The members of a cached set are looked up when a text takes the set, and not when it names something else of the set's module. No check starts over.
#[test]
fn a_sets_members_wait_until_a_text_takes_the_set() {
    let c = "pub record C (A : Type 0) : Type 0 where\n  pub v : A\n\nabbrev pub get : {A : Type 0} → ⦃c : C A⦄ → A\nget ⦃c⦄ = c.v\n";
    let one = |x: &str| {
        format!(
            "from C use C\n\npub data {x}T : Type 0 where\n  {x}t : {x}T\n\ninstance abbrev pub {x} : C {x}T\n{x} = record {{ v = {x}t }}\n\npub {x}-same : (u : {x}T) → Path {x}T u u\n{x}-same u = λ i. u\n"
        )
    };
    let (a, b) = (one("a"), one("b"));
    let low = "from B use b, b-same\n\npub instances bs = (b)\n\npub ruleset br = (b-same)\n";
    let sets = "from A use a, a-same\nfrom L use bs, br\n\npub instances all = (a, bs)\n\npub ruleset rules = (← a-same, br)\n\nabbrev pub k : Type 0\nk = Unit {0}\n";
    let by = |how: &str| format!("x : (u : A.aT) → Path A.aT u u\nx u = {how}\n");
    for (k, (text, opens_b)) in [
        ("from S use k\n\nx : k\nx = tt\n".to_string(), false),
        ("pub from S use rules\n".into(), false),
        ("from S use k\n\nx : k\nx = nope\n".into(), false),
        (
            "from S use all\nfrom C use get\n\nx : A.aT\nx = get\n".into(),
            true,
        ),
        (
            "mod In where\n  from S use all\n  x : A.aT\n  x = C.get\n".into(),
            true,
        ),
        ("x : A.aT\nx = C.get\n".into(), false),
        (
            "from S use rules\n\npub ruleset mine = (rules)\n".into(),
            true,
        ),
        (
            format!("from S use rules\n\n{}", by("simp rules (λ i. u)")),
            true,
        ),
        (by("simp S.rules (λ i. u)"), true),
        (by("simp S.all (λ i. u)"), true),
    ]
    .into_iter()
    .enumerate()
    {
        let below = [("C", c), ("A", &*a), ("B", &*b), ("L", low), ("S", sets)];
        let with = |text| Vec::from_iter(below.into_iter().chain([("U", text)]));
        let (by_need, _) = both_ways(&format!("set-{k}"), &with(""), &with(&text), &["S", "U"]);
        let opened = by_need.globals.lookup_data("B.bT").is_some();
        let started_over = by_need.first_attempt.is_some();
        assert_eq!((opened, started_over), (opens_b, false), "{text}");
    }
}

/// A file that is checked by its path loads its imports by need too. It is made from the text that was given, though its checked file holds, and the cache keeps that file. It is told what it is told with all
/// loaded, also where it does not parse, closes a cycle, or has a path behind a refusal.
#[test]
fn a_file_that_is_checked_by_its_path_loads_by_need() {
    let b = "from l.A use N, y\n\nabbrev pub b : N\nb = y\n";
    let project = r#"{"name": "l"}"#;
    let texts = [
        ("antt-project.json", project),
        ("src/A.antt", A),
        ("src/B.antt", b),
        ("src/C.antt", "pub k : l.A.N\nk = l.B.b\n"),
        ("src/D.antt", "pub k : Type 0\nk = Type 0\n"),
    ];
    let tree = super::modules::Tree::new("by-need-a-file", &texts);
    let (at, dir) = (tree.path("src/B.antt"), tree.path("cache"));
    let project = crate::project::Project::read(&tree.path("antt-project.json")).unwrap();
    antt_terms::with_large_stack(move |stack| {
        let opts = |session_wanted| CheckOptions {
            cache: Some(crate::session::Cache {
                dir: dir.clone(),
                threads: 0,
            }),
            session_wanted,
            ..CheckOptions::on(stack)
        };
        crate::session::check_library(&project, 0, opts(false)).expect("it is read");
        let kept = || ["l.B.oantt", "judged"].map(|it| std::fs::read(dir.join(it)).unwrap());
        let before = kept();
        for (more, by_need) in [
            ("", true),
            ("c : N\nc = ?\n\nd : N\nd = N\n", true),
            ("c : l.D.k\nc = (\n", false),
            ("c : N\nc = l.C.k\n", false),
            ("c : Nope\nc = l.D.k\n", true),
        ] {
            let text = format!("{b}{}{more}", if more.is_empty() { "" } else { "\n" });
            let [lean, whole] =
                [false, true].map(|it| crate::session::check_path(&at, &text, opts(it)));
            let said = |c: &crate::session::Checked| {
                let of = |d: &crate::session::DeclReport| {
                    let errors = Vec::from_iter(d.errors.iter().map(|e| e.words().into_owned()));
                    (d.name.clone(), d.status, d.goals.len(), errors)
                };
                let amiss =
                    (c.modules.iter().flat_map(|m| &m.decls)).filter(|d| !d.errors.is_empty());
                let all = Vec::from_iter(amiss.chain(&c.decls).map(of));
                (c.verdict(), c.stopped.is_some(), c.modules.len(), all)
            };
            assert_eq!(said(&lean), said(&whole));
            let lone = |c: &crate::session::Checked| c.globals.lookup("l.A.lone").is_some();
            assert_eq!(lone(&lean) != lone(&whole), by_need, "{more}");
            assert!(before == kept(), "{more}");
        }
    });
}

/// A checked file is held to each symbol that a long `unfolding` line opens, whether its groups were elaborated or taken from their records.
#[test]
fn a_file_reads_what_a_long_line_opens_one_by_one() {
    let low = |line: &str| {
        let many = String::from_iter((1..70).map(|k| format!("f{k} : N\nf{k} = z\n\n")));
        let names = String::from_iter((0..70).map(|k| format!(" f{k}")));
        format!(
            "from A use N, z\n\npub g : N\ng = z\n\nf0 : N\n{line}f0 = z\n\n{many}unfoldable pub all : N\nunfolding{names}\nall = z\n"
        )
    };
    let (opens, shut) = (low("unfolding g\n"), low(""));
    let top = "from A use N, z\nfrom L use g, all\n\nu : Id N g z\nunfolding all\nu = refl\n";
    for from_records in [false, true] {
        let room = Room::new(&format!("long-line-{from_records}"));
        let run = |low: &str, top: &str| {
            let texts = [("A", A), ("L", low), ("T", top)];
            run_over(&texts, &["T"], over(room.0.join("c"), false))
        };
        assert!(run(&opens, top).accepted());
        let top = format!(
            "{top}{}",
            if from_records { "\nv : N\nv = z\n" } else { "" }
        );
        let again = run(&opens, &top);
        let reused = (again.module("T").expect("T").decls.iter()).any(|d| d.reused);
        assert!(again.accepted() && reused == from_records);
        assert!(!run(&shut, &top).accepted(), "{from_records}");
    }
}

/// What lists the arguments of a `use` line is there when a print reads it, and a module that is passed on at arguments can be opened after the module that it denotes.
#[test]
fn applied_modules_are_loaded_by_need() {
    let m = "from A use N\nmod M (n : N) where\n\npub data T : Type 0 where\n  t : T\n";
    let g = "from A use N, x, z\n\npub h : (M.T x → N) → N\nh f = z\n";
    let below = [
        ("A", A),
        ("M", m),
        ("G", g),
        ("F", "pub from M A.x use T\n"),
        ("Kid", "pub use M A.x as Q\n"),
        ("P", "pub use Kid.Q\n"),
    ];
    for (top, more) in [
        (
            "from A use N\nfrom G use h\nfrom F use T\n",
            "b : N\nb = h N\n",
        ),
        (
            "from A use N\nfrom G use h\nuse F as Q\n",
            "b : N\nb = h N\n",
        ),
        ("use P\n", "b : P.Q.T\nb = P.Q.t\n"),
    ] {
        let edited = format!("{top}\n{more}");
        let with = |top| Vec::from_iter(below.into_iter().chain([("B", top)]));
        let (by_need, _) = both_ways("applied", &with(top), &with(&edited), &["B"]);
        assert!(by_need.first_attempt.is_none(), "{edited}");
    }
}

/// A module that passes on a name whose argument was refused is checked again when the argument comes to rest on an axiom.
#[test]
fn an_argument_that_comes_to_be_admitted_is_seen_by_who_passes_the_name_on() {
    let room = Room::new("argument-admitted");
    let rests_on = |h: &str| {
        let x = format!("from A use N\n\naxiom pub ax : N\n\npub h : N\nh = {h}\n");
        let m = "from A use N\nmod M (n : N) where\n\npub c : N\nc = n\n";
        let (f, top) = ("pub from M X.h use c\n", "pub from F use c\n");
        let texts = [("A", A), ("X", &*x), ("M", m), ("F", f), ("Top", top)];
        let c = run_over(&texts, &["Top"], over(room.0.clone(), false));
        c.module("Top").expect("reported").rests_on.len()
    };
    assert_eq!(["N", "ax"].map(rests_on), [0, 1]);
}

/// An axiom that nobody asks for is reported all the same, and has no view of the kernel's. (Asking for the views does not panic.)
#[test]
fn an_axiom_that_stays_out_has_no_view() {
    let a = format!("{A}\naxiom pub given : N\n");
    let b = "from A use N, y\n\nabbrev pub b : N\nb = y\n";
    let edited = format!("{b}\nabbrev pub c : N\nc = b\n");
    let (before, after) = ([("A", &*a), ("B", b)], [("A", &*a), ("B", &*edited)]);
    let (by_need, whole) = both_ways("no-view", &before, &after, &["A", "B"]);
    for (c, held) in [(&by_need, false), (&whole, true)] {
        let at = c.modules.iter().position(|m| m.name == "A").expect("A");
        let views = crate::report::library_kernel_views(c).swap_remove(at);
        let there: Vec<bool> = views.iter().map(Option::is_some).collect();
        assert_eq!(there, [held]);
    }
}

/// A module's checked file that a run by need writes has every read of what entered while the module was elaborated, between two of its groups too. So it falls when that changes.
/// (An item that enters late lies among the ids of the module in hand. Taken for the module's own, it would be left out of the reads.)
#[test]
fn what_enters_between_two_groups_is_read() {
    let m = "from A use N, z, s, x, lone\n\nabbrev pub first : N\nfirst = x\n\nabbrev pub second : Id N lone (s z)\nsecond = refl\n";
    let room = Room::new("by-need-between");
    let [lean, full] = ["lean", "full"].map(|dir| room.0.join(dir));
    for (dir, wanted) in [(&lean, false), (&full, true)] {
        assert!(run_over(&[("A", A)], &["A"], over(dir.clone(), wanted)).accepted());
        // (`A` is taken from its file, and `M` is elaborated over it)
        let c = run_over(
            &[("A", A), ("M", m)],
            &["A", "M"],
            over(dir.clone(), wanted),
        );
        assert!(c.accepted() && c.first_attempt.is_none());
        assert_eq!(holds(&c, "A.y"), wanted);
    }
    assert!(files(&lean) == files(&full), "the two leave other files");
    let other = A.replace("lone = s z", "lone = z");
    for (dir, wanted) in [(&lean, false), (&full, true)] {
        let c = run_over(
            &[("A", &other), ("M", m)],
            &["A", "M"],
            over(dir.clone(), wanted),
        );
        let of_m = c.modules.iter().find(|m| m.name == "M").expect("reported");
        assert!(
            !matches!(of_m.origin, ModuleOrigin::Artifact { .. }),
            "session wanted: {wanted}: {:?}",
            of_m.origin
        );
    }
    assert!(files(&lean) == files(&full), "the two leave other files");
}

/// The axioms that a declaration rests on are listed in the order of their module's text, whichever was asked for first.
#[test]
fn axioms_are_listed_in_the_order_of_their_text() {
    let low = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\naxiom pub p : Two\n\naxiom pub q : Two\n\npub pick : Two → Two → Two\npick a b = a\n";
    let top = "from Low use Two, p, q, pick\n\npub late : Two\nlate = q\n\npub early : Two\nearly = p\n\npub both : Two\nboth = pick late early\n";
    let edited = format!("{top}-- edited\n");
    let (before, after) = (
        [("Low", low), ("Top", top)],
        [("Low", low), ("Top", &*edited)],
    );
    let (by_need, whole) = both_ways("axioms", &before, &after, &["Low", "Top"]);
    for c in [&by_need, &whole] {
        let of_top = c
            .modules
            .iter()
            .find(|m| m.name == "Top")
            .expect("reported");
        let both = of_top
            .decls
            .iter()
            .find(|d| d.name == "both")
            .expect("reported");
        assert_eq!(both.depends_on_axioms, ["Low.p", "Low.q"]);
    }
    assert!(by_need.first_attempt.is_none());
}

/// Whether a name is taken is answered for what has not entered as for what has: the question is a read of the group's, and its answer is saved.
#[test]
fn a_name_is_taken_by_what_has_not_entered() {
    let b = "from A use N, x\n\nabbrev pub b : N\nb = x\n";
    let edited = format!("{b}-- edited\n");
    let (before, after) = ([("A", A), ("B", b)], [("A", A), ("B", &*edited)]);
    let (by_need, _) = both_ways("name-taken", &before, &after, &["A", "B"]);
    assert!(!holds(&by_need, "A.lone"));
    let (table, globals) = (&by_need.table, &by_need.globals);
    assert!(table.name_taken(globals, "A.lone") && table.name_taken(globals, "A.x"));
    assert!(!table.name_taken(globals, "A.none") && !table.name_taken(globals, "lone"));
}

/// The header brings a library's own `Path`, which unfolds to the type of paths, and a group that does not say `Path` is refused with a type of paths in the message. How that type is
/// written goes by the library's definition, which antt looks up by its name. It has entered with the header, so the check does not start over.
#[test]
fn the_headers_own_path_enters_with_the_header() {
    let lib = "abbrev pub Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\npub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub same : (i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ]\nsame = λ i. z\n";
    let top = "from Lib use Path, N, z, s, same\n\nabbrev pub fine : N\nfine = z\n";
    let edited = format!("{top}\nabbrev pub wrong : N\nwrong = same\n");
    let (before, after) = (
        [("Lib", lib), ("Top", top)],
        [("Lib", lib), ("Top", &*edited)],
    );
    let (by_need, whole) = both_ways("path", &before, &after, &["Lib", "Top"]);
    assert!(!whole.accepted() && by_need.first_attempt.is_none());
    assert!(holds(&by_need, "Lib.Path"));
}

/// The words for a missing case read the patterns that the header brings, in a group that names none of them.
#[test]
fn the_headers_patterns_enter_with_the_header() {
    let lib = format!("{A}\npattern abbrev pub two+ : N → N\ntwo+ n = s (s n)\n");
    let top = "from Lib use N, z, s, two+\n\nabbrev pub fine : N\nfine = z\n";
    let edited = format!("{top}\nd : N → N\nd z = z\n");
    let [before, after] = [top, &*edited].map(|top| [("Lib", &*lib), ("Top", top)]);
    let (by_need, whole) = both_ways("patterns", &before, &after, &["Lib", "Top"]);
    assert!(!whole.accepted() && by_need.first_attempt.is_none());
}

/// What a run under `allow_holes` says of holes: of each declaration that a report tells of, its status, its goals with their texts, and which holes and axioms stand under it.
fn said_of_holes(c: &LibraryChecked) -> Vec<String> {
    (c.modules
        .iter()
        .flat_map(|m| m.decls.iter().map(move |d| (m, d))))
    .map(|(m, d)| {
        let goals: Vec<_> = (d.goals.iter())
            .map(|g| (g.span, g.context_text(), g.goal_text()))
            .collect();
        format!(
            "{}.{} {:?} assumed {} goals {goals:?} on holes {:?} on axioms {:?}",
            m.name, d.name, d.status, d.assumed, d.depends_on_holes, d.depends_on_axioms
        )
    })
    .collect()
}

/// [`both_ways`] under `allow_holes`, the filling run too. Beside what that holds together: what is said of holes, and the kernel's list of what is assumed.
fn both_ways_over_holes(
    tag: &str,
    before: &[(&str, &str)],
    after: &[(&str, &str)],
    roots: &[&str],
) -> (LibraryChecked, LibraryChecked) {
    let room = Room::new(&format!("by-need-holes-{tag}"));
    let [filled, lean, full] = ["filled", "lean", "full"].map(|dir| room.0.join(dir));
    fn with_holes(
        dir: std::path::PathBuf,
        session_wanted: bool,
    ) -> impl FnOnce(crate::session::CheckOptions) -> crate::session::CheckOptions + Send {
        move |opts| crate::session::CheckOptions {
            allow_holes: true,
            ..over(dir, session_wanted)(opts)
        }
    }
    let cold = run_over(before, roots, with_holes(filled.clone(), true));
    let refused = |line: &String| line.contains("Rejected") || !line.contains("stopped None");
    assert!(
        !said(&cold).iter().any(refused),
        "PREMISE: {:#?}",
        said(&cold)
    );
    super::edits::copy_dir(&filled, &lean);
    super::edits::copy_dir(&filled, &full);
    let by_need = run_over(after, roots, with_holes(lean.clone(), false));
    let whole = run_over(after, roots, with_holes(full.clone(), true));
    assert_eq!(said(&by_need), said(&whole));
    assert_eq!(said_of_holes(&by_need), said_of_holes(&whole));
    // (What is said of holes does not hang on what the cache held: with nothing edited, each declaration that has a hole or rests on one is told as the run that
    // elaborated it told it, goals and all.)
    if before == after {
        let on_holes = |c: &LibraryChecked| -> Vec<String> {
            (said_of_holes(c).into_iter())
                .filter(|line| !line.contains("on holes []") || !line.contains("goals []"))
                .collect()
        };
        assert_eq!(on_holes(&by_need), on_holes(&cold));
    }
    assert_eq!(
        by_need.globals.trust_report().assumed,
        whole.globals.trust_report().assumed
    );
    assert!(files(&lean) == files(&full), "the two leave other files");
    assert!(by_need.first_attempt.is_none());
    (by_need, whole)
}

fn unopened(c: &LibraryChecked) -> Vec<&str> {
    use crate::session::CheckedFile;
    (c.modules.iter())
        .filter(|m| matches!(m.checked_file, CheckedFile::Held(how) if how.unopened()))
        .map(|m| m.name.as_str())
        .collect()
}

/// A hole, a definition of its module that rests on it, and one that nothing cites.
const HOLED: &str = "from A use N, y\n\nabbrev pub h : N\nh = ?\n\nabbrev pub k : N\nk = h\n\nabbrev pub idle : N\nidle = y\n";
/// It has no hole of its own, and stands above one.
const ABOVE: &str =
    "from A use N\nfrom H use h\n\nabbrev pub m : N\nm = h\n\nabbrev pub spare : N\nspare = h\n";
/// A hole whose signature rests on the hole below.
const HOLED_ABOVE: &str = "from A use N\nfrom H use h\n\nabbrev pub g : Id N h h\ng = ?\n";
/// It reaches no hole.
const CLEAR: &str = "from A use N, y\n\nabbrev pub c : N\nc = y\n";

/// Under `allow_holes` too a module is left unopened, and loaded by need if it is opened after all: but not one whose checked file states a hole, nor one that may rest on a hole, which are
/// loaded whole at their own turns. So every hole is in the kernel with all that can rest on it, and what rests on which is worked out as ever, and told. With nothing edited, the two
/// modules with holes and the one that rests on a hole are loaded, with what their items need, and the one that reaches none is left.
#[test]
fn under_allow_holes_a_file_that_states_a_hole_or_rests_on_one_is_loaded_whole_and_the_others_are_left()
 {
    let texts = [
        ("A", A),
        ("H", HOLED),
        ("M", ABOVE),
        ("G", HOLED_ABOVE),
        ("C", CLEAR),
    ];
    let roots = ["A", "H", "M", "G", "C"];
    let (by_need, whole) = both_ways_over_holes("left", &texts, &texts, &roots);
    assert_eq!(unopened(&by_need), ["C"]);
    assert_eq!(unopened(&whole), Vec::<&str>::new());
    let assumed = crate::session::trust_but_for_idle_axioms(&by_need.globals).assumed;
    assert_eq!(assumed, ["G.g".into(), "H.h".into()]);
    let of_g = said_of_holes(&by_need);
    assert!(
        of_g.iter()
            .any(|line| line.starts_with("G.g ") && line.contains("on holes [\"H.h\"]")),
        "{of_g:#?}"
    );
    // (a module with no hole of its own, taken from the cache: each declaration of it that rests on the hole has a row that says so)
    for name in ["M.m ", "M.spare "] {
        assert!(
            of_g.iter()
                .any(|line| line.starts_with(name) && line.contains("on holes [\"H.h\"]")),
            "{of_g:#?}"
        );
    }
    // (of the holed module's own declarations too, and none for the one that rests on no hole)
    assert!(
        of_g.iter().any(|line| line.starts_with("H.k ")),
        "{of_g:#?}"
    );
    assert!(
        !of_g.iter().any(|line| line.starts_with("H.idle ")),
        "{of_g:#?}"
    );
    // (all of a module with a hole, or that rests on one, and of the modules below what its items need; nothing of the other)
    for (name, there) in [
        ("H.idle", true),
        ("A.y", true),
        ("A.lone", false),
        ("M.m", true),
        ("C.c", false),
    ] {
        assert_eq!(holds(&by_need, name), there, "{name}");
        assert!(holds(&whole, name), "{name}");
    }
}

/// A module that reaches a hole by its imports, and none of whose kernel items can rest on it, is left unopened like any other: there is nothing to say of it. That is
/// read off its file's directory. `B` imports the module with the hole and cites what rests on no hole there; `R` cites the one definition of a loaded module that rests on none; `T`
/// stands above `B` alone. `M` and `S` do rest on the hole, and are loaded and told, `S` through `M`.
#[test]
fn under_allow_holes_a_module_above_a_hole_none_of_whose_items_can_rest_on_it_is_left() {
    let beside = "from A use N\nfrom H use idle\n\npub b : N\nb = idle\n";
    let mixed = "from A use N, y\nfrom H use h\n\npub m : N\nm = h\n\npub clean : N\nclean = y\n";
    let on_the_clean_one = "from A use N\nfrom M use clean\n\npub r : N\nr = clean\n";
    let on_the_other = "from A use N\nfrom M use m\n\npub s : N\ns = m\n";
    let higher = "from A use N\nfrom B use b\n\npub t : N\nt = b\n";
    let texts = [
        ("A", A),
        ("H", HOLED),
        ("B", beside),
        ("M", mixed),
        ("R", on_the_clean_one),
        ("S", on_the_other),
        ("T", higher),
    ];
    let roots = ["A", "H", "B", "M", "R", "S", "T"];
    let (by_need, _) = both_ways_over_holes("beside", &texts, &texts, &roots);
    let mut left = unopened(&by_need);
    left.sort();
    assert_eq!(left, ["B", "R", "T"]);
    let told = said_of_holes(&by_need);
    for (name, is_told) in [
        ("M.m ", true),
        ("S.s ", true),
        ("M.clean ", false),
        ("B.b ", false),
        ("R.r ", false),
        ("T.t ", false),
    ] {
        let on_the_hole =
            |line: &String| line.starts_with(name) && line.contains("on holes [\"H.h\"]");
        assert_eq!(told.iter().any(on_the_hole), is_told, "{name}: {told:#?}");
    }
    for (name, there) in [
        ("B.b", false),
        ("R.r", false),
        ("T.t", false),
        ("S.s", true),
    ] {
        assert_eq!(holds(&by_need, name), there, "{name}");
    }
}

/// The way to a hole may lead through another module's DATA TYPE or RECORD: `u` and `v` mention no definition at all. What reaches the module and mentions neither is left unopened.
#[test]
fn under_allow_holes_what_rests_on_a_hole_through_another_modules_type_is_told() {
    let holed = "from A use N\n\npub h : N\nh = ?\n";
    let types = "from A use N\nfrom H use h\n\npub data T : Type 0 where\n  mk : Id N h h → T\n\npub record R : Type 0 where\n  pub f : Id N h h\n";
    let by_the_data = "from D use T\n\npub u : T → T\nu t = t\n";
    let by_the_record = "from D use R\n\npub v : R → R\nv r = r\n";
    let texts = [
        ("A", A),
        ("H", holed),
        ("D", types),
        ("U", by_the_data),
        ("V", by_the_record),
        (
            "W",
            "from A use N\nfrom U use u\n\npub w : N → N\nw n = n\n",
        ),
    ];
    let roots = ["A", "H", "D", "U", "V", "W"];
    let (by_need, _) = both_ways_over_holes("types", &texts, &texts, &roots);
    assert_eq!(unopened(&by_need), ["W"]);
    let told = said_of_holes(&by_need);
    for name in ["D.T ", "D.R ", "U.u ", "V.v "] {
        let on_the_hole =
            |line: &String| line.starts_with(name) && line.contains("on holes [\"H.h\"]");
        assert!(told.iter().any(on_the_hole), "{name}: {told:#?}");
    }
}

/// A module that is elaborated above a module with no hole of its own, which stands above a hole: the middle one is loaded whole, and the new declaration is told to rest on the hole.
#[test]
fn what_is_elaborated_over_a_cached_module_is_told_of_the_hole_beneath() {
    let top = "from A use N\nfrom M use m\n\nabbrev pub t : N\nt = m\n";
    let edited = format!("{top}\nabbrev pub u : N\nu = m\n\nabbrev pub v : N\nv = ?\n");
    let before = [("A", A), ("H", HOLED), ("M", ABOVE), ("T", top)];
    let after = [("A", A), ("H", HOLED), ("M", ABOVE), ("T", &*edited)];
    let (by_need, whole) = both_ways_over_holes("above", &before, &after, &["A", "H", "M", "T"]);
    let told = said_of_holes(&by_need);
    assert!(
        told.iter()
            .any(|line| line.starts_with("T.u ") && line.contains("on holes [\"H.h\"]")),
        "{told:#?}"
    );
    for (name, there) in [("M.m", true), ("M.spare", true), ("H.idle", true)] {
        assert_eq!(holds(&by_need, name), there, "{name}");
        assert!(holds(&whole, name), "{name}");
    }
}

/// A module with a hole is loaded whole, with the names that its imports only pass on.
#[test]
fn a_whole_load_finds_what_an_import_passes_on() {
    let (i, f) = ("pub x : Type 1\nx = Type 0\n", "pub from I use x\n");
    let m = "from F use x\n\npub e : Type 1\ne = ?\n";
    let before = [("I", i), ("F", f), ("M", m), ("U", "")];
    let after = [("I", i), ("F", f), ("M", m), ("U", "from M use e\n")];
    both_ways_over_holes("passed-on", &before, &after, &["U", "M"]);
}

/// What rests on a hole is worked out anew in every run, and stored nowhere. A hole is dug two modules beneath a module whose checked file stands, since its
/// check never looked at the module with the hole: the module is taken from the cache, and is told to rest on the hole. The hole is filled again: nothing is said of it any more.
#[test]
fn a_hole_that_is_dug_or_filled_beneath_a_cached_module_is_told_of_it() {
    let proved = "from A use N, y\n\npub h : N\nh = y\n";
    let holed = "from A use N, y\n\npub h : N\nh = ?\n";
    let middle = "from A use N\nfrom H use h\n\npub m : N\nm = h\n";
    let above = "from A use N\nfrom M use m\n\npub r : N\nr = m\n";
    let roots = ["A", "H", "M", "R"];
    let with = |h| [("A", A), ("H", h), ("M", middle), ("R", above)];
    let from_the_cache = |c: &LibraryChecked| {
        let r = c.modules.iter().find(|m| m.name == "R").expect("reported");
        matches!(r.origin, crate::session::ModuleOrigin::Artifact { .. })
    };
    let on_the_hole = |c: &LibraryChecked| {
        (said_of_holes(c).iter())
            .any(|line| line.starts_with("R.r ") && line.contains("on holes [\"H.h\"]"))
    };
    let (dug, _) = both_ways_over_holes("dug", &with(proved), &with(holed), &roots);
    assert!(from_the_cache(&dug), "PREMISE");
    assert!(on_the_hole(&dug), "{:#?}", said_of_holes(&dug));
    let (filled, _) = both_ways_over_holes("filled", &with(holed), &with(proved), &roots);
    assert!(from_the_cache(&filled), "PREMISE");
    assert!(!on_the_hole(&filled), "{:#?}", said_of_holes(&filled));
    assert!(unopened(&filled).contains(&"R"), "{:?}", unopened(&filled));
}

/// A report counts its declaration's helpers. `f` does not call its `where` function `g`, which rests on a hole: so the kernel's `f` does not mention the hole, and `f` is told to rest
/// on it all the same, by a run that elaborates it and by one that takes its module from the cache.
#[test]
fn a_where_function_that_is_not_called_counts_for_its_function_from_the_cache_too() {
    let uncalled =
        "from A use N, y\nfrom H use h\n\npub f : N\nf = y\n  where\n    g : N\n    g = h\n";
    let texts = [("A", A), ("H", HOLED), ("D", uncalled)];
    let (by_need, _) = both_ways_over_holes("uncalled", &texts, &texts, &["A", "H", "D"]);
    let told = said_of_holes(&by_need);
    assert!(
        told.iter()
            .any(|line| line.starts_with("D.f ") && line.contains("on holes [\"H.h\"]")),
        "{told:#?}"
    );
}

/// Where no cached file states a hole, a run under `allow_holes` loads what a run without it loads. (The module that is elaborated has one.)
#[test]
fn under_allow_holes_where_no_file_states_a_hole_what_nobody_asks_for_stays_out() {
    let b = "from A use N, y, lone\n\nabbrev pub b : N\nb = y\n";
    let edited = format!("{b}\nabbrev pub c : N\nc = ?\n");
    let (before, after) = ([("A", A), ("B", b)], [("A", A), ("B", &*edited)]);
    let (by_need, whole) = both_ways_over_holes("none", &before, &after, &["A", "B"]);
    for (name, there) in [("A.y", true), ("A.x", true), ("A.lone", false)] {
        assert_eq!(holds(&by_need, name), there, "{name}");
        assert!(holds(&whole, name), "{name}");
    }
}

/// A group that comes upon an item which has not entered: its run counts for nothing, and the check starts over with every module loaded whole. So it says and writes what a whole
/// load does. (No text is known that does it. Here a planted fault lets nothing enter before a group begins.)
#[test]
fn a_group_that_comes_upon_what_has_not_entered_makes_the_check_start_over() {
    let b = "from A use N, y\n\nabbrev pub b : N\nb = y\n";
    let edited = format!("{b}\nabbrev pub c : N\nc = y\n");
    let room = Room::new("by-need-miss");
    let [lean, full] = ["lean", "full"].map(|dir| room.0.join(dir));
    for dir in [&lean, &full] {
        assert!(run_over(&[("A", A), ("B", b)], &["A", "B"], over(dir.clone(), true)).accepted());
    }
    let after = [("A", A), ("B", &*edited)];
    let dir = lean.clone();
    let by_need = run_over(&after, &["A", "B"], move |opts| {
        crate::by_need::NOTHING_ENTERS_AHEAD.set(true);
        over(dir, false)(opts)
    });
    let whole = run_over(&after, &["A", "B"], over(full.clone(), true));
    let given_up = by_need.first_attempt.as_deref().expect("it started over");
    assert_eq!(given_up.module, "A");
    assert_eq!(given_up.came_upon.as_deref(), Some("A.y"));
    assert!(
        format!("{:?}", given_up.why).contains("A.y"),
        "{:?}",
        given_up.why
    );
    assert_eq!(said(&by_need), said(&whole));
    assert!(by_need.accepted() && files(&lean) == files(&full));
}

/// `two` and `inner` are abstract, `two` unfolds `inner`, and the proof of `fact` names a lemma and an axiom that its statement does not.
const SEALED: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\naxiom pub given : N\n\npub lemma : N\nlemma = given\n\npub fact : N\nfact = lemma\n\n\
    unfoldable pub both : N → N → N\nboth z z = z\nboth z (s m) = m\nboth (s n) z = both n z\nboth (s n) (s m) = s (both n m)\n\n\
    unfoldable pub inner : N → N\ninner z = s z\ninner (s n) = s (inner n)\n\nunfoldable pub two : N\nunfolding inner\ntwo = inner (s z)\n\nabbrev pub under : N → N\nunfolding inner\nunder n = inner n\n";

/// `B`, checked over `SEALED`'s file with `more` added to it.
fn over_sealed(tag: &str, more: &str) -> (LibraryChecked, LibraryChecked) {
    let b = "from A use N, z, s, fact, two, inner, both, under\n\nabbrev pub b : N\nb = fact\n";
    let edited = format!("{b}\n{more}");
    let (before, after) = ([("A", SEALED), ("B", b)], [("A", SEALED), ("B", &*edited)]);
    both_ways(tag, &before, &after, &["A", "B"])
}

fn withheld(c: &LibraryChecked) -> Vec<String> {
    let report = c.globals.trust_report();
    report.withheld.iter().map(|d| d.to_string()).collect()
}

/// A named abstract definition enters by its statement. What its body names stays out, but for the axioms under it, which are told as ever.
#[test]
fn an_abstract_definition_enters_by_its_statement() {
    let (by_need, whole) = over_sealed("statement", "pub c : N\nc = b\n");
    assert!(by_need.first_attempt.is_none() && by_need.accepted() == whole.accepted());
    assert_eq!(withheld(&by_need), ["A.fact.@unfolding"]);
    assert!(!holds(&by_need, "A.lemma") && holds(&by_need, "A.given"));
    let of_b = by_need.module("B").expect("reported");
    assert_eq!(of_b.decls[1].depends_on_axioms, ["A.given"]);
    assert!(withheld(&whole).is_empty());
}

/// The bodies come that an `unfolding` line opens, by name or by what its symbol entails, and so for an `unfold … in`. The others stay withheld.
#[test]
fn the_bodies_come_that_a_group_unfolds() {
    let by_a_line = "pub c : Id N two (s (s z))\nunfolding two\nc = refl\n";
    let by_a_form = "pub c : Id N two (s (s z))\nc = unfold two in refl\n";
    for (tag, more) in [("by-a-line", by_a_line), ("by-a-form", by_a_form)] {
        let (by_need, _) = over_sealed(tag, more);
        assert!(by_need.first_attempt.is_none(), "{tag}");
        let of_b = by_need.module("B").expect("reported");
        assert!(of_b.decls[1].errors.is_empty(), "{tag}");
        assert_eq!(withheld(&by_need), ["A.fact.@unfolding"], "{tag}");
    }
}

/// A refusal that asks for an `unfolding` line is tried with it, and a goal shows the call that a fired clause leaves, as in a session that holds every body.
#[test]
fn the_help_and_the_goals_read_as_with_every_body() {
    let refused = "pub c : Id N two (s (s z))\nc = refl\n";
    let goal = "pub c : (n : N) → Id N (inner (s n)) n\nunfolding inner\nc n = ?\n";
    let nested = "pub c : (n m : N) → Id N (both (s n) m) z\nunfolding both\nc n m = ?\n";
    let shut = "pub c : Id N (under z) (s z)\nc = ?\n";
    for (tag, more) in [
        ("sealed-help", refused),
        ("sealed-goal", goal),
        ("sealed-nested", nested),
        ("sealed-shut", shut),
    ] {
        let (by_need, _) = over_sealed(tag, more);
        assert!(by_need.first_attempt.is_none(), "{tag}");
    }
}

/// Where the help's runs give out it lists all that the definitions lead to. The bodies come that it goes through, and no other: not that of a definition which the module may not unfold.
#[test]
fn the_help_is_led_through_bodies_that_had_not_come() {
    let link = |k: usize, to: &str| format!("unfoldable pub T{k} : Type 0\nT{k} = {to}\n\n");
    let links: String = ((0..20).rev())
        .map(|k| link(k, &format!("T{}", k + 1)))
        .collect();
    let last = link(20, "N × Shut");
    let a = format!("{A}\npub Shut : Type 0\nShut = N\n\n{last}{links}");
    let b = "from A use z, T0\nuse A\n\n";
    let refused = format!("{b}pair : T0\npair = (z , z)\n");
    let (before, after) = ([("A", &*a), ("B", b)], [("A", &*a), ("B", &*refused)]);
    let (by_need, _) = both_ways("led-to", &before, &after, &["A", "B"]);
    assert!(by_need.first_attempt.is_none());
    let pair = &by_need.module("B").expect("reported").decls[0];
    let help = pair.unfolding_help.as_deref().expect("help");
    let led_to = help.leads_to.iter().filter_map(|a| a.written_as.as_deref());
    let rest = ["A.T17", "A.T18", "A.T19", "A.T20"];
    assert_eq!(led_to.collect::<Vec<_>>(), rest);
    assert_eq!(withheld(&by_need), ["A.Shut.@unfolding"]);
}

/// A group that asks for a body which has not come gives no verdict: the check starts over, and says what a whole load says. The same holds where a tactic's call asks for it.
#[test]
fn a_body_that_is_missed_starts_the_check_over() {
    for (tag, ty, clause) in [
        ("term", "Id N two (s (s z))", "c = refl"),
        ("call", "Id N (s (s z)) z → Id N two z", "c h = search"),
    ] {
        let b = format!("from A use N, z, s, two\n\npub c : {ty}\nunfolding two\n{clause}\n");
        let room = Room::new(&format!("by-need-missed-body-{tag}"));
        let [lean, full] = ["lean", "full"].map(|dir| room.0.join(dir));
        for dir in [&lean, &full] {
            run_over(&[("A", SEALED)], &["A"], over(dir.clone(), true));
        }
        let (both, dir) = ([("A", SEALED), ("B", &*b)], lean.clone());
        let by_need = run_over(&both, &["A", "B"], move |opts| {
            crate::by_need::NO_BODY_COMES_AHEAD.set(true);
            over(dir, false)(opts)
        });
        let whole = run_over(&both, &["A", "B"], over(full.clone(), true));
        assert_eq!(said(&by_need), said(&whole));
        assert!(by_need.first_attempt.is_some(), "{tag}: it started over");
        assert!(files(&lean) == files(&full));
    }
}

/// An edit of a body alone, which takes the axiom from under `fact`, reaches a module two above that has `fact` by its statement.
#[test]
fn an_axiom_that_leaves_a_withheld_body_leaves_the_lists_above() {
    let b = "from A use N, fact\n\npub b : N\nb = fact\n";
    let c = "from A use N\nfrom B use b\n\npub c : N\nc = b\n";
    let (clean, edited) = (
        SEALED.replace("lemma = given", "lemma = z"),
        format!("{c}-- edited\n"),
    );
    let before = [("A", SEALED), ("B", b), ("C", c)];
    let after = [("A", &*clean), ("B", b), ("C", &*edited)];
    for (tag, from, to, rests) in [("leaves", before, after, 0), ("comes", after, before, 1)] {
        let (by_need, _) = both_ways(tag, &from, &to, &["A", "B", "C"]);
        let of_c = by_need.module("C").expect("reported");
        assert_eq!(of_c.decls[0].depends_on_axioms.len(), rests, "{tag}");
    }
}

/// A name that a module passes on by `pub use` counts among what it rests on, and follows an edit of a body below.
#[test]
fn a_module_rests_on_what_it_passes_on() {
    let (line, clean) = (
        "pub from A use fact\n",
        SEALED.replace("lemma = given", "lemma = z"),
    );
    let (with, without) = ([("A", SEALED), ("F", line)], [("A", &*clean), ("F", line)]);
    for (from, to, rests) in [(with, without, 0), (without, with, 1), (with, with, 1)] {
        let (by_need, whole) = both_ways("passes-on", &from, &to, &["F"]);
        for c in [&by_need, &whole] {
            assert_eq!(c.module("F").expect("reported").rests_on.len(), rests);
        }
    }
    // (of a file with no axiom in it or beneath it, nothing is loaded for that)
    let none = clean.replace("axiom pub given : N\n\n", "");
    for (a, loads) in [(&*clean, true), (&*none, false)] {
        let (before, after) = ([("A", a), ("F", "")], [("A", a), ("F", line)]);
        let (by_need, _) = both_ways("passes-on-unloaded", &before, &after, &["A", "F"]);
        assert_eq!(holds(&by_need, "A.fact"), loads);
    }
    // (an axiom that nothing in its own module uses)
    let (a, line) = (("A", &*clean), "pub from A use given\n");
    let (by_need, _) = both_ways("an-axiom", &[a, ("F", "")], &[a, ("F", line)], &["A", "F"]);
    assert_eq!(by_need.module("F").expect("reported").rests_on.len(), 1);
}

/// A row that waits goes by the hash that its module's file shows for it. A file in which the list of what the module shows is damaged, and nothing else, is kept, and a whole load asks
/// nothing of the list. So of such a file every item is loaded when it is opened, and the check does not start over.
#[test]
fn a_file_whose_list_of_what_it_shows_is_damaged_is_loaded_whole() {
    let b = "from A use N, y\n\nabbrev pub b : N\nb = y\n";
    let room = Room::new("by-need-damaged-list");
    let [lean, full] = ["lean", "full"].map(|dir| room.0.join(dir));
    for dir in [&lean, &full] {
        assert!(run_over(&[("A", A), ("B", b)], &["A", "B"], over(dir.clone(), true)).accepted());
        let cache = crate::session::Cache {
            dir: dir.clone(),
            threads: 0,
        };
        let (at, mut bytes) = (cache.path_of("A"), Vec::new());
        bytes.extend(std::fs::read(&at).expect("A's checked file"));
        let header = crate::artifact::Header::parse(&bytes).expect("a header");
        let begins = header.body_start + header.items_body(&bytes).len();
        assert!(header.shows > 0);
        bytes[begins..begins + header.shows].fill(0);
        std::fs::write(&at, bytes).expect("written");
    }
    let texts = [("A", A), ("B", b)];
    let by_need = run_over(&texts, &["A", "B"], over(lean.clone(), false));
    let whole = run_over(&texts, &["A", "B"], over(full.clone(), true));
    assert_eq!(said(&by_need), said(&whole));
    assert!(by_need.accepted() && by_need.first_attempt.is_none());
    // (`B`, which read the list, was checked again, and `A` was opened for it. The run that wants the session judges `B`'s file in the session, and keeps it.)
    assert!(holds(&by_need, "B.b") && holds(&by_need, "A.lone"));
}

/// The loader panics while it loads an item: a fault of antt's. The panic ends the run, as it does where a file is loaded whole. The file that was being loaded is got out of the
/// next run's way, though another module's declaration asked for the item; no other file is. So the next run checks that module from its text, and goes through.
#[test]
fn a_panic_while_an_item_is_loaded_retires_the_file_that_holds_it() {
    let b = "from A use N, y\n\nabbrev pub b : N\nb = y\n";
    let edited = format!("{b}\nabbrev pub c : N\nc = y\n");
    let room = Room::new("by-need-panic");
    let dir = room.0.join("cache");
    assert!(run_over(&[("A", A), ("B", b)], &["A", "B"], over(dir.clone(), true)).accepted());
    let cache = crate::session::Cache {
        dir: dir.clone(),
        threads: 0,
    };
    let marked = |module: &str| {
        let bytes = std::fs::read(cache.path_of(module)).expect("a file");
        bytes.starts_with(b"--@ antt-source-only")
    };
    assert!(!marked("A") && !marked("B"));
    let after = [("A", A), ("B", &*edited)];
    let there = dir.clone();
    let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        run_over(&after, &["A", "B"], move |opts| {
            // (`y` mentions `x`, which is loaded with it)
            crate::by_need::PANICS_AT.set(Some("A.x"));
            over(there, false)(opts)
        })
    }));
    assert!(ended.is_err(), "the panic ends the run");
    assert!(marked("A") && !marked("B"));
    let healed = run_over(&after, &["A", "B"], over(dir.clone(), false));
    assert!(healed.accepted() && healed.first_attempt.is_none());
    // (the mark stays while the text and the build do: until then the module is checked from its text in every run, and so is what imports it)
    assert!(marked("A"));
}

/// A `directory` line that claims more bytes than stand before the two lists is refused when the file is parsed, as such a `shows` or `reads` line is.
#[test]
fn a_directory_line_that_claims_too_much_is_refused() {
    let room = Room::new("by-need-line");
    let dir = room.0.join("cache");
    assert!(run_over(&[("A", A)], &["A"], over(dir.clone(), true)).accepted());
    let cache = crate::session::Cache { dir, threads: 0 };
    let bytes = std::fs::read(cache.path_of("A")).expect("A's checked file");
    assert!(crate::artifact::Header::parse(&bytes).is_ok());
    let line = b"--@ directory ";
    let at = (bytes.windows(line.len()).position(|w| w == line)).expect("the line") + line.len();
    let end = at
        + bytes[at..]
            .iter()
            .position(|b| *b == b'\n')
            .expect("its end");
    let forged = [&bytes[..at], &b"999999999"[..], &bytes[end..]].concat();
    let refused = crate::artifact::Header::parse(&forged).expect_err("refused");
    assert!(
        refused.contains("the directory line claims 999999999 bytes"),
        "{refused}"
    );
}

/// A statement does not enter if what its file lists as an axiom under it is one no longer. (With no read asked, so that the file is taken.)
#[test]
fn what_a_statement_rests_on_is_an_axiom_still() {
    let (b, c) = (
        "from A use N, ax\n\npub f : N\nf = ax\n",
        "from A use N\nfrom B use f\n\npub c : N\nc = f\n",
    );
    let room = Room::new("by-need-still");
    let a = format!("{A}\naxiom pub ax : N\n");
    run_over(&[("A", &a), ("B", b)], &["B"], over(room.0.clone(), false));
    let a = format!("{A}\nabbrev pub ax : N\nax = z\n");
    run_over(&[("A", &a)], &["A"], over(room.0.clone(), false));
    let opts = over(room.0.clone(), false);
    let blind = run_over(&[("A", &a), ("B", b), ("C", c)], &["C"], move |stack| {
        crate::incr::NO_READ_IS_ASKED.set(true);
        opts(stack)
    });
    assert!(blind.first_attempt.is_some());
}

/// The checks of `after` over copies of `filled`, in drawn orders: those of `orders` in which `seen` is not what one job gives.
fn orders_that_differ<T: PartialEq>(
    (room, filled): (&Room, &str),
    (after, roots): (&[(&str, &str)], &[&str]),
    orders: std::ops::Range<u64>,
    seen: impl Fn(&LibraryChecked) -> T,
) -> Vec<u64> {
    let run = |order: Option<u64>| {
        let dir = room.0.join(format!("{order:?}"));
        super::edits::copy_dir(&room.0.join(filled), &dir);
        let drawn = order.map(|n| std::sync::Arc::new(crate::session::Drawn(4, n)) as _);
        seen(&run_over(after, roots, move |opts| CheckOptions {
            places: drawn,
            ..over(dir, false)(opts)
        }))
    };
    let alone = run(None);
    orders.filter(|n| run(Some(*n)) != alone).collect()
}

/// `B`'s first load opens `K` and is then refused at `X`, so `K` is left with no rows, and the check starts over. `A` projects a private field of `K`'s record. It is not to be
/// admitted meanwhile, nor its record kept for the second attempt.
#[test]
fn nothing_goes_by_a_load_that_was_refused() {
    let passed = |of: &str| {
        format!(
            "abbrev pub DD : Type 0\nDD = {of}DD\n\nabbrev pub RR : Type 0\nRR = {of}RR\n\nabbrev pub both : DD → N\nboth = {of}both\n"
        )
    };
    let i = format!("from Base use N\nuse J\n\n{}", passed("J."));
    let with = |a, b| {
        [
            ("Base", "pub data N : Type 0 where\n  z : N\n"),
            (
                "K",
                "pub data D : Type 0 where\n  c : D\n\npub record R : Type 0 where\n  f : D\n",
            ),
            ("X", "from Base use N, z\n\nabbrev pub x : N\nx = z\n"),
            (
                "J",
                "from Base use N\nfrom K use D, R\nfrom X use x\n\nabbrev pub DD : Type 0\nDD = D\n\nabbrev pub RR : Type 0\nRR = R\n\nabbrev pub both : D → N\nboth d = x\n",
            ),
            ("I", &*i),
            ("A", a),
            ("B", b),
        ]
    };
    let (room, roots) = (Room::new("refused-load"), ["A", "B"]);
    let (before, dir) = (
        with("from I use DD\n", "from I use both\n"),
        room.0.join("filled"),
    );
    assert!(run_over(&before, &roots, over(dir.clone(), true)).accepted());
    let path = crate::session::Cache { dir, threads: 0 }.path_of("X");
    let mut bytes = std::fs::read(&path).expect("X's checked file");
    // (the first byte of the items; the sums are made again, so the file passes while it is only judged)
    let items = crate::artifact::Header::parse(&bytes)
        .expect("a header")
        .body_start;
    bytes[items] ^= 1;
    std::fs::write(
        &path,
        crate::artifact::resealed(&bytes).expect("a body line"),
    )
    .expect("written");
    let after = with(
        "from I use DD, RR\n\npub g : RR → DD\ng r = r.f\n",
        "from Base use N, z\nfrom I use both\n\nabbrev pub b : N\nb = let q = both in z\n",
    );
    let seen = |c: &LibraryChecked| {
        assert!(c.first_attempt.is_some(), "PREMISE: the check starts over");
        c.module("A").expect("reported").verdict()
    };
    let differ = orders_that_differ((&room, "filled"), (&after, &roots), 56..77, seen);
    assert_eq!(differ, [0u64; 0]);
}

/// `K` names `Z` by a path behind a name that is refused: the edge comes with the reading, moves the order, and goes when `K` is filed. The reports stand as with one job.
#[test]
fn an_early_edge_that_goes_has_moved_the_order() {
    let b = "from A use N, z\n\npub b : N\nb = z\n";
    let texts = [
        ("A", A),
        ("B", b),
        ("C", b),
        ("D", b),
        ("K", "from A use N\n\npub bad : N\nbad = nope Z.w\n"),
        ("Z", "from A use N, z\n\npub w : N\nw = z\n"),
    ];
    let room = Room::new("early-edge");
    std::fs::create_dir_all(room.0.join("empty")).expect("a folder");
    let names = |c: &LibraryChecked| Vec::from_iter(c.modules.iter().map(|m| m.name.clone()));
    let differ = orders_that_differ(
        (&room, "empty"),
        (&texts, &["B", "C", "D", "K", "Z"]),
        0..32,
        names,
    );
    assert_eq!(differ, [0u64; 0]);
}

/// `P`'s file states a path, and its reading now stops at the line that names `H`, which has stopped. Ahead of its turn the paths cannot be set aside, so the reading is put off.
#[test]
fn a_reading_that_is_cut_short_can_be_put_off() {
    let p = "from A use N\nfrom H use h\n\npub p : N\np = Z.w\n\npub q : N\nq = h\n";
    let z = "from A use N, z\n\npub w : N\nw = z\n";
    let with = |b, h| [("A", A), ("B", b), ("C", b), ("H", h), ("P", p), ("Z", z)];
    let (room, roots) = (Room::new("cut-short"), ["B", "C", "P", "Z"]);
    let before = with("from A use N\n", "from A use N, z\n\npub h : N\nh = z\n");
    assert!(run_over(&before, &roots, over(room.0.join("filled"), true)).accepted());
    let after = with("from A use N, z\n\npub b : N\nb = z\n", "from Nope use x\n");
    let differ = orders_that_differ((&room, "filled"), (&after, &roots), 0..16, said);
    assert_eq!(differ, [0u64; 0]);
}

/// Another hand gives a definition its body while the walk is beneath it. The body leads to the axiom through `lemma`, which the walk has not met.
#[test]
fn a_body_that_comes_meanwhile_takes_no_axiom_away() {
    use antt_terms::globals::{ItemRef, PreparedItem};
    let (stack, trust) = (
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::trust::TrustedAdmission::granted_by_the_user,
    );
    let src = "axiom given : Type 0\n\nabbrev lemma : Type 0\nlemma = given\n";
    let mut g = crate::session::check_file_with(src, CheckOptions::on(stack)).globals;
    let [given, lemma] = ["given", "lemma"].map(|it| {
        g.lookup(&format!("{}.{it}", crate::session::TEXT_MODULE))
            .expect("admitted")
    });
    let ty = g.def(given).expect("held").ty;
    let p = g.prepare_withheld_definition("held", &[], ty, &[given]);
    let (held, p) = (p.id(), PreparedItem::Def(p));
    let checking = g.begin_checking(&[&p]);
    (checking.worker(stack).admit_trusted(trust(), p)).expect("on trust");
    g.finish_checking(checking);
    let mut other = g.hand();
    crate::elab::parts::MEANWHILE.set(Some(Box::new(move || {
        let ts = other.terms();
        let body = ts.add(antt_terms::syntax::Tm::Def(lemma, ts.level_args(&[])));
        other.give_body(trust(), held, body).expect("given");
    })));
    let under = crate::session::what_it_rests_on(&g, ItemRef::Def(held));
    assert!(g.def(held).expect("held").body.held().is_some(), "PREMISE");
    assert_eq!(under, [given.0]);
}

/// A second walk goes over the same table of answers while the first is beneath `top`, at each place in turn. It gives `held` its body, and sums `top` and what lies under it to the end.
#[test]
fn two_walks_over_one_table_of_answers_agree() {
    use antt_terms::globals::{ItemRef, PreparedItem};
    use antt_terms::syntax::Tm;
    let (stack, trust) = (
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::trust::TrustedAdmission::granted_by_the_user,
    );
    let src = "axiom given : Type 0\n\naxiom other : Type 0\n\nabbrev lemma : Type 0\nlemma = given\n\nabbrev both : Type 0\nboth = lemma → other\n";
    for waits in 0..4 {
        let mut g = crate::session::check_file_with(src, CheckOptions::on(stack)).globals;
        let [given, other, lemma, both] = ["given", "other", "lemma", "both"].map(|it| {
            g.lookup(&format!("{}.{it}", crate::session::TEXT_MODULE))
                .expect("admitted")
        });
        let ty = g.def(given).expect("held").ty;
        let p = g.prepare_withheld_definition("held", &[], ty, &[given]);
        let (held, p) = (p.id(), PreparedItem::Def(p));
        let checking = g.begin_checking(&[&p]);
        (checking.worker(stack).admit_trusted(trust(), p)).expect("on trust");
        g.finish_checking(checking);
        let of = |g: &antt_terms::Globals, d| g.terms().add(Tm::Def(d, g.terms().level_args(&[])));
        let pi = Tm::Pi(g.terms().name("x"), of(&g, both), of(&g, held));
        let body = g.terms().add(pi);
        let top = g.add_definition("top", &[], ty, body).expect("admitted");
        let (asks, mut second) = (crate::session::asks_what_rests_on(), g.hand());
        let (asks_too, met) = (asks.clone(), std::rc::Rc::new(std::cell::Cell::new(false)));
        let has_met = std::rc::Rc::clone(&met);
        let mut meanwhile: Box<dyn FnOnce()> = Box::new(move || {
            let body = of(&second, lemma);
            second.give_body(trust(), held, body).expect("given");
            assert_eq!(asks_too(&second, ItemRef::Def(top)), [given.0, other.0]);
            has_met.set(true);
        });
        for _ in 0..waits {
            meanwhile = Box::new(move || crate::elab::parts::MEANWHILE.set(Some(meanwhile)));
        }
        crate::elab::parts::MEANWHILE.set(Some(meanwhile));
        assert_eq!(asks(&g, ItemRef::Def(top)), [given.0, other.0]);
        assert!(met.get(), "PREMISE");
        let each = [held, lemma, both].map(|d| asks(&g, ItemRef::Def(d)));
        assert_eq!(each, [vec![given.0], vec![given.0], vec![given.0, other.0]]);
    }
}

const WITH_A_RECORD: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub record R : Type 0 where\n  pub f : N\n  pub g : N\n\nabbrev pub r : R\nr = record { f = z ; g = s z }\n\nabbrev pub x : N\nx = z\n\npub record C : Type 1 where\n  pub v : Type 0\n\ninstance abbrev pub i : C\ni = record { v = N }\n\nabbrev pub get : ⦃c : C⦄ → Type 0\nget ⦃c⦄ = c.v\n";

/// A record waits until something asks for it, for a field of it, or for an item that mentions it.
#[test]
fn a_record_enters_when_it_is_asked_for() {
    for (b, enters, accepted) in [
        ("from A use N, R, x\n\nb : N\nb = x\n", false, true),
        ("from A use R\n\nb : Type 0\nb = R\n", true, true),
        ("from A use N, r\n\nb : N\nb = r.g\n", true, true),
        ("from A use N, r\n\nb : N\nb = A.R.g r\n", true, true),
        (
            "from A use N, R, z\n\nb : R\nb = record { f = z ; g = z }\n",
            true,
            true,
        ),
        (
            "from A use N, R\n\nb : R → N\nb record { f = a ; g = c } = c\n",
            true,
            true,
        ),
        ("from A use get, i, z\n\nb : get\nb = z\n", false, true),
        ("pub from A use R\n", false, true),
        ("from A use N, r\n\nb : N\nb = r.h\n", true, false),
        ("from A use N, R\n\nb : N\nb = R.h\n", false, false),
        ("from A use N, x\n\nb : N\nb = f x\n", false, false),
        (
            "from A use N, x\n\nb : N\nunfolding A.R\nb = x\n",
            false,
            false,
        ),
    ] {
        let (before, after) = ([("A", WITH_A_RECORD)], [("A", WITH_A_RECORD), ("B", b)]);
        let room = Room::new("records-wait");
        let [lean, full] = ["lean", "full"].map(|dir| room.0.join(dir));
        assert!(run_over(&before, &["A"], over(lean.clone(), true)).accepted());
        super::edits::copy_dir(&lean, &full);
        let by_need = run_over(&after, &["B"], over(lean.clone(), false));
        let whole = run_over(&after, &["B"], over(full.clone(), true));
        assert_eq!(said(&by_need), said(&whole), "{b}");
        assert!(files(&lean) == files(&full), "{b}");
        assert_eq!(whole.accepted(), accepted, "{b} {:?}", said(&whole));
        assert!(by_need.first_attempt.is_none(), "{b}");
        let has_entered = by_need.globals.lookup_data("A.R").is_some();
        assert!(has_entered == enters || !accepted, "{b}");
    }
}

/// A row says that it is a record, and its item is a definition; or the other way round.
#[test]
fn a_row_that_waits_is_held_to_the_kind_of_its_item() {
    for (name, from, to) in [("x", "def", "record"), ("R", "record", "def")] {
        let (room, a) = (Room::new("kind-of-a-row"), ("A", WITH_A_RECORD));
        let dir = room.0.join("cache");
        assert!(run_over(&[a], &["A"], over(dir.clone(), true)).accepted());
        let cache = crate::session::Cache {
            dir: dir.clone(),
            threads: 0,
        };
        let bytes = std::fs::read(cache.path_of("A")).expect("A's checked file");
        let row = |it: &str| format!(r#""kernel":{{"{it}":"A.{name}"}},"kind":"{it}""#);
        let at = (bytes.windows(row(from).len())).position(|it| it == row(from).as_bytes());
        let (ahead, behind) = bytes.split_at(at.expect("the row"));
        let forged = [ahead, row(to).as_bytes(), &behind[row(from).len()..]].concat();
        let forged = crate::artifact::resealed(&forged).expect("a body line");
        std::fs::write(cache.path_of("A"), forged).expect("written");
        let b = ("B", "from A use N, R, x\n\nb : R → N\nb _ = x\n");
        let c = run_over(&[a, b], &["B"], over(dir, false));
        assert!(c.first_attempt.is_some() && !c.accepted(), "{name}");
    }
}
