// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which leaves of a header's `use` lines antt calls unused: `ModuleReport::unused`, `Checked::unused`.

use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

const M: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : N → N → N\nz + n = n\ns m + n = s (m + n)\n\nunfoldable pub d : N\nd = z\n\npub e : N\ne = z\n\npub record R : Type 0 where\n  pub f : N\n\npub r : R\nr = record { f = z }\n";

/// The file `entry`, the module `lib.App`, checked over `files`.
fn run(files: &[(&str, &str)], entry: &str) -> Checked {
    let map: Map<String, String> = (files.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let entry = entry.to_string();
    antt_terms::with_large_stack(move |stack| {
        let mut resolve = MemoryModules(map);
        check_with(&entry, "lib.App", &mut resolve, CheckOptions::on(stack))
    })
}

/// What antt calls unused in `entry`, as it is written there. The file is accepted.
fn unused(files: &[(&str, &str)], entry: &str) -> Vec<String> {
    let c = run(files, entry);
    assert!(
        c.accepted(),
        "{entry}: {:?}",
        c.decls.iter().flat_map(|d| &d.errors).next()
    );
    c.unused
        .iter()
        .map(|at| at.text(entry).to_string())
        .collect()
}

/// What antt calls unused in the module `module`, which `entry` imports.
fn unused_in(files: &[(&str, &str)], module: &str, entry: &str) -> Vec<String> {
    let c = run(files, entry);
    assert!(
        c.accepted(),
        "{entry}: {:?}",
        c.decls.iter().flat_map(|d| &d.errors).next()
    );
    let m = (c.modules.iter().find(|m| m.name == module)).expect("the module is reported");
    m.unused
        .iter()
        .map(|at| at.text(&m.src).to_string())
        .collect()
}

/// A leaf whose name the text never writes is unused, by itself, beside used ones, under an `as` name, and as a module. Each way of writing a
/// name uses its leaf: in a term, in a type, in a pattern, as a part of an operator, in a section, after `unfolding`, before a dot, behind a
/// qualifier, on an `open` line, at the head of a used leaf's path.
#[test]
fn a_leaf_is_unused_if_no_name_of_the_text_is_read_through_it() {
    let files = [("lib.M", M), ("lib.W", "pub use lib.M as Inner\n")];
    for (entry, expected) in [
        ("from lib.M use N, z, e\n\npub t : N\nt = z\n", vec!["e"]),
        (
            "from lib.M use N, z, z as y\n\npub data B : Type 0 where\n  z : B\n\npub t : N × N\nt = (z, y)\n",
            vec![],
        ),
        (
            "from lib.M use N, z\nfrom lib.M use e as other\n\npub t : N\nt = z\n",
            vec!["e as other"],
        ),
        (
            "from lib.M use N, z\nuse lib.M\n\npub t : N\nt = z\n",
            vec!["lib.M"],
        ),
        (
            "from lib.M use N, z\nuse lib.M as Q\n\npub t : N\nt = z\n",
            vec!["lib.M as Q"],
        ),
        (
            "from lib.M use N, z, s\n\npub t : N → N\nt z = z\nt (s n) = n\n",
            vec![],
        ),
        ("from lib.M use N, z, ◌+◌\n\npub t : N\nt = z + z\n", vec![]),
        (
            "from lib.M use N, z, ◌+◌\n\npub t : N → N\nt = z +◌\n",
            vec![],
        ),
        (
            "from lib.M use N, z, ◌+◌\n\npub t : N\nt = z\n",
            vec!["◌+◌"],
        ),
        (
            "from lib.M use N, z, d\n\npub t : N\nunfolding d\nt = z\n",
            vec![],
        ),
        (
            "from lib.M use N, z, R\n\npub t : N\nt = let g = R.f in z\n",
            vec![],
        ),
        ("use lib.M as Q\n\npub t : Q.N\nt = Q.z\n", vec![]),
        (
            "use lib.M as Q\nfrom Q use N, z, e\n\npub t : N\nt = z\n",
            vec!["e"],
        ),
        (
            "from lib.M use N, z\nuse lib.W as Q\nuse Q.Inner as P\nfrom P use e\n\npub t : N\nt = z\n",
            vec!["lib.W as Q", "Q.Inner as P", "e"],
        ),
        (
            "from lib.M use N\nuse lib.W as Q\nuse Q.Inner as P\npub from P use e\n\npub t : Type 0\nt = N\n",
            vec![],
        ),
        (
            "use lib.M\nfrom lib.M use N, e\n\npub t : N\nt = M.z\n",
            vec!["e"],
        ),
        (
            "from lib.M use d, e\n\npub t : lib.M.N\nt = lib.M.z\n",
            vec!["e"],
        ),
        (
            "from lib.M use N, R, r\n\nopen r use f\n\npub t : N\nt = f\n",
            vec!["R"],
        ),
        (
            "from lib.M use N, R, e\n\nrecord Q : Type 0 where\n  p : R\n  open p use *\n  x : (e : R) → Id N e.f f\n",
            vec!["e"],
        ),
    ] {
        assert_eq!(unused(&files, entry), expected, "{entry}");
    }
}

/// A second name of an item is unused where the text writes only the first, unless it alone brings the right to unfold the item.
#[test]
fn a_second_name_of_an_item_that_the_text_never_writes_is_unused() {
    let both = "pub from lib.M use e, e as also, ◌+◌, ◌+◌ as plus, d, s as next\nunfoldable pub from lib.M use d as open_d\n";
    let files = [("lib.M", M), ("lib.B", both)];
    for (brought, body, expected) in [
        ("e, also", "t = e", vec!["also"]),
        ("e, also", "t = also", vec!["e"]),
        ("e, also", "t = let x : N = e in also", vec![]),
        ("◌+◌, plus", "t = z + z", vec!["plus"]),
        ("◌+◌, plus", "t = plus z z", vec!["◌+◌"]),
        ("d, open_d", "unfolding open_d\nt = z", vec!["d"]),
        ("d, open_d", "unfolding d\nt = z", vec![]),
        ("also", "t = lib.M.e", vec![]),
    ] {
        let entry = format!(
            "from lib.M use N, z\nfrom lib.B use {brought}\n\npub o : N\no = z\n\npub t : N\n{body}\n"
        );
        assert_eq!(unused(&files, &entry), expected, "{entry}");
    }
    // (a name that a type shares with a module is written in `T.c`)
    let shared = [
        ("lib.T", "pub k : Type 1\nk = Type 0\n"),
        ("lib.D", "pub data T : Type 0 where\n  c : T\n"),
    ];
    let entry =
        "use lib.T\nfrom lib.D use T, T as L\n\npub t : L\nt = T.c\n\npub u : Type 1\nu = T.k\n";
    assert_eq!(unused(&shared, entry), Vec::<String>::new());
    let entry = "from lib.M use N, z, s\nfrom lib.B use next\n\npub t : N\nt = s z\n";
    assert_eq!(unused(&files, entry), vec!["next"]);
}

/// Effects of a `use` line with no use of its name behind them. In each text no name is resolved to what the leaf brings, and without the leaf the
/// text, or another module's, is refused or means something else. So the leaf counts as used. (Each was run with the leaf and without it.)
#[test]
fn a_leaf_that_something_leans_on_is_not_called_unused() {
    // the right to unfold an item comes with whichever leaf brings it
    let passes = ("lib.A", "pub from lib.M use d\n");
    let entry = "from lib.M use N, z\nfrom lib.A use d\nfrom lib.M use d as other\n\npub t : N\nunfolding d\nt = z\n";
    assert_eq!(unused(&[("lib.M", M), passes], entry), Vec::<String>::new());
    // a definition that hides a constructor of the prelude, so that a pattern binds the name
    let hides = ("lib.H", "from lib.M use N, z\n\npub refl : N\nrefl = z\n");
    let entry = "from lib.M use N, z\nfrom lib.H use refl\n\npub g : Id N z z → N\ng refl = z\n";
    assert_eq!(unused(&[("lib.M", M), hides], entry), Vec::<String>::new());
    // a leaf that joins a row which another line marks `pub`
    let two = (
        "lib.K",
        "pub from lib.M use d\nunfoldable from lib.M use d\n",
    );
    let entry = "from lib.M use N, z\nfrom lib.K use d\n\npub t : N\nunfolding d\nt = z\n";
    assert_eq!(
        unused_in(&[("lib.M", M), two], "lib.K", entry),
        Vec::<String>::new()
    );
    // (so where the leaf's path goes on through a module's row)
    let alias = ("lib.X", "pub use lib.M as Y\n");
    let two = (
        "lib.K",
        "pub from lib.X.Y use d\nunfoldable from lib.X.Y use d\n",
    );
    assert_eq!(
        unused_in(&[("lib.M", M), alias, two], "lib.K", entry),
        Vec::<String>::new()
    );
    // (so for a module's leaf, also of a module whose name is read as one atom: a module's name is held plain on both sides)
    for name in ["b", "x86_64"] {
        let module = format!("lib.{name}");
        let two = format!("pub use lib.{name}\nuse lib.{name}\n");
        let files = [
            ("lib.M", M),
            (&*module, "pub q : Type 1\nq = Type 0\n"),
            ("lib.K", &*two),
        ];
        let entry =
            "from lib.M use N, z\nuse lib.K\n\npub t : N\nt = z\n\npub u : Type 1\nu = K.NAME.q\n";
        assert_eq!(
            unused_in(&files, "lib.K", &entry.replace("NAME", name)),
            Vec::<String>::new(),
            "{name}"
        );
    }
    // what a module's lines bring, the modules below it may name: in a module that has a child every leaf counts
    let parent = ("lib.P", "pub mod C\nfrom lib.M use e\n");
    let child = (
        "lib.P.C",
        "from lib.M use N\nfrom lib.P use e\n\npub c : N\nc = e\n",
    );
    let entry = "from lib.M use N\nfrom lib.P.C use c\n\npub t : N\nt = c\n";
    assert_eq!(
        unused_in(&[("lib.M", M), parent, child], "lib.P", entry),
        Vec::<String>::new()
    );
    // a leaf gives every walk this file's own view of its module
    let m = (
        "lib.V",
        "pub mod C\n\nsecret : Type 1\nsecret = Type 0\n\npub x : Type 1\nx = Type 0\n",
    );
    let alias = ("lib.W", "pub use lib.V as N\n");
    let below = (
        "lib.V.C",
        "from lib.V use x\nuse lib.W\n\npub c : Type 1\nc = W.N.secret\n",
    );
    let entry = "from lib.V.C use c\n\npub t : Type 1\nt = c\n";
    assert_eq!(
        unused_in(&[m, alias, below], "lib.V.C", entry),
        Vec::<String>::new()
    );
}

/// Nothing is called unused in a text of which something went unread: behind a refusal in a declaration, or in a probe's contents.
#[test]
fn nothing_is_called_unused_where_something_went_unread() {
    let files = [("lib.M", M)];
    let c = run(&files, "from lib.M use N, z, e\n\npub t : N\nt = nope e\n");
    assert!(!c.accepted());
    assert!(c.unused.is_empty(), "{:?}", c.unused);
    let c = run(
        &files,
        "from lib.M use N, z, e\n\npub t : N\nt = {! nope e !}\n",
    );
    assert!(c.unused.is_empty(), "{:?}", c.unused);
}

/// Nor in a text that has a hole, empty or with a candidate in it: what the author writes there may use any leaf. The control: with the hole
/// filled, `e` is called unused.
#[test]
fn nothing_is_called_unused_in_a_text_with_a_hole() {
    let files = [("lib.M", M)];
    let text = |body: &str| format!("from lib.M use N, z, e\n\npub t : N\nt = {body}\n");
    assert_eq!(unused(&files, &text("z")), ["e"]);
    for hole in ["?", "?later", "{! z !}", "{! !}"] {
        let c = run(&files, &text(hole));
        assert!(c.unused.is_empty(), "{hole}: {:?}", c.unused);
    }
}

/// The reading ahead passes over a right side whose words it knows. A word that was a variable, a label or a name of a block above is not known as a path or as a leaf below.
#[test]
fn what_the_reading_ahead_passes_over_hides_no_path_and_no_use() {
    let other =
        "from lib.M use N, z\n\npub k : N\nk = z\n\npub record P : Type 0 where\n  pub k : N\n";
    let files = [("lib.M", M), ("oth.O", other), ("oth.O.P", other)];
    let head = "from lib.M use N, z, s, e\n\npub a : N\na = s z\n\npub b : N\nb = s (s z)\n\n";
    let of =
        |lib: &str| format!("record {{ O : record {{ k : N }} }} → N\nf {lib} = {lib}.O.k\n\n");
    for (rest, expected) in [
        ("pub c : N\nc = s a\n".to_string(), vec!["e"]),
        ("pub c : N\nc = s oth.O.k\n\npub d : N\nd = s oth.O.k\n\npub g : N\ng = e\n".into(), vec![]),
        (format!("pub f : {}pub c : N\nc = oth.O.k\n\npub d : N\nd = e\n", of("oth")), vec![]),
        ("pub f : N → N\nf e = s e\n\npub c : N\nc = s e\n".into(), vec![]),
        ("pub c : record { e : N }\nc = record { e = z }\n\npub d : N\nd = e\n".into(), vec![]),
        (
            "pub c : N\nc = g\n  where\n    oth : record { O : record { k : N } }\n    oth = record { O = record { k = z } }\n    g : N\n    g = oth.O.k\n\npub d : N\nd = oth.O.k\n\npub h : N\nh = e\n".into(),
            vec![],
        ),
    ] {
        assert_eq!(unused(&files, &format!("{head}{rest}")), expected, "{rest}");
    }
    let rooted = "from lib.M use N\n\npub f : N → N\nf «package» = package.oth.O.k\n";
    assert!(unused(&files, rooted).is_empty());
    let as_a_part = "from lib.M use N, z, ◌+◌ as ◌Id◌, ◌+◌ as plus\n\npub t : N → N → N\nt = lib.M.◌+◌\n\npub p : (Id) N z z → N\np q = z\n\npub b : N\nb = z Id z\n";
    assert_eq!(unused(&files, as_a_part), ["◌+◌ as plus"]);
    let in_a_block = "from lib.M use N, z\n\nabbrev v : record { oth : record { O : record { k : N } } }\nv = record { oth = record { O = record { k = z } } }\n\nmod _ (x : N) where\n  open v use oth\n  pub c : N\n  c = oth.O.k\n\npub d : N\nd = oth.O.k\n";
    assert!(unused(&files, in_a_block).is_empty());
    let spare = "from lib.M use N, z, z as y\n\npub data B : Type 0 where\n  y : B\n\npub t : N\nt = lib.M.z\n\npub u : N\nu = y\n";
    assert_eq!(unused(&files, spare), ["z"]);
    // (what is refused in a right side that has only known words still keeps the warnings back)
    let c = run(&files, &format!("{head}pub c : N\nc = nope\n"));
    assert!(!c.accepted() && c.unused.is_empty());
}

/// In every build the real scope check is held to what the reading ahead of it called unused (`session::no_unused_leaf_was_used`): where it uses
/// such a leaf, antt says that it has a bug, and does not go on to warn of a leaf that the text needs. The fault is planted: the reading ahead calls
/// unused the very leaves that it has used. Once in the file that is checked and once in a module that it imports, since each has a
/// caller of its own.
#[test]
fn a_leaf_that_was_called_unused_and_is_then_used_is_told_as_a_bug_in_antt() {
    use crate::session::{Fault, FaultAt, check_with_fault};
    // the words of the panic
    let broke = |files: &[(&str, &str)], entry: &str| -> String {
        let map: Map<String, String> = (files.iter())
            .map(|(n, s)| (n.to_string(), s.to_string()))
            .collect();
        let entry = entry.to_string();
        antt_terms::with_large_stack(move |stack| {
            let mut resolve = MemoryModules(map);
            let fault = Fault {
                declaration: String::new(),
                at: FaultAt::NamesAloneMiscall,
            };
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let opts = CheckOptions::on(stack);
                check_with_fault(&entry, "lib.App", &mut resolve, opts, fault).accepted()
            }))
            .map_err(|words| words.downcast_ref::<String>().cloned().unwrap_or_default())
            .expect_err("the two readings disagree")
        })
    };
    let told = |module: &str| {
        format!(
            "internal error: module `{module}`: its check used `N`, which a `use` line brings and an earlier pass over the text had found unused; this is a bug in antt"
        )
    };
    // (`lib.M` has no `use` line, so the file's own check is the first that can disagree)
    let words = broke(&[("lib.M", M)], "from lib.M use N, z\n\npub t : N\nt = z\n");
    assert!(words.starts_with(&told("lib.App")), "{words}");
    // (a module has its turn before the file that imports it, so the panic is the module's)
    let mid = "from lib.M use N, z\n\npub m : N\nm = z\n";
    let words = broke(
        &[("lib.M", M), ("lib.Mid", mid)],
        "from lib.M use N\nfrom lib.Mid use m\n\npub t : N\nt = m\n",
    );
    assert!(words.starts_with(&told("lib.Mid")), "{words}");
}

/// A `use` line that nothing uses counts for no module's place in the unfolding order. `uses` solves an implicit argument by
/// comparing `f _` with `q zero`, and which of the two conversion unfolds first, the one whose module stands higher, decides how many steps
/// that takes. `lib.Q` stands three high. `lib.F` stands two high, and four with a line for `lib.Mid` that counts. With the line unused `uses` takes
/// the steps that it takes without the line. The control: with the line used, it takes others.
#[test]
fn a_line_that_nothing_uses_raises_no_module() {
    let steps_of_uses = |line: &str, leans: &str| {
        let f = format!("from lib.N use ℕ\n{line}\nabbrev pub f : ℕ → ℕ\nf n = n\n{leans}");
        let files = [
            (
                "lib.N",
                "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
            ),
            (
                "lib.Low",
                "from lib.N use ℕ, zero\n\nabbrev pub low : ℕ\nlow = zero\n",
            ),
            (
                "lib.Mid",
                "from lib.N use ℕ\nfrom lib.Low use low\npub from lib.Low use low as below\n\nabbrev pub mid : ℕ\nmid = low\n",
            ),
            ("lib.F", f.as_str()),
            (
                "lib.Q",
                "from lib.N use ℕ\nfrom lib.Low use low\n\nabbrev pub q : ℕ → ℕ\nq n = n\n\nabbrev leans : ℕ\nleans = low\n",
            ),
        ];
        let c = run(
            &files,
            "from lib.N use ℕ, zero\nfrom lib.F use f\nfrom lib.Q use q\n\nabbrev pick : {m : ℕ} → Id ℕ (f m) (q zero) → ℕ\npick p = zero\n\nabbrev uses : ℕ\nuses = pick refl\n",
        );
        assert!(
            c.accepted(),
            "{:?}",
            c.decls.iter().flat_map(|d| &d.errors).next()
        );
        let uses = c.decls.iter().find(|d| d.name == "uses").expect("uses");
        (uses.steps.elaboration, uses.steps.kernel)
    };
    let without = steps_of_uses("", "");
    assert_eq!(steps_of_uses("from lib.Mid use mid\n", ""), without);
    assert_ne!(
        steps_of_uses(
            "from lib.Mid use mid\n",
            "\nabbrev leans : ℕ\nleans = mid\n"
        ),
        without,
        "PREMISE: the order of the two modules does not move the steps of `uses`"
    );
    let through = "use lib.Mid as M\nfrom M use mid\n";
    assert_eq!(steps_of_uses(through, ""), without);
    // (a line that brings only a second name of `low` raises nothing either)
    let leans_on = |name: &str| format!("\nabbrev leans : ℕ\nleans = {name}\n");
    let (one, both) = (
        "from lib.Low use low\n",
        "from lib.Low use low\nfrom lib.Mid use below\n",
    );
    let without = steps_of_uses(one, &leans_on("low"));
    assert_eq!(steps_of_uses(both, &leans_on("low")), without);
    assert_ne!(
        steps_of_uses(both, &leans_on("below")),
        without,
        "PREMISE: the line to `lib.Mid` does not move the steps of `uses`"
    );
}

/// The same where the module with the unused line is taken from its checked file, which states the leaf: it has the number there that it had when it
/// was elaborated. `Uses` is edited, and elaborated again over the files of the others. Its own file comes out as in a check from nothing.
#[test]
fn a_line_that_nothing_uses_raises_no_module_that_is_taken_from_its_file() {
    let root = std::env::temp_dir().join(format!("antt-unused-at-load-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let names = ["N", "Low", "Mid", "F", "Q", "Uses"];
    let run = |cache: &str, more: &str| {
        let texts = [
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n".to_string(),
            "from N use ℕ, zero\n\nabbrev pub low : ℕ\nlow = zero\n".to_string(),
            "from N use ℕ\nfrom Low use low\n\nabbrev pub mid : ℕ\nmid = low\n".to_string(),
            "from N use ℕ\nfrom Mid use mid\n\nabbrev pub f : ℕ → ℕ\nf n = n\n".to_string(),
            "from N use ℕ\nfrom Low use low\n\nabbrev pub q : ℕ → ℕ\nq n = n\n\nabbrev leans : ℕ\nleans = low\n".to_string(),
            format!("from N use ℕ, zero\nfrom F use f\nfrom Q use q\n\nabbrev pick : {{m : ℕ}} → Id ℕ (f m) (q zero) → ℕ\npick p = zero\n\nabbrev uses : ℕ\nuses = pick refl\n{more}"),
        ];
        let map: Map<String, String> = (names.iter().zip(texts))
            .map(|(n, s)| (n.to_string(), s))
            .collect();
        let dir = root.join(cache);
        let checked = antt_terms::with_large_stack({
            let dir = dir.clone();
            move |stack| {
                crate::session::check_modules(
                    &names.map(String::from),
                    &mut MemoryModules(map),
                    CheckOptions {
                        cache: Some(crate::session::Cache { dir, threads: 0 }),
                        ..CheckOptions::on(stack)
                    },
                )
                .expect("the session opens")
            }
        });
        assert!(checked.accepted(), "{cache}");
        let f = checked.module("F").expect("it is reported");
        let from_its_file = matches!(f.origin, crate::session::ModuleOrigin::Artifact { .. });
        let cache = crate::session::Cache { dir, threads: 0 };
        let file = std::fs::read(cache.path_of("Uses")).expect("the checked file of Uses");
        (from_its_file, file)
    };
    let more = "\nabbrev more : ℕ\nmore = zero\n";
    assert!(!run("warm", "").0);
    let (from_its_file, warm) = run("warm", more);
    assert!(from_its_file, "PREMISE: F was elaborated again");
    assert!(
        warm == run("fresh", more).1,
        "over the cache and from nothing"
    );
    let _ = std::fs::remove_dir_all(&root);
}
