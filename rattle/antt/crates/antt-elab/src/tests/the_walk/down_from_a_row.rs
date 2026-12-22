// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Down from a module that another passes on, where the file could not write the lower module's own path: its library does not declare that module's, or a module above it is private.
//! On a `use` line as in a term. A library's declared dependencies bound the first name of a path, and nothing else.

use super::*;

const APP: (&str, &str) = (
    "antt-project.json",
    r#"{"name": "app", "src": "app", "mounts": {"facade": "facade"}}"#,
);
const FACADE: (&str, &str) = (
    "facade/antt-project.json",
    r#"{"name": "facade", "src": ".", "mounts": {"deep": "../deep"}}"#,
);
const DEEP: (&str, &str) = ("deep/antt-project.json", r#"{"name": "deep", "src": "."}"#);
const OTHER_X: &str = "abbrev pub x : Type 1\nx = Type 0 → Type 0\n";

/// `app` declares `facade` alone. `facade.m` passes on `deep.p`, and `facade.Hid.K`, which stands below a private module. `reader` is the text of `app.R`.
fn three_libraries(tag: &str, reader: &str) -> Tree {
    Tree::new(
        tag,
        &[
            APP,
            FACADE,
            DEEP,
            ("deep/p.antt", "pub mod B\nmod Shut\n"),
            ("deep/p/B.antt", &format!("pub mod C\n\n{X}")),
            ("deep/p/B/C.antt", X),
            ("deep/p/Shut.antt", X),
            ("deep/q.antt", "pub mod B\n"),
            ("deep/q/B.antt", OTHER_X),
            ("facade/Lib.antt", "pub mod m\nmod Hid\n"),
            ("facade/Hid.antt", "pub mod K\n"),
            ("facade/Hid/K.antt", "pub mod B\n"),
            ("facade/Hid/K/B.antt", X),
            (
                "facade/m.antt",
                "pub use deep.p as PP\npub use facade.Hid.K\npub use deep as All\n",
            ),
            ("app/R.antt", reader),
        ],
    )
}

/// Each way in which a reader names the `x` of the module to which `path` leads from `facade.m`: its header, and the name.
fn ways_to(path: &str) -> Vec<String> {
    let (row, below) = path.split_once('.').expect("a row, and a way down");
    let last = path.rsplit('.').next().expect("a name");
    [
        (format!("from facade.m.{path} use x\n"), "x".to_string()),
        (format!("from facade.m.{row} use {below}.x\n"), "x".into()),
        (format!("use facade.m.{path}\n"), format!("{last}.x")),
        (format!("use facade.m.{path} as Z\n"), "Z.x".into()),
        (
            format!("use facade.m.{row} as Q\nfrom Q.{below} use x\n"),
            "x".into(),
        ),
        (
            format!("from Q.{below} use x\nuse facade.m.{row} as Q\n"),
            "x".into(),
        ),
        (
            format!("use facade.m as M\nfrom M.{path} use x as y\n"),
            "y".into(),
        ),
        (format!("use facade.m.{row} as Q\n"), format!("Q.{below}.x")),
        ("use facade.m as M\n".into(), format!("M.{path}.x")),
        (String::new(), format!("facade.m.{path}.x")),
        (String::new(), format!("package.facade.m.{path}.x")),
    ]
    .map(|(header, name)| format!("{header}\nabbrev pub t : Type 1\nt = {name}\n"))
    .to_vec()
}

/// What a check of `app.R` says of it: what stopped it, or why `t` is refused, or what `t` means. `cache`: over the tree's cache, where the meaning is not asked.
fn said_of_the_reader(tree: &Tree, cache: bool) -> String {
    let (pf, dir) = (tree.path("antt-project.json"), tree.path("cache"));
    antt_terms::with_large_stack(move |stack| {
        let p = crate::project::Project::read(&pf).expect("project file");
        let mut resolve = crate::session::ProjectModules::new(p, 0);
        let opts = CheckOptions {
            cache: cache.then_some(crate::session::Cache { dir, threads: 0 }),
            ..opts(stack)
        };
        let checked =
            check_modules(&["R".to_string()], &mut resolve, opts).expect("the session opens");
        let m = checked.module("app.R").expect("reported");
        let refused = (m.decls.iter().flat_map(|d| &d.errors)).map(|e| e.message.finding());
        match (&m.stopped, refused.collect::<Vec<_>>().join("; ")) {
            (Some(stopped), _) => stopped.message.finding(),
            (None, refused) if !refused.is_empty() => refused,
            _ if checked.accepted() => "accepted".to_string(),
            _ => "something below is refused".to_string(),
        }
    })
}

/// [`said_of_the_reader`] over the cache as it lies, from nothing, and over the cache again: the three agree.
fn said_warm_and_cold(tree: &Tree, what: &str) -> String {
    let said = [true, false, true].map(|cache| said_of_the_reader(tree, cache));
    assert!(said[0] == said[1] && said[0] == said[2], "{what}: {said:?}");
    said[0].clone()
}

fn t_means(tree: &Tree) -> String {
    let path = tree.path("app/R.antt");
    antt_terms::with_large_stack(move |stack| {
        let src = std::fs::read_to_string(&path).unwrap();
        let file = crate::session::check_path(&path, &src, opts(stack));
        assert!(file.accepted(), "{:?} {:?}", file.stopped, file.decls);
        file.normal_form("t").expect("it is admitted")
    })
}

/// By every way of writing it: a child and a grandchild of a module of a library that is not declared, a child of a module below a private one, and down from a library's root.
#[test]
fn a_path_goes_down_from_a_row_where_the_file_cannot_write_the_modules_own_path() {
    for (path, module) in [
        ("PP.B", "deep.p.B"),
        ("PP.B.C", "deep.p.B.C"),
        ("K.B", "facade.Hid.K.B"),
        ("All.p.B", "deep.p.B"),
    ] {
        for reader in ways_to(path) {
            let tree = three_libraries("down-from-a-row", &reader);
            assert_eq!(said_warm_and_cold(&tree, &reader), "accepted", "{reader}");
            assert_eq!(t_means(&tree), "Type 0", "{reader}");
            // (it needs the module that has the row, and the lowest on the way down)
            assert_eq!(
                header_lines(&tree, "app.R", &["imports-written"]),
                [format!(
                    "imports-written facade.m facade.m.{path}..{module}"
                )],
                "{reader}"
            );
            let (_, modules) = roots_checked(&tree, &["R"], true);
            assert!(modules.iter().all(|(_, kept)| *kept), "{reader}{modules:?}");
        }
    }
}

/// A child whose `mod` line is not `pub` stays shut, and the refusal says so.
#[test]
fn a_private_child_behind_a_row_is_refused_by_every_way() {
    for path in ["PP.Shut", "All.p.Shut"] {
        for reader in ways_to(path) {
            let tree = three_libraries("shut-behind-a-row", &reader);
            let said = said_warm_and_cold(&tree, &reader);
            assert!(
                said.contains("it wants `pub mod Shut` in `deep.p`"),
                "{reader}{said}"
            );
        }
    }
}

/// The module's own path stays refused, in the same words whether or not the file has had the module fetched through the row.
#[test]
fn the_modules_own_path_is_refused_whatever_was_fetched_through_a_row() {
    for (path, own) in [("PP.B", "deep.p.B"), ("K.B", "facade.Hid.K.B")] {
        for (line, name) in [
            (format!("from {own} use x as own\n"), "own".to_string()),
            (format!("from package.{own} use x as own\n"), "own".into()),
            (format!("use {own} as Own\n"), "Own.x".into()),
            (String::new(), format!("{own}.x")),
            (String::new(), format!("package.{own}.x")),
        ] {
            let by_its_own_path = format!("\nabbrev pub u : Type 1\nu = {name}\n");
            let alone = format!("{line}{by_its_own_path}");
            let alone = said_warm_and_cold(&three_libraries("own-path", &alone), &alone);
            assert_ne!(alone, "accepted", "{line}{name}");
            for beside in ways_to(path) {
                let reader = format!("{line}{beside}{by_its_own_path}");
                let tree = three_libraries("own-path", &reader);
                assert_eq!(said_warm_and_cold(&tree, &reader), alone, "{reader}");
            }
        }
    }
}

/// A check over a cache says what a check from nothing says after each edit that moves where the path leads.
#[test]
fn a_path_down_from_a_row_is_read_alike_over_a_cache_and_from_nothing_after_edits() {
    for reader in ways_to("PP.B") {
        let tree = three_libraries("edits-down-from-a-row", &reader);
        let after = |file: &str, text: &str| {
            std::fs::write(tree.path(file), text).unwrap();
            said_warm_and_cold(&tree, &format!("{reader}{file}: {text}"))
        };
        let needs = || header_lines(&tree, "app.R", &["imports-written"]);
        assert_eq!(said_warm_and_cold(&tree, &reader), "accepted");
        // the row denotes another module
        assert_eq!(after("facade/m.antt", "pub use deep.q as PP\n"), "accepted");
        assert_eq!(
            needs(),
            ["imports-written facade.m facade.m.PP.B..deep.q.B"],
            "{reader}"
        );
        assert_eq!(t_means(&tree), "Type 0 → Type 0", "{reader}");
        // the child is private; its line is gone; the row is private; the row is gone; the child is refused
        for (file, broken, mended) in [
            ("deep/q.antt", "mod B\n", "pub mod B\n"),
            ("deep/q.antt", "", "pub mod B\n"),
            (
                "facade/m.antt",
                "use deep.q as PP\n",
                "pub use deep.q as PP\n",
            ),
            ("facade/m.antt", "", "pub use deep.q as PP\n"),
            ("deep/q/B.antt", "pub x : Type 1\nx = x\n", OTHER_X),
            ("deep/q/B.antt", "use deep.Gone\n", OTHER_X),
        ] {
            assert_ne!(after(file, broken), "accepted", "{reader}{file}: {broken}");
            assert_eq!(after(file, mended), "accepted", "{reader}{file}: {mended}");
        }
        // the row comes by another row, and by a glob
        after("facade/Hid/K.antt", "pub mod B\npub use deep.p as PP\n");
        assert_eq!(
            after("facade/m.antt", "pub use facade.Hid.K.PP\n"),
            "accepted"
        );
        assert_eq!(t_means(&tree), "Type 0", "{reader}");
        after("facade/Hid/K.antt", "pub mod B\npub use deep.q as PP\n");
        assert_eq!(t_means(&tree), "Type 0 → Type 0", "{reader}");
        assert_eq!(
            needs(),
            ["imports-written facade.m facade.m.PP.B..deep.q.B"],
            "{reader}"
        );
    }
}

/// A file names the module by its own path too, while its library declares the module's. Once that is no longer declared the file is refused, over a cache as from nothing, though the row still has
/// the module fetched.
#[test]
fn a_dependency_that_goes_is_missed_though_a_row_still_leads_to_the_module() {
    let with_deep = APP.1.replace("}}", r#", "deep": "deep"}}"#);
    for (line, name) in [("from deep.p.B use x as own\n", "own"), ("", "deep.p.B.x")] {
        for beside in ways_to("PP.B") {
            let reader = format!("{line}{beside}\nabbrev pub u : Type 1\nu = {name}\n");
            let tree = three_libraries("a-dependency-goes", &reader);
            std::fs::write(tree.path(APP.0), &with_deep).unwrap();
            assert_eq!(said_warm_and_cold(&tree, &reader), "accepted", "{reader}");
            std::fs::write(tree.path(APP.0), APP.1).unwrap();
            assert_ne!(said_warm_and_cold(&tree, &reader), "accepted", "{reader}");
        }
    }
}

/// What a line takes down from a row it may pass on in turn, and from that row the way leads further down.
#[test]
fn a_child_behind_a_row_is_passed_on() {
    for reader in [
        "from app.S.BB use x\n\nabbrev pub t : Type 1\nt = x\n",
        "from app.S.BB.C use x\n\nabbrev pub t : Type 1\nt = x\n",
        "abbrev pub t : Type 1\nt = app.S.BB.C.x\n",
    ] {
        let tree = three_libraries("passed-on-again", reader);
        std::fs::write(tree.path("app/Lib.antt"), "pub mod R\npub mod S\n").unwrap();
        std::fs::write(tree.path("app/S.antt"), "pub use facade.m.PP.B as BB\n").unwrap();
        assert_eq!(said_warm_and_cold(&tree, reader), "accepted", "{reader}");
    }
}

/// A line that nothing uses is warned of, like any other.
#[test]
fn an_unused_line_down_from_a_row_is_warned_of() {
    for line in ["from facade.m.PP.B use x\n", "use facade.m.PP.B\n"] {
        let file = check_file(&three_libraries("unused-below-a-row", line), "app/R.antt");
        assert!(file.accepted() && file.unused.len() == 1, "{line}");
    }
}

/// The loader reads headers, and a header does not show what a module declares. `lib.S` has a glob over a module that passes `lib.p` on as `PP`, and declares a `PP` of its own, which covers that
/// row. So no way leads to `lib.p.B`, and it is not fetched. Once the declaration is gone the way is open.
#[test]
fn a_globs_row_that_a_declaration_covers_leads_nowhere() {
    for reader in [
        "abbrev pub t : Type 1\nt = lib.S.PP.B.x\n",
        "from lib.S.PP.B use x\n\nabbrev pub t : Type 1\nt = x\n",
    ] {
        let header = "pub mod C\npub from lib.S.C use *\n";
        let tree = Tree::new(
            "a-covered-row",
            &[
                (
                    "antt-project.json",
                    r#"{"name": "app", "src": "app", "mounts": {"lib": "src"}}"#,
                ),
                ("src/antt-project.json", r#"{"name": "lib", "src": "."}"#),
                ("src/p.antt", "pub mod B\n"),
                ("src/p/B.antt", X),
                ("src/S.antt", header),
                ("src/S/C.antt", "pub use lib.p as PP\n"),
                ("app/R.antt", reader),
            ],
        );
        let covered = format!("{header}\nabbrev pub PP : Type 1\nPP = Type 0\n");
        for (text, open) in [(header, true), (&*covered, false), (header, true)] {
            std::fs::write(tree.path("src/S.antt"), text).unwrap();
            let said = said_warm_and_cold(&tree, reader);
            assert_eq!(said == "accepted", open, "{reader}{text}{said}");
            let (_, modules) = roots_checked(&tree, &["R"], false);
            let fetched = modules.iter().any(|(module, _)| module == "lib.p.B");
            assert_eq!(fetched, open, "{reader}{text}");
        }
    }
}

/// A line whose way down ends at a module that needs the reader closes a cycle, and is told so.
#[test]
fn a_line_down_from_a_row_that_closes_a_cycle_is_refused() {
    let reader = "from lib.m.PP.B use x\n\nabbrev pub base : Type 1\nbase = x\n";
    let child = "from lib.R use base\n\nabbrev pub x : Type 1\nx = base\n";
    let tree = passed_on_with_a_child("a-cycle-down-from-a-row", child, reader);
    let stopped = check_file(&tree, "src/R.antt").stopped;
    let said = stopped.map(|e| e.message.finding()).unwrap_or_default();
    assert!(said.contains("cycle"), "{said}");
}

/// A glob's path goes down from a row too, and still has to end below the file's own module.
#[test]
fn a_glob_goes_down_from_a_row() {
    let files = |root: &'static str| {
        [
            LIB,
            ("src/Lib.antt", root),
            ("src/A.antt", "mod Hid\npub use Hid.K\n"),
            ("src/A/Hid.antt", "pub mod K\n"),
            ("src/A/Hid/K.antt", "pub mod B\n"),
            ("src/A/Hid/K/B.antt", X),
            ("src/Z.antt", "from lib.A.K.B use *\n"),
        ]
    };
    let root = "mod A\nmod Z\nfrom A.K.B use *\n\nabbrev pub t : Type 1\nt = x\n";
    let tree = Tree::new("a-glob-down-from-a-row", &files(root));
    let file = check_file(&tree, "src/Lib.antt");
    assert!(file.accepted(), "{:?} {:?}", file.stopped, file.decls);
    let stopped = check_file(&tree, "src/Z.antt").stopped;
    let said = stopped.map(|e| e.message.finding()).unwrap_or_default();
    assert!(said.contains("does not stand below"), "{said}");
}

/// What a goal shows of an item below a module that is passed on is its name, under a `use` line with the path down from the row, and reads back. Below a private child no path leads.
#[test]
fn a_goal_writes_an_item_by_the_way_down_from_a_row() {
    for (module, path) in [
        ("deep.p.B", "facade.m.PP.B"),
        ("deep.p.B.C", "facade.m.PP.B.C"),
        ("facade.Hid.K.B", "facade.m.K.B"),
    ] {
        let tree = three_libraries("printed-down-from-a-row", "");
        let file = format!("{}.antt", module.replace('.', "/"));
        let text = std::fs::read_to_string(tree.path(&file)).unwrap();
        let with_a_type = format!("{text}\npub data T : Type 0 where\n  t : T\n");
        std::fs::write(tree.path(&file), with_a_type).unwrap();
        let goal = |reader: String| {
            std::fs::write(tree.path("app/R.antt"), reader).unwrap();
            let checked = check_file(&tree, "app/R.antt");
            let refused = checked.decls.iter().flat_map(|d| &d.errors);
            refused.map(|e| e.words().into_owned()).collect::<String>()
        };
        let line = format!("from {path} use T");
        const SAID: &str = "expected type `T`, but this has type `Type 1`";
        assert_eq!(
            goal(format!("h : {path}.T\nh = Type 0\n")),
            format!("{SAID}\n(to paste this, add: {line})")
        );
        assert_eq!(goal(format!("{line}\n\nh : T\nh = Type 0\n")), SAID);
    }
}

/// An item and a module that is passed on share the name `Y`; the item has a member `c`, and the module a child `c`. `Y.c` is the member, as it was, in a term and in a list. A longer path goes to
/// the child. So does a line with no list, which names a module.
#[test]
fn a_member_comes_before_a_child_behind_a_row_of_the_items_name() {
    for (header, ty, name, admitted) in [
        ("", "facade.m.Y", "facade.m.Y.c", true),
        ("from facade.m.Y use c\n", "facade.m.Y", "c", true),
        ("use facade.m.Y\nfrom facade.m use Y\n", "Y", "Y.c", true),
        (
            "use facade.m.Y\nfrom facade.m use Y\nfrom Y use c\n",
            "Y",
            "c",
            true,
        ),
        (
            "from facade.m.Y use c\nfrom facade.m.Y.c use x\n",
            "facade.m.Y",
            "c",
            true,
        ),
        ("", "Type 1", "facade.m.Y.c.x", true),
        ("from facade.m.Y.c use x\n", "Type 1", "x", true),
        (
            "use facade.m.Y\nfrom facade.m use Y\n",
            "Type 1",
            "Y.c.x",
            true,
        ),
        ("use facade.m.Y.c\n", "Type 1", "c.x", true),
    ] {
        let reader = format!("{header}\nabbrev pub t : {ty}\nt = {name}\n");
        let tree = Tree::new(
            "a-member-and-a-child",
            &[
                APP,
                FACADE,
                DEEP,
                ("deep/p.antt", "pub mod c\n"),
                ("deep/p/c.antt", X),
                ("deep/T.antt", "pub data Y : Type 0 where\n  c : Y\n"),
                (
                    "facade/m.antt",
                    "pub use deep.p as Y\npub from deep.T use Y, c\n",
                ),
                ("app/R.antt", &reader),
            ],
        );
        let said = said_warm_and_cold(&tree, &reader);
        assert_eq!(said == "accepted", admitted, "{reader}{said}");
    }
}

/// A child's name in a list is told what the direct path is told: that it is a module, or why the file may not name it.
#[test]
fn a_childs_name_in_braces_behind_a_row_is_told_of_the_module() {
    for (line, words) in [
        ("from facade.m.PP use B\n", "Write `use facade.m.PP.B`"),
        ("from facade.m use PP.B as Z\n", "`use facade.m.PP.B as Z`"),
        ("from facade.m.PP.B use C\n", "Write `use facade.m.PP.B.C`"),
        ("from facade.m.PP use Shut\n", "it wants `pub mod Shut`"),
    ] {
        let said = said_of_the_reader(&three_libraries("a-child-in-braces", line), false);
        assert!(said.contains(words), "{line}{said}");
    }
}
