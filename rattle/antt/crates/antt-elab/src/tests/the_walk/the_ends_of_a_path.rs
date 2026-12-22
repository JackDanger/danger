// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a path ends: the file's own module, the last name, a name that is all a module's path, a private `mod` line; and which leaf a walk uses.

use super::*;

/// A path that comes to the file's own module is read among what the module has declared so far, by whatever road it comes there: by the whole path, through a row, and behind a qualifier for
/// the module above. (Behind a qualifier it was told that the upper module has no such name.) So alone and beside a declaration that names the upper module.
#[test]
fn a_path_comes_to_the_files_own_module_by_whatever_road() {
    let files = [
        LIB,
        ("src/D.antt", &*format!("pub mod K\n\n{Y}")),
        ("src/X.antt", "pub use lib.D as DD\n"),
    ];
    for (header, d_written) in D_AS_WRITTEN {
        let text = format!(
            "{header}pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev pub base : Type 1\nbase = Type 0\n\n\
             abbrev pub t : Type 1\nt = {d_written}.K.base\n\npub u : {d_written}.K.Two\nu = {d_written}.K.Two.ff\n"
        );
        let said = said_alone_and_beside_a_mention_of_d("the-own-module", &files, BELOW_D, &text);
        assert_eq!(said, [], "{text}");
    }
}

/// A name that is all the path of the file's own module is told that it is a module, by whatever road it comes there, alone and beside a declaration that names the upper module. (The loader
/// fetches nothing for such a name, so the upper module's table is at hand only beside that declaration.)
#[test]
fn a_name_that_is_all_the_path_of_the_files_own_module_is_told_so() {
    let files = [
        LIB,
        ("src/D.antt", &*format!("pub mod K\n\n{Y}")),
        ("src/X.antt", "pub use lib.D as DD\n"),
    ];
    for (header, d_written) in D_AS_WRITTEN {
        for text in [
            format!("{header}abbrev pub t : Type 1\nt = {d_written}.K\n"),
            format!("{header}pub t : Type 1\nunfolding {d_written}.K\nt = Type 0\n"),
        ] {
            let said =
                said_alone_and_beside_a_mention_of_d("all-the-own-path", &files, BELOW_D, &text);
            let [(_, why)] = &said[..] else {
                panic!("{text}{said:?}")
            };
            assert_eq!(
                *why,
                format!(
                    "`{d_written}.K` is a module, which cannot stand here: name something in it, `{d_written}.K.…`"
                ),
                "{text}"
            );
        }
    }
}

/// The last name of a dotted name is no step: it is read in the table of the module that the names before it lead to, whatever the tree has so spelled, since a module cannot stand where an item is
/// wanted. So that module is what the loader fetches for the name, and not a child of the last name's spelling. `lib.D` has a child, and declares a definition of that spelling.
/// By every spelling of `lib.D`, alone and beside a declaration that names `lib.D`, the name means that definition, and is not told that
/// it is a module: a `pub` one from everywhere, a private one from below.
#[test]
fn the_last_name_is_read_in_the_table_of_the_module_before_it() {
    for (mark, public) in [("abbrev pub ", true), ("", false)] {
        let d = format!("pub mod K\npub mod a_b\n\n{Y}\n{mark}a_b : Type 1\na_b = Type 0\n");
        let files = [
            LIB,
            ("src/D.antt", &*d),
            ("src/D/a_b.antt", ""),
            ("src/X.antt", "pub use lib.D as DD\n"),
        ];
        for from in [BELOW_D, BESIDE_D] {
            for (header, d_written) in D_AS_WRITTEN {
                let text = format!("{header}pub t : Type 1\nt = {d_written}.a_b\n");
                let said =
                    said_alone_and_beside_a_mention_of_d("the-last-name", &files, from, &text);
                match &said[..] {
                    [] => assert!(public || from == BELOW_D, "{d}{text}"),
                    [(_, why)] => assert!(
                        !public && from != BELOW_D && why.contains("it is private to `lib.D`"),
                        "{d}{text}{why}"
                    ),
                    _ => panic!("{d}{text}{said:?}"),
                }
            }
        }
    }
}

/// A name whose first name is a declaration of the file's own is no module's path, though a library has the characters of that name: the declaration is looked up by its spelling, marks and all.
/// So it is not told that it is a module: in a term, on an `unfolding` line and after `unfold`. Escaped as plain.
#[test]
fn a_name_behind_a_declaration_of_the_files_own_is_not_told_that_it_is_a_module() {
    for (declared, library) in [("a_b", "a_b"), ("K2", "K2")] {
        let module = format!("{library}.M");
        for t in [
            format!("t = {declared}.M\n"),
            format!("unfolding {declared}.M\nt = Type 0\n"),
            format!("t = unfold {declared}.M in Type 0\n"),
        ] {
            // (the other declaration has the library's `mod` lines read)
            let text = format!(
                "{declared} : Type 1\n{declared} = Type 0\n\nother : Type 1\nother = package.{library}.M.x\n\nt : Type 1\n{t}"
            );
            let c = run_as(&[(&module, X)], "l.T", &text);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let said = told_of(&c, "t").1.map(|e| e.1).unwrap_or_default();
            assert!(
                !said.is_empty() && !said.contains("is a module"),
                "{text}{said}"
            );
        }
    }
}

/// A walk that begins at a name which a leaf of the header brought uses that leaf, whether or not a table of the leaf's module is at hand. `lib.D.K` takes `lib.D` through a row as `Q`, and names
/// a module below it: its own view of `lib.D` is never fetched. The leaf is not called unused, alone or beside a declaration that names `lib.D`.
#[test]
fn a_walk_that_begins_at_a_qualifier_uses_the_leaf_that_brought_it() {
    for more in ["", "\nabbrev pub other : Type 1\nother = lib.D.y\n"] {
        let reader = format!("use lib.X.DD as Q\n\nabbrev pub t : Type 1\nt = Q.Sub.y\n{more}");
        let tree = Tree::new(
            "a-qualifier-is-used",
            &[
                LIB,
                ("src/D.antt", &format!("pub mod K\npub mod Sub\n\n{Y}")),
                ("src/D/Sub.antt", Y),
                ("src/X.antt", "pub use lib.D as DD\n"),
                ("src/D/K.antt", &reader),
            ],
        );
        assert_eq!(refused_in(&tree, &["D.K"], true), [], "{reader}");
        let unused = header_lines(&tree, "lib.D.K", &["unused"]);
        assert_eq!(unused.len(), 1, "{unused:?}");
        assert_eq!(unused[0].trim_end(), "unused", "{reader}");
    }
}

/// A name whose LAST name is a module below, and nothing of the table before it, is told that it is a module, or why the file may not name that module: by the tree, whichever tables are at hand.
/// Nothing is fetched for the last name, so it is all one whether that module can be had: `lib.D` has a private child, one that needs the reader, one whose header is refused and one that does
/// not parse. (With the table of `lib.D` at hand such a name was told that `lib.D` has no such name.)
#[test]
fn a_name_that_ends_at_a_child_is_told_of_the_child_whatever_else_the_file_names() {
    let d = format!("pub mod K\nmod Hid\npub mod Cyc\npub mod Torn\npub mod Par\n\n{Y}");
    for (reader, root) in [BELOW_D, BESIDE_D] {
        let needs_the_reader =
            format!("from lib.{root} use base\n\nabbrev pub x : Type 1\nx = base\n");
        for (header, d_written) in D_AS_WRITTEN {
            for (tail, told) in [
                (
                    "Hid",
                    match root == BELOW_D.1 {
                        true => "is a module, which cannot stand here",
                        false => "is private to `lib.D`",
                    },
                ),
                ("Cyc", "is a module, which cannot stand here"),
                ("Torn", "is a module, which cannot stand here"),
                ("Par", "is a module, which cannot stand here"),
            ] {
                let alone = format!(
                    "{header}abbrev pub base : Type 1\nbase = Type 0\n\nabbrev pub t : Type 1\nt = {d_written}.{tail}\n"
                );
                let beside = format!("{alone}\nabbrev pub other : Type 1\nother = lib.D.y\n");
                let said = [&alone, &beside].map(|text| {
                    let tree = Tree::new(
                        "a-name-ends-at-a-child",
                        &[
                            LIB,
                            ("src/D.antt", &d),
                            ("src/D/Hid.antt", X),
                            ("src/D/Cyc.antt", &needs_the_reader),
                            ("src/D/Torn.antt", "from lib.nope use x\n"),
                            ("src/D/Par.antt", "((((\n"),
                            ("src/X.antt", "pub use lib.D as DD\n"),
                            (reader, text),
                        ],
                    );
                    let said =
                        [false, true, true].map(|cache| why_t_is_refused(&tree, root, cache));
                    assert!(said[0] == said[1] && said[0] == said[2], "{text}{said:?}");
                    said[0].clone()
                });
                assert_eq!(said[0], said[1], "{alone}");
                assert!(said[0].contains(told), "{alone}{}", said[0]);
            }
        }
    }
}

/// A path that the tree refuses at a private `mod` line is refused for that, whatever other road has the lower module at hand. `lib.A.Hid` is private to `lib.A`, and `lib.A.In` passes its child
/// `Deep` on: by a line, and through a glob. From outside, the child's own path is refused alone and beside each name that comes to the child through those rows.
#[test]
fn a_path_through_a_private_mod_line_is_refused_whatever_else_has_the_lower_module_at_hand() {
    let said = [
        "",
        "use lib.A.In.HD as Q\n\nabbrev pub q : Type 1\nq = Q.x\n\n",
        "abbrev pub q : Type 1\nq = lib.A.In.HD.x\n\n",
        "use lib.A.Gl.HD as Q\n\nabbrev pub q : Type 1\nq = Q.x\n\n",
        "abbrev pub q : Type 1\nq = lib.A.Gl.HD.x\n\n",
        "use lib.A.In.HD\n\nabbrev pub q : Type 1\nq = HD.x\n\n",
    ]
    .map(|other_road| {
        let text = format!("{other_road}abbrev pub t : Type 1\nt = lib.A.Hid.Deep.x\n");
        let tree = Tree::new(
            "past-a-private-line",
            &[
                LIB,
                ("src/A.antt", "mod Hid\npub mod In\npub mod Gl\n"),
                ("src/A/Hid.antt", "pub mod Deep\n"),
                ("src/A/Hid/Deep.antt", X),
                ("src/A/In.antt", "pub use lib.A.Hid.Deep as HD\n"),
                ("src/A/Gl.antt", "pub mod C\npub from lib.A.Gl.C use *\n"),
                ("src/A/Gl/C.antt", "pub use lib.A.Hid.Deep as HD\n"),
                ("src/Z.antt", &text),
            ],
        );
        let said = [false, true, true].map(|cache| refused_in(&tree, &["Z"], cache));
        assert!(said[0] == said[1] && said[0] == said[2], "{text}{said:?}");
        said[0].clone()
    });
    let [(name, why)] = &said[0][..] else {
        panic!("{:?}", said[0])
    };
    assert_eq!(name, "lib.Z.t");
    assert!(
        why.contains("the module `lib.A.Hid` cannot be had: is private to `lib.A`"),
        "{why}"
    );
    for beside in &said[1..] {
        assert_eq!(*beside, said[0]);
    }
}

/// So too behind a line that brings the path's first name under its own spelling: `use C`, then `C.D`. No longer name of the file need have had the module fetched: the words do not hang
/// on what else the file names.
#[test]
fn a_name_that_is_all_a_modules_path_is_told_so_behind_a_line_for_its_first_name() {
    let below_the_file = [
        ("l.T.C", "pub mod D\n"),
        ("l.T.C.D", "pub x : Type 1\nx = Type 0\n"),
    ];
    // (the library's root has a text here, since a line brings it)
    let below_the_root = [
        ("l", "pub mod B\n"),
        ("l.B", "pub y : Type 1\ny = Type 0\n"),
    ];
    for (files, header, path, longer) in [
        (below_the_file, "pub mod C\nuse C\n", "C.D", "C.D.x"),
        (below_the_file, "pub mod C\nuse l.T.C\n", "C.D", "C.D.x"),
        (
            below_the_file,
            "pub mod C\nuse package.l.T.C\n",
            "C.D",
            "C.D.x",
        ),
        (below_the_file, "pub mod C\nuse C as C\n", "C.D", "C.D.x"),
        (below_the_root, "use l\n", "l.B", "l.B.y"),
    ] {
        for more in [String::new(), format!("\nu : Type 1\nu = {longer}\n")] {
            for text in [
                format!("{header}\nt : Type 1\nt = {path}\n{more}"),
                format!("{header}\nt : Type 1\nunfolding {path}\nt = Type 0\n{more}"),
                format!("{header}\nt : Type 1\nt = unfold {path} in Type 0\n{more}"),
            ] {
                let c = run_as(&files, "l.T", &text);
                assert!(c.stopped.is_none(), "{text}: {:?}", c.stopped);
                let said = told_of(&c, "t").1.map(|e| e.1).unwrap_or_default();
                let whole = format!(
                    "`{path}` is a module, which cannot stand here: name something in it, `{path}.…`"
                );
                assert_eq!(said, whole, "{text}");
            }
        }
    }
}

/// So too one step and two steps below a qualifier, and below a module that is passed on.
#[test]
fn a_name_that_is_all_a_modules_path_is_told_so_behind_a_qualifier_and_behind_a_row() {
    let files = [
        ("lib.m", "pub use lib.p as PP\n"),
        ("lib.p", "pub mod B\n"),
        ("lib.p.B", "pub mod C\n\npub x : Type 1\nx = Type 0\n"),
        ("lib.p.B.C", "pub x : Type 1\nx = Type 0\n"),
    ];
    for (header, pp) in [
        ("use lib.p as Z\n\n", "Z"),
        ("use lib.m.PP as Q2\n\n", "Q2"),
        ("use lib.m as M\n\n", "M.PP"),
        ("", "lib.m.PP"),
        ("", "package.lib.m.PP"),
    ] {
        for path in [format!("{pp}.B"), format!("{pp}.B.C")] {
            for more in [
                "",
                "\nu : Type 1\nu = lib.p.B.x\n",
                "\nu : Type 1\nu = lib.p.B.C.x\n",
            ] {
                let text = format!("{header}t : Type 1\nt = {path}\n{more}");
                let c = run_as(&files, "lib.T", &text);
                assert!(c.stopped.is_none(), "{text}: {:?}", c.stopped);
                let said = told_of(&c, "t").1.map(|e| e.1).unwrap_or_default();
                let whole = format!(
                    "`{path}` is a module, which cannot stand here: name something in it, `{path}.…`"
                );
                assert_eq!(said, whole, "{text}");
            }
        }
    }
}
