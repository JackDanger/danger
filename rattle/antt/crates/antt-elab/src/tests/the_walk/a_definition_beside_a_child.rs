// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition that is spelled like a child of its module.

use super::*;

const N: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n";
/// It has helpers of each kind, which the kernel names below `lib.D.f`.
const F: &str = "pub f : N → N\nf z = z\nf (s n) = go n\n  where\n    go : N → N\n    go m = unfold two in two\n\n";
const TWO: &str = "pub two : N\ntwo = s (s z)\n\n";
/// The child: it unfolds the definition, and has a field that is named nearly as the definition's form is.
const CHILD: &str = "from lib.D use N, z, f\n\npub zero : Id N (f z) z\nunfolding f\nzero = refl\n\n\
                     pub record «unfold» : Type 1 where\n  pub 0 : Type 0\n  pub 1 : Type 0\n";

const PRIVATE_TOO: &str = "Write `use lib.D.f` (`lib.D` also has a name `f`, which is private)";

fn d(mods: &str, marks: &str) -> String {
    format!("pub mod K\n{mods}\n{N}{TWO}{}{Y}", F.replace("pub ", marks))
}

fn said(d: &str, from: (&str, &str), text: &str) -> Vec<(String, String)> {
    let files = [
        LIB,
        ("src/D.antt", d),
        ("src/D/K.antt", X),
        ("src/D/f.antt", CHILD),
        ("src/X.antt", "pub use lib.D as DD\n"),
    ];
    said_alone_and_beside_a_mention_of_d("a-definition-beside-a-child", &files, from, text)
}

/// The name alone and in a list is the definition; before a dot, and on a line with no list, it is the child.
#[test]
fn each_form_of_the_name_means_one_of_the_two() {
    let d = d("pub mod f\n", "pub ");
    for from in [BELOW_D, BESIDE_D] {
        for (header, at) in D_AS_WRITTEN {
            let text = format!("{header}t : Id {at}.N ({at}.f {at}.z) {at}.z\nt = {at}.f.zero\n");
            assert_eq!(said(&d, from, &text), [], "{text}");
        }
        for at in ["lib.D", "lib.X.DD"] {
            let (child, items) = (format!("use {at}.f\n"), format!("from {at} use N, z, f\n"));
            for lines in [format!("{child}{items}"), format!("{items}{child}")] {
                let text = format!("{lines}\nt : Id N (f z) z\nt = f.zero\n");
                assert_eq!(said(&d, from, &text), [], "{text}");
            }
        }
    }
    // (a private child bars no way to the definition)
    let text = "from lib.D use N, z, f\n\nt : N\nt = f z\n";
    assert_eq!(said(&self::d("mod f\n", "pub "), BESIDE_D, text), []);
}

#[test]
fn a_function_of_a_mutual_block_or_of_a_module_block_and_an_axiom_share_too() {
    let d = format!(
        "pub mod a\npub mod b\npub mod c\nuse a\n\n{N}mutual\n  pub a : N → N\n  a z = z\n  a (s n) = o n\n\n  o : N → N\n  o z = z\n  o (s n) = a n\n\n\
         mod _ (A : Type 0) where\n  pub b : A → A\n  b x = x\n\naxiom pub c : N\n"
    );
    let reader =
        "use lib.D.b\nfrom lib.D use N, a, b, c\n\nt : N\nt = b N (a c)\n\nu : Type 1\nu = b.x\n";
    let mut files = vec![LIB, ("src/D.antt", &*d), ("src/Z.antt", reader)];
    files.extend(["src/D/a.antt", "src/D/b.antt", "src/D/c.antt"].map(|file| (file, X)));
    let tree = Tree::new("blocks-beside-children", &files);
    for cache in [false, true, true] {
        let refused = refused_in(&tree, &["Z"], cache).into_iter();
        // (the list has all that is not admitted, and so the axiom)
        let names: Vec<String> = refused.map(|(name, _)| name).collect();
        assert_eq!(names, ["lib.D.c"]);
    }
}

/// Before a dot the name is the child's in the module itself too, and inside the definition. A `where` function of that name hides the child.
#[test]
fn the_definition_may_be_built_on_the_child() {
    let child = "abbrev pub T : Type 1\nT = Type 0\n\nabbrev pub t : T\nt = Unit {0}\n";
    for (text, refused) in [
        ("f : f.T\nf = f.t\n\ng : f.T\ng = f\n", &[][..]),
        ("f : f.T\nf = h\n  where\n    h : f.T\n    h = f.t\n", &[]),
        (
            "g : f.T\ng = f\n  where\n    f : Type 0\n    f = f.t\n",
            &["lib.D.g"],
        ),
    ] {
        let d = format!("mod f\n\n{text}");
        let files = [LIB, ("src/D.antt", &*d), ("src/D/f.antt", child)];
        let tree = Tree::new("built-on-the-child", &files);
        let said = refused_in(&tree, &["D"], false);
        let names: Vec<&str> = said.iter().map(|(name, _)| &**name).collect();
        assert_eq!(names, refused, "{text}{said:?}");
    }
}

/// What has members, a constructor, a rule set and an item that a line brings stay refused.
#[test]
fn nothing_else_shares_with_a_child() {
    for text in [
        "data f : Type 0 where\n  c : f\n",
        "record f : Type 1 where\n  x : Type 0\n",
        "data T : Type 0 where\n  f : T\n",
        "ruleset f = (refl)\n",
        "from lib.D.f use f\n",
    ] {
        let d = format!("pub mod f\n{text}");
        let child = "pub f : Type 1\nf = Type 0\n";
        let files = [LIB, ("src/D.antt", &*d), ("src/D/f.antt", child)];
        let c = check_file(&Tree::new("no-sharing", &files), "src/D.antt");
        let refused = c.decls.iter().find_map(|d| d.errors.first());
        let words = c.stopped.as_ref().or(refused).expect(text).words();
        assert!(
            words.starts_with("`f` is already a name of this module"),
            "{text}{words}"
        );
    }
}

#[test]
fn a_name_in_braces_is_told_what_it_met() {
    let stopped = |files: &[(&str, &str)], file: &str| {
        let c = check_file(&Tree::new("in-braces", files), file);
        c.stopped.expect("refused").words().into_owned()
    };
    let private = d("pub mod f\n", "");
    for (line, words) in [
        ("from lib.D use K\n", "Write `use lib.D.K`"),
        ("from lib.D use f\n", PRIVATE_TOO),
        ("use lib.D.f\nfrom lib.D use f\n", PRIVATE_TOO),
    ] {
        let files = [
            LIB,
            ("src/D.antt", &*private),
            ("src/D/K.antt", X),
            ("src/D/f.antt", CHILD),
            ("src/Z.antt", line),
        ];
        let said = stopped(&files, "src/Z.antt");
        assert!(said.contains(words), "{line}{said}");
    }
    // (the module above imports the file, so it cannot be asked)
    let files = [
        LIB,
        ("src/D.antt", "pub mod A\npub mod B\npub from A use x\n"),
        ("src/D/A.antt", &format!("from lib.D use B\n\n{X}")),
        ("src/D/B.antt", Y),
    ];
    let said = stopped(&files, "src/D/A.antt");
    let advice = "If the child module `lib.D.B` is meant, write `use lib.D.B`";
    assert!(said.ends_with(advice), "{said}");
    // (a library that is not mounted bars its children too)
    let files = [
        (
            "antt-project.json",
            r#"{"name": "app", "src": "app", "mounts": {"facade": "facade"}}"#,
        ),
        (
            "facade/antt-project.json",
            r#"{"name": "facade", "src": ".", "mounts": {"deep": "../deep"}}"#,
        ),
        ("deep/antt-project.json", r#"{"name": "deep", "src": "."}"#),
        ("deep/p.antt", X),
        ("facade/m.antt", "pub from deep.p use x\n"),
        ("app/R.antt", "from facade.m use x\npub from deep use p\n"),
    ];
    let said = stopped(&files, "app/R.antt");
    assert!(said.ends_with("not from what those mount)"), "{said}");
    // (so does a private module)
    let files = [
        LIB,
        ("src/A.antt", "mod P\npub from P.Q use x\n"),
        ("src/A/P.antt", "pub mod Q\n"),
        ("src/A/P/Q.antt", X),
        ("src/Z.antt", "from lib.A use x\nfrom lib.A.P use Q\n"),
    ];
    let said = stopped(&files, "src/Z.antt");
    assert!(said.ends_with("it wants `pub mod P` in `lib.A`"), "{said}");
    // (with the definition alone, the name is read as a projection from it)
    let d = d("pub mod f\n", "pub ");
    let text = "from lib.D use N, z, f\n\nt : Id N (f z) z\nt = f.zero\n";
    let files = [
        LIB,
        ("src/D.antt", &*d),
        ("src/D/K.antt", X),
        ("src/D/f.antt", CHILD),
        ("src/Z.antt", text),
    ];
    let c = check_file(&Tree::new("alone", &files), "src/Z.antt");
    let notes = format!("{:?}", c.decls[0].notes);
    assert!(notes.contains("add `use lib.D.f`"), "{notes}");
}

/// The definition turns into a record, which is refused and whose field is spelled like an item of the child: a reader's declaration is not taken from its record.
#[test]
fn a_refused_records_field_is_not_taken_for_the_childs_item() {
    let reader = "from lib.D use f\nuse lib.D.f\n\npub t : Type 1\nt = f.x\n";
    let d = "pub mod f\n\npub f : Type 1\nf = Type 0\n";
    let files = [
        LIB,
        ("src/D.antt", d),
        ("src/D/f.antt", X),
        ("src/Z.antt", reader),
    ];
    let tree = Tree::new("a-refused-record", &files);
    assert_eq!(refused_in(&tree, &["Z"], true), []);
    let record = "pub mod f\n\npub record f : Type 1 where\n  pub x : Type 0\n";
    std::fs::write(tree.path("src/D.antt"), record).unwrap();
    let said = [true, false].map(|cache| refused_in(&tree, &["Z"], cache));
    assert!(said[0] == said[1] && said[0].len() == 2, "{said:?}");
}

/// The child comes and goes under a reader whose refusal is kept, and the table of the module above stays as it is.
#[test]
fn a_child_that_comes_beside_a_definition_is_seen_over_a_cache() {
    for (k, (header, at)) in D_AS_WRITTEN.into_iter().enumerate() {
        let reader = format!("{header}t : Id {at}.N ({at}.f {at}.z) {at}.z\nt = {at}.f.zero\n");
        let tree = Tree::new(
            &format!("a-child-comes-beside-a-definition-{k}"),
            &[
                LIB,
                ("src/D.antt", &d("", "pub ")),
                ("src/D/K.antt", X),
                ("src/X.antt", "pub use lib.D as DD\n"),
                ("src/Z.antt", &reader),
            ],
        );
        let all = |what: &str, refused: usize| {
            let said = [true, false, true].map(|cache| refused_in(&tree, &["Z"], cache));
            assert!(
                said[0] == said[1] && said[0] == said[2] && said[0].len() == refused,
                "{reader}{what}: {said:?}"
            );
        };
        all("as laid", 1);
        std::fs::write(tree.path("src/D/f.antt"), CHILD).unwrap();
        std::fs::write(tree.path("src/D.antt"), d("pub mod f\n", "pub ")).unwrap();
        all("the child has come", 0);
        std::fs::write(tree.path("src/D.antt"), d("", "pub ")).unwrap();
        std::fs::remove_file(tree.path("src/D/f.antt")).unwrap();
        all("the child has gone", 1);
    }
}

/// `D.p.x` is a field of `D.p` only while that is a definition with no members and no module of its name beside it. A reader that was admitted is read again when
/// this moves: `t` writes the name tight, `u` in brackets.
#[test]
fn what_a_path_to_a_value_means_is_seen_to_move_over_a_cache() {
    let p = |ty: &str, value: &str| {
        format!(
            "from lib.N use N, z\n\npub record P : Type 1 where\n  pub x : {ty}\n\npub p : P\np = record {{ x = {value} }}\n"
        )
    };
    let (fits, other) = (p("N", "z"), p("Type 0", "N"));
    let own = format!("pub mod C\n{fits}");
    let (t, both): (&[&str], &[&str]) = (&["lib.Z.t"], &["lib.Z.t", "lib.Z.u"]);
    // (the text of `lib.D`, that of its child `C`, and what is then refused)
    let states: [(&str, &str, &[&str]); 18] = [
        (&own, "", &[]),
        (&format!("pub mod p\n{own}"), "", t),
        (&own, "", &[]),
        // (a child that the reader cannot have: it is private, or it needs the reader)
        (&format!("mod p\n{own}"), "", t),
        (&own, "", &[]),
        (&format!("pub mod p -- needs Z\n{own}"), "", t),
        (&own, "", &[]),
        (
            "pub mod C\n\npub record p : Type 1 where\n  pub x : Type 0\n",
            "",
            both,
        ),
        (&own, "", &[]),
        (
            "pub mod C\n\npub data p : Type 0 where\n  x : p\n",
            "",
            both,
        ),
        ("pub mod C\npub from lib.V use p\n", "", &[]),
        (
            "pub mod C\npub from lib.V use p\npub use lib.E as p\n",
            "",
            t,
        ),
        ("pub mod C\npub from lib.V use p\n", "", &[]),
        ("pub mod C\npub from lib.W use p\n", "", both),
        ("pub mod C\npub from lib.D.C use *\n", &fits, &[]),
        (
            "pub mod C\npub from lib.D.C use *\n",
            "pub use lib.E as p\npub from lib.V use p\n",
            t,
        ),
        ("pub mod C\npub from lib.D.C use *\n", &other, both),
        ("pub mod C\npub from lib.D.C use *\n", &fits, &[]),
    ];
    for (k, (header, at)) in D_AS_WRITTEN.into_iter().enumerate() {
        let reader = format!("{header}t : lib.N.N\nt = {at}.p.x\n\nu : lib.N.N\nu = ({at}.p).x\n");
        let tree = Tree::new(
            &format!("a-path-to-a-value-{k}"),
            &[
                LIB,
                ("src/N.antt", N),
                ("src/E.antt", X),
                ("src/V.antt", &fits),
                ("src/W.antt", &other),
                ("src/D.antt", ""),
                ("src/D/C.antt", ""),
                ("src/X.antt", "pub use lib.D as DD\n"),
                ("src/Z.antt", &reader),
            ],
        );
        for (d, c, refused) in states {
            let child = tree.path("src/D/p.antt");
            match (d.contains("mod p"), d.contains("needs Z")) {
                (true, false) => std::fs::write(child, X).unwrap(),
                (true, true) => std::fs::write(child, format!("use lib.Z\n\n{X}")).unwrap(),
                (false, _) => drop(std::fs::remove_file(child)),
            }
            std::fs::write(tree.path("src/D.antt"), d).unwrap();
            std::fs::write(tree.path("src/D/C.antt"), c).unwrap();
            let said = [true, false].map(|cache| refused_in(&tree, &["Z"], cache));
            assert!(
                said[0] == said[1] && said[0].iter().map(|it| &it.0).eq(refused),
                "{reader}{d}{c}: {said:?}"
            );
        }
    }
}
