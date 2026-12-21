// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `from a.b use c`, `use a.b t` and `open r use c`: each beside the form with brackets that means the same.

use super::sexp;
use crate::cst::{Cst, Decl, UseLeaf};
use crate::session::{CheckOptions, MemoryModules, check_modules};
use crate::span::Span;
use crate::token::{Rw, TokKind, Tokens};
use antt_terms::StackBudget;

const ANY: StackBudget = StackBudget::UNLIMITED;

/// A text with no brackets, and the text with brackets that it turns from.
const TWINS: [(&str, &str); 27] = [
    (
        "from M use a, b as c, N.d, syntax ⟦◌⟧\nx = ⟦ ( ⟧",
        "use M.{a, b as c, N.d, syntax ⟦◌⟧}\nx = ⟦ ( ⟧",
    ),
    (
        "unfoldable pub from a.b use c as d",
        "unfoldable pub use a.b.{c as d}",
    ),
    ("from M x {ℓ} y use a", "use (M x {ℓ} y).{a}"),
    ("from M {0, 1} use a", "use (M {0, 1}).{a}"),
    ("pub from M .. use f", "pub use (M ..).{f}"),
    ("from Basic use *", "use Basic.*"),
    ("pub from a.«in» use *", "pub use a.«in».*"),
    ("from package.a.b use *", "use package.a.b.*"),
    ("from M use * as x", "use M.* as x"),
    ("from M use N.*, «*», T.«*»", "use M.{N.*, *, T.«*»}"),
    ("from M use\nx = y", "use M.{}\nx = y"),
    ("from M x use\nx = y", "use (M x).{}\nx = y"),
    ("from package.M use a", "use package.M.{a}"),
    ("from package.M x use a", "use (package.M x).{a}"),
    ("use M x y", "use (M x y)"),
    ("pub use package.M x y as N", "pub use (package.M x y) as N"),
    ("use M ..\nuse M .. as N", "use (M ..)\nuse (M ..) as N"),
    ("use M\nuse a.b as N", "use M\nuse a.b as N"),
    (
        "from from from use from, syntax\nfrom : T",
        "use (from from).{from, syntax}\nfrom : T",
    ),
    (
        "from P use syntax quote {◌} as q (◌), a\nx = q ( { )",
        "use P.{syntax quote {◌} as q (◌), a}\nx = q ( { )",
    ),
    (
        "from P use syntax ⟦◌⟧\nfrom M ⟦ (f {x = y}) use a\nuse M ⟧\nx = ⟦ ( ⟧",
        "use P.{syntax ⟦◌⟧}\nuse (M ⟦ (f {x = y})).{a}\nuse (M ⟧)\nx = ⟦ ( ⟧",
    ),
    (
        "x = y\nfrom M x use a\nuse M x as N\nmod _ where\n  from M x use b\n  use M {0}",
        "x = y\nuse (M x).{a}\nuse (M x) as N\nmod _ where\n  use (M x).{b}\n  use (M {0})",
    ),
    ("mod _ where from M x use b", "mod _ where use (M x).{b}"),
    (
        "open r use a, b as c, f.d, f.{g, h.{i}}, 0 as z, «*», f.*\nx = M.y",
        "open r use {a, b as c, f.d, f.{g, h.{i}}, 0 as z, *, f.*}\nx = M.y",
    ),
    (
        "f = a.b where open r.s use a, f.d\ng = a.b",
        "f = a.b where open r.s use {a, f.d}\ng = a.b",
    ),
    (
        "record R : T where\n  f : S\n  pub open f use a, g.b\n  h : M.S\n  open h use *",
        "record R : T where\n  f : S\n  pub open f use {a, g.b}\n  h : M.S\n  open h use *",
    ),
    ("open f\n    from use from", "open f\n    from use {from}"),
];

#[track_caller]
fn parsed(text: &str) -> (Tokens, Cst) {
    crate::parse_file(text, ANY).unwrap_or_else(|e| panic!("{text}: {}", e.render(text)))
}

/// All that the tree says of a text, but for places.
#[track_caller]
fn told(text: &str) -> String {
    let (toks, cst) = parsed(text);
    let word = |t| (toks.text(text, t), toks.kind(t));
    let leaf = |it: &UseLeaf| {
        let groups = Vec::from_iter(it.groups.iter().map(|t| word(*t)));
        let marks = (it.public, it.unfoldable, it.syntax);
        let last = |at: &Span| (at.text(text).rsplit('.').next()).map(crate::token::name_spelled);
        let places = Vec::from_iter(it.places(text, &toks).iter().map(last));
        let asked = (it.rooted(text, &toks), it.glob(text, &toks));
        assert_eq!(it.places(text, &toks).last(), Some(&toks.span(it.path)));
        let places = (places.len(), &places[..places.len() - 1]);
        let names = (word(it.path), it.alias.map(word), it.whole(text, &toks));
        format!("{groups:?} {names:?} {marks:?} {asked:?} {places:?}")
    };
    let applied = cst.decls.iter().filter_map(|d| match d {
        Decl::Use(line) => line.applied.as_ref().map(|it| {
            let (first, last) = cst.expr_toks(it.whole);
            let words = Vec::from_iter((first.0..=last.0).map(|k| word(crate::token::TokIx(k))));
            let levels = it.levels.as_ref().map(Vec::len);
            format!(
                "{words:?} {levels:?} {:?} {}",
                it.rest.map(word),
                line.in_the_body
            )
        }),
        _ => None,
    });
    let syntax = (toks.syntax.iter()).map(|it| format!("{} {} {}", it.module, it.export, it.open));
    let leaves = [cst.uses(), cst.uses_in_the_body()].map(|all| all.iter().map(leaf).collect());
    let all: [Vec<String>; 2] = leaves;
    let rest = Vec::from_iter(applied.chain(syntax));
    format!("{}\n{all:#?}\n{rest:#?}", sexp::file(text, &toks, &cst))
}

#[track_caller]
fn turned(text: &str) -> String {
    let new = crate::fmt::with_the_new_imports((text, None), ANY, &Default::default(), None);
    // (with no plug-in at hand, a use of syntax is read by its pair alone)
    new.unwrap_or_else(|_| {
        let (toks, cst) = parsed(text);
        Some(crate::fmt::uses::with_no_brackets(text, &toks, &cst, None).text)
    })
    .expect(text)
}

fn words(text: &str) -> Vec<&str> {
    text.split_whitespace().collect()
}

#[test]
fn each_form_has_the_tree_of_its_twin() {
    for (new, old) in TWINS {
        assert_eq!(told(new), told(old), "{new}");
        let (scanned, parsed) = crate::session::header_scanned_and_parsed(new, ANY);
        assert_eq!(Some(scanned), parsed, "{new}");
        assert_eq!((turned(old), turned(new)), (new.into(), new.into()));
    }
}

#[test]
fn a_list_goes_on_over_indented_lines_and_may_end_in_a_comma() {
    for (new, old) in [
        (
            "from M\n  x\n  use\n  a\n  , b,\nx = y",
            "use (M x).{a, b}\nx = y",
        ),
        ("pub\n  from M use a,\n b\nx = y", "pub use M.{a, b}\nx = y"),
        ("from M (f\n  x\n) use a", "use (M (f x)).{a}"),
        ("use M\n  x\n  as N\nx = y", "use (M x) as N\nx = y"),
        (
            "from P use syntax ⟦◌⟧,\n⟦ ( ⟧ = y",
            "use P.{syntax ⟦◌⟧}\n⟦ ( ⟧ = y",
        ),
        ("from P use syntax\n◌+◌ = y", "use P.{syntax}\n◌+◌ = y"),
        (
            "open r use a,\n  f.b,\nM.c + x = y",
            "open r use {a, f.b}\nM.c + x = y",
        ),
        (
            "open (f\n  x\n) use a.b\n! x = M.y",
            "open (f x) use {a.b}\n! x = M.y",
        ),
        (
            "open do\n    x\n    use a.b",
            "open do\n    x\n    use {a.b}",
        ),
    ] {
        assert_eq!(told(new), told(old), "{new}");
        let (scanned, parsed) = crate::session::header_scanned_and_parsed(new, ANY);
        assert_eq!(Some(scanned), parsed, "{new}");
    }
}

#[test]
fn which_tokens_stand_for_the_brackets() {
    let text = "from M x y use a, b,\nuse M x as N\nfrom M use *\nfrom M use\nopen r use a, f.b\n";
    let (toks, cst) = parsed(text);
    let word = |t| toks.written(text, t);
    let of = |d: &Decl| match d {
        Decl::Use(line) => {
            let applied = (line.applied.iter()).flat_map(|it| [it.open, it.close]);
            let group = match line.tree {
                crate::cst::UseTree::Group {
                    dot, open, close, ..
                } => vec![dot, open, close],
                _ => Vec::new(),
            };
            let ends = <[_; 2]>::from(line.span_tokens());
            Vec::from_iter(applied.chain(group).chain(ends).map(word)).join(" ")
        }
        Decl::Open(line) => [line.using.open, line.using.close].map(word).join(" "),
        _ => unreachable!("no other line"),
    };
    assert_eq!(
        Vec::from_iter(cst.decls.iter().map(of)),
        [
            "M y use use , from ,",
            "M x use N",
            "from *",
            "use use use from use",
            "use b"
        ]
    );
}

#[test]
fn elsewhere_from_is_a_name() {
    for text in [
        "from : T\nfrom = x",
        "from {ℓ} : T\nfrom x (c y) = x\nfrom package.a.c = y\nuse M x",
        "pub from : T\nuse M x",
        "record R : T where\n  from : S\n  open from use a",
        "data D : T where\n  from to : D",
        "f = λ from. from\ng from = record {\n  from = from }",
        "f = do\n  from x\n  from ← y\n  from",
        "f = g\n  from\nuse M x",
        "x =\n  from zero\n    where open r use {from}",
        "x = do\n  from zero\n  where\n    open r use {from}",
        "use P.{syntax ⟦◌⟧}\nmodule (x :\n  from ⟦ use ⟧)\ny : T",
        "use P.{syntax ⟦◌⟧}\nmod A (x :\n  from ⟦ use ⟧) where\ny =\n  from ⟦ use ⟧",
        "f r =\n  from a where open r use {a}",
        "f r from = k a\n  from\n   where open r use {a}",
        "f r = let y = a in\n  from y\n   where open r use {a}",
        "mod _ (x : T) where\n f =\n  from x\n use (M x).{a}",
        "data D :\n  from T where\nuse (M x).{a}",
        "use M.{\n  from,\n  to\n}\nuse N",
        "use from\nuse from as x\nuse M.{from as x}",
        "open r use {\n  from\n}\nopen s use a",
        "«from» x = y",
    ] {
        let from = TokKind::Rw(Rw::From);
        assert!(parsed(text).0.toks.iter().all(|t| t.kind != from), "{text}");
    }
}

#[test]
fn what_is_refused() {
    for (text, code, at) in [
        ("from M use {a}", "brace-on-a-from-line", "{"),
        ("from M use a, N.{b}", "brace-on-a-from-line", "{"),
        ("from M use *, a", "star-beside-more", "*"),
        ("from M use a, *", "star-beside-more", "*"),
        ("from M x use *", "star-beside-more", "*"),
        ("open r use a, *", "star-beside-more", "*"),
        ("open r use *", "expected-and-found", "*"),
        ("open r use\nx = y", "expected-and-found", ""),
        ("from M, N use a", "expected-and-found", ","),
        ("from (M x) use a", "expected-and-found", "("),
        ("from M use (from N use a)", "expected-and-found", "("),
        ("from M use from N use a", "cannot-continue", "N"),
        ("from M use a b", "cannot-continue", "b"),
        ("from M ? use a", "hole-given-to-a-module", "?"),
        ("use M ?", "hole-given-to-a-module", "?"),
        ("use M x.{a}", "module-applied-in-another-form", "."),
        ("from M x .. use a", "module-applied-in-another-form", ".."),
        (
            "from M use package.a",
            "package-elsewhere-in-a-header",
            "package.a",
        ),
        (
            "x = y\nfrom M use a",
            "header-line-below-a-declaration",
            "from",
        ),
        ("x = y where from M x use a", "not-in-a-where-block", "from"),
        (
            "abbrev from M use a",
            "marks-before-what-takes-none",
            "from",
        ),
        ("from M .. use a\nx = y", "two-dots-beside-more", ".."),
        ("from M t use a\nx = @", "unexpected-character", "@"),
        (
            "from package.package use M",
            "package-after-use-package",
            "p",
        ),
        (
            "from M t use\nuse N t as P\nx = @",
            "unexpected-character",
            "@",
        ),
        // (the parser's refusal goes before the lexer's, which lacks the syntax)
        (
            "use P {syntax ⟦◌⟧}\nx = ⟦ \" ⟧",
            "expected-and-found",
            "⟦◌⟧",
        ),
    ] {
        let e = crate::parse_file(text, ANY).expect_err(text);
        let said = e.message.matter().map_or("", |it| it.code());
        assert_eq!((said, e.span.text(text)), (code, at), "{text}");
    }
}

#[test]
fn a_file_as_read_has_the_word_package() {
    for text in [
        "from package.M use a",
        "use (package.M x)",
        "use package.M x",
    ] {
        let read = crate::plugin::file_as_read(text, crate::token::Guests::NONE).expect(text);
        assert!(read.iter().any(|it| it.text == "package.M"), "{text}");
    }
}

#[test]
fn a_hosts_tree_has_the_forms_with_brackets_alone() {
    for text in ["from M use a", "M x", "M .."] {
        let all = Span::new(0, text.len());
        assert!(crate::plugin::use_tree_at(text, all, ANY).is_err());
        let end = crate::plugin::use_tree_end(text, 0).expect("an end");
        assert_eq!(&text[..end], words(text)[0]);
    }
}

#[test]
fn a_hosts_line_has_either_form() {
    use crate::plugin::{import_line_at, use_tree_at};
    let all = |text: &str| Span::new(0, text.len());
    let said = |leaves: Vec<crate::session::entry::GuestUse>| {
        Vec::from_iter(
            (leaves.into_iter())
                .map(|it| (it.path, it.rooted, it.brings, it.places.len(), it.applied)),
        )
    };
    let line = |text: &str| said(import_line_at(text, all(text), ANY).expect(text));
    let place = crate::fmt::Place {
        column: 8,
        indent: 0,
    };
    for (tree, new) in [
        (
            "a.b.{c, N.{d as e, *}, syntax ⟦◌⟧}",
            "from a.b use c, N.d as e, N.«*», syntax ⟦◌⟧",
        ),
        ("package.a.*", "from package.a use *"),
        ("a.b as N", "use a.b as N"),
        ("from.{from}", "from from use from"),
        ("a.{}", "from a use"),
        ("a.{N.{}}", "use a.{N.{}}"),
        ("a.{b, -- one\nc}", "from a use\n    b,  -- one\n    c"),
    ] {
        let old = said(use_tree_at(tree, all(tree), ANY).expect(tree));
        assert_eq!(
            (line(new), line(&format!("use {tree}"))),
            (old.clone(), old)
        );
        let turned = crate::fmt::import_line_of_a_tree(tree, all(tree), place, 100, ANY);
        assert_eq!(turned.as_deref(), Ok(new));
        let again = crate::fmt::format_import_line(new, all(new), place, 100, ANY);
        assert_eq!(again.as_deref(), Ok(new));
    }
    let read = |text: &str| crate::plugin::import_line_as_read(text, all(text), ANY).expect(text);
    assert_eq!(read("from a use b,"), read("from a\nuse b -- c"));
    assert_ne!(read("from package.a use b"), read("from a use b"));
    let levels = [2, 3].map(|n| Some(antt_terms::level::Level::constant(n)));
    let given = Some((2, crate::ast::Passes::new(levels.into())));
    for text in [
        "from a.b {2, (1 ⊔ 2) + 1}\nuse c",
        "use (a.b {2, 3}).{c}",
        "use a.b {2, 3} as c",
    ] {
        assert_eq!(line(text)[0].4, given, "{text}");
    }
    for (text, at) in [
        ("from a x y use c", "x y"),
        ("use a {ℓ}", "{ℓ}"),
        ("use a ..", ".."),
        ("use a {99999999}", "{99999999}"),
        ("from a {1} use", "a"),
        ("pub use a", "pub"),
        ("a.{b}", "a"),
        ("use a\nuse b", "use"),
        ("from a", ""),
        ("", ""),
    ] {
        let e = import_line_at(text, all(text), ANY).expect_err(text);
        assert_eq!(e.at.text(text), at, "{text}");
    }
}

#[test]
fn cut_and_doubtful_texts_are_read_alike_by_the_scan_and_the_parser() {
    let pieces = [
        "from", "use", "*", ",", "{", "}", "(", ")", "\n", "\n  ", "=", "..", "pub", "{-",
    ];
    let cuts = TWINS.iter().flat_map(|(text, _)| {
        let places = text.char_indices().map(|it| it.0);
        places.flat_map(move |at| {
            let put = pieces.map(|it| format!("{} {it} {}", &text[..at], &text[at..]));
            (put.into_iter()).chain([text[..at].to_string(), text[at..].to_string()])
        })
    });
    let deeper = (1..3_000).map(|k| format!("{}from x\n", " ".repeat(k)));
    let long = ["from x\n", "from (\n", "from (use {\n", "where from "].map(|it| it.repeat(20_000));
    for text in cuts
        .chain(long)
        .chain([format!("f =\n{}", deeper.collect::<String>())])
    {
        let (scanned, parsed) = crate::session::header_scanned_and_parsed(&text, ANY);
        assert!(parsed.is_none_or(|it| it.paths == scanned.paths), "{text}");
        if let (Ok(once), false) = (crate::fmt::format(&text, ANY), text.contains('◌')) {
            assert_eq!(crate::fmt::format(&once, ANY).as_ref(), Ok(&once), "{text}");
        }
    }
}

#[track_caller]
fn laid(text: &str, width: usize) -> String {
    let lay = |text| crate::fmt::format_among(text, ANY, &Default::default(), &[], width);
    let once = lay(text).expect("it parses");
    assert_eq!(lay(&once).expect("it parses"), once, "{text}");
    once
}

#[test]
fn the_formatter_keeps_the_form_that_is_written() {
    for (text, width, is) in [
        (
            "from B use z\nuse A.{y}\nfrom A use N.c, b,\nfrom A use a\npub from A use d\nuse A.*\nfrom C use *\nuse B\n",
            100,
            "use A.{y}\nfrom A use a, b\npub from A use d\nuse A.*\nfrom A.N use c\nuse B\nfrom B use z\nfrom C use *\n",
        ),
        (
            "from A use T.«*», N.*\n",
            100,
            "from A.N use *\nfrom A.T use «*»\n",
        ),
        (
            "from Aaa use bbb, ccc, ddd as eee, fff, ggg\n",
            20,
            "from Aaa use\n    bbb, ccc,\n    ddd as eee, fff,\n    ggg\n",
        ),
        (
            "from  package.M  x use b ,a,\nuse M  x (y) as  N\nfrom M use\n",
            100,
            "from package.M x use b, a\nuse M x (y) as N\nfrom M use\n",
        ),
        (
            "from Mmm aaa bbb ccc ddd eee use f\nuse Mmm aaa bbb ccc ddd eee as N\n",
            20,
            "from Mmm aaa bbb ccc\n    ddd eee use f\nuse Mmm aaa bbb ccc\n    ddd eee as N\n",
        ),
        (
            "from M use a, -- one\n  b, -- two\nx = y\n",
            100,
            "from M use\n    a,  -- one\n    b  -- two\n\nx = y\n",
        ),
        (
            "open r use a ,f . {b,},\n".replace(" . ", ".").as_str(),
            100,
            "open r use a, f.{b}\n",
        ),
        (
            "open r use aaa, f.{bbb, ccc}, g.ddd as e\n",
            20,
            "open r use\n    aaa,\n    f.{bbb, ccc},\n    g.ddd as e\n",
        ),
    ] {
        assert_eq!(laid(text, width), is);
    }
}

#[test]
fn the_turn_flattens_groups_keeps_comments_and_leaves_what_has_no_other_form() {
    for (text, is) in [
        (
            "use (M x).{N.{a, b as c, *, T.{d,},}, e}\n",
            "from M x use N.a, N.b as c, N.«*», N.T.d, e\n",
        ),
        (
            "unfoldable pub use A.{N.{a as b}, c}\n",
            "unfoldable pub from A use c\nunfoldable pub from A.N use a as b\n",
        ),
        (
            "use A.{\n  -- one\n  a, -- two\n  b,\n} -- three\n",
            "from A use\n    -- one\n    a,  -- two\n    b  -- three\n",
        ),
        ("use (M x\n)as N\n", "use M x as N\n"),
        ("open r use{ -x, y }\n", "open r use -x, y\n"),
        ("use A.{N.{}, c}\n", "use A.{N.{}, c}\n"),
        (
            "use (M coe r s (i. A) let x = y in x).{a}\n",
            "use (M coe r s (i. A) let x = y in x).{a}\n",
        ),
    ] {
        assert_eq!(laid(&turned(text), 100), is);
    }
}

#[test]
fn the_turn_keeps_what_is_brought_wherever_a_comment_stands() {
    let nested = [
        "use (M x).{N.{a, T.{d,},}, N.{e}, *}\nx = y",
        "use c.{M.{K.{k}}, b as g}",
        "module (x : T)\nopen r use {*.0 as x, *.{a, b}, *,}",
    ];
    for old in TWINS.iter().map(|it| it.1).chain(nested) {
        let ends = |t: &crate::token::Token| [t.span.start as usize, t.span.end as usize];
        let starts = Vec::from_iter(parsed(old).0.toks.iter().flat_map(ends));
        for (at, put) in starts
            .iter()
            .flat_map(|at| [" -- c\n ", "-- c\n ", "\n", " {- c -} "].map(|it| (*at, it)))
        {
            let text = format!("{}{put}{}", &old[..at], &old[at..]);
            // (the column of a path is counted behind its `package.`, which no `from` line allows for)
            let read = crate::parse_file(&text, ANY).ok();
            let Some((toks, cst)) = read.filter(|_| !text.contains("\npackage.")) else {
                continue;
            };
            let new = crate::fmt::uses::with_no_brackets(&text, &toks, &cst, Some("M")).text;
            let brought = crate::fmt::uses::brought_and_comments;
            let (now, was) = (parsed(&new), brought(&text, &toks, &cst));
            assert_eq!(brought(&new, &now.0, &now.1), was, "{text}\n{new}");
        }
    }
}

#[test]
fn the_turn_writes_mod_and_moves_no_block() {
    let text = "module {a} (x : T) -- one\nuse A\n\nmodule _ where use (M (do x\n                          y)).{a}\n               f = g\n";
    let laid = laid(text, 100);
    let turn = |text, own, laid| {
        crate::fmt::with_the_new_imports((text, own), ANY, &Default::default(), laid).expect(text)
    };
    for moves in [text, "module _ where f = g do a\n                      b\n"] {
        assert_eq!(turn(moves, None, None), None);
    }
    for (text, is) in [
        (
            "use A.{\n  a,  b,\n  N.{\n    c\n  },\n}\n",
            "from A use\n  a,  b,\n    N.c\n",
        ),
        ("use(M x\n).{ -a }  -- one\n", "from M x\n use -a  -- one\n"),
        (
            "use A.{ }\nuse ( M x ) as N\n",
            "from A use\nuse M x as N\n",
        ),
        ("open r use {\n  a, -- one\n}\n", "open r use\n  a -- one\n"),
        (
            "use c.{M.{K.{k -- one\n  }}, M.b as g}\n",
            "from c use M.K.k -- one\n   , M.b as g\n",
        ),
        (
            "mod _ where\n  use (M x\n  ).{f\n  }\n",
            "mod _ where\n  from M x\n   use f\n",
        ),
    ] {
        assert_eq!(turned(text), is);
    }
    let block = "use A\n\nmod _ where\n  from M (do x; y) use a\n\n  f = g\n";
    for (own, line) in [
        (Some("in"), "mod «in» {a} (x : T) where  -- one\n"),
        (None, "module {a} (x : T)  -- one\n"),
    ] {
        let new = turn(&laid, own, Some((&[], 100)));
        assert_eq!(new, Some(format!("{line}{block}")));
    }
}

const MODULES: [(&str, &str); 6] = [
    (
        "L.Base",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nunfoldable pub * : ℕ\n* = zero\n\npub record Two : Type 0 where\n  pub a : ℕ\n  pub * : ℕ\n\npub record Four : Type 0 where\n  pub l : Two\n  pub open l use {a as x}\n  pub r : Two\n",
    ),
    (
        "L.Own",
        "use L.Base.{ℕ}\nmodule {ℓ} (j : ℕ)\n\npub f : ℕ\nf = j\n\npub data D : Type ℓ where\n  d : D\n",
    ),
    (
        "L.Face",
        "mod In\npub use (L.Own ..).{f}\nunfoldable pub use L.Base.{* as star}\npub use In.*\n",
    ),
    ("L.Face.In", "pub data I : Type 0 where\n  i : I\n"),
    ("L.Up", "module {κ}\n\npub data U : Type κ where\n  u : U\n"),
    (
        "L.App",
        "use L.Base.{ℕ, zero, *, Four}\nuse (L.Own {0} zero).{f, D.{d}}\nuse (L.Face {0} zero) as F\nuse (L.Up {1}).{U}\nuse (L.Up {2}) as V\n\npub g : U → V.U → ℕ\ng _ _ = f\n\nmodule _ (n : ℕ) (p : Four) where\n  use (L.Own {1} n).{f as h}\n  open p use {l.{a}, r.{a as b, * as c}}\n\n  pub k : ℕ\n  k = h\n\n  pub m : ℕ\n  m = c\n\npub o : L.Face.I → ℕ\no _ = F.f\n",
    ),
];

fn modules(turn: bool) -> MemoryModules {
    let text = |it| if turn { turned(it) } else { String::from(it) };
    MemoryModules((MODULES.iter().map(|it| (it.0.to_string(), text(it.1)))).collect())
}

#[test]
fn a_turned_library_has_the_same_items() {
    let hashes = |turn: bool| {
        antt_terms::with_large_stack(move |stack| {
            let options = CheckOptions {
                session_wanted: true,
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&["L.App".to_string()], &mut modules(turn), options);
            let c = c.expect("the session opens");
            for m in &c.modules {
                let errors = Vec::from_iter(m.decls.iter().flat_map(|d| &d.errors));
                assert!(
                    m.stopped.is_none() && errors.is_empty(),
                    "{:?} {errors:?}",
                    m.stopped
                );
            }
            let items = crate::items::KernelItems::of(&c.globals);
            ["g", "k", "m", "o"].map(|name| {
                let hash = items.hash_of_all_beneath(&c.table, &format!("L.App.{name}"));
                hash.expect("an item")
            })
        })
    };
    assert_eq!(hashes(true), hashes(false));
}

#[test]
fn an_advised_line_is_read_as_the_line_that_brings_its_names() {
    use crate::message::Import;
    let names = [
        "*",
        "N.*",
        "from",
        "use",
        "as",
        "syntax",
        "mod",
        "-x",
        "x-",
        "!",
        "◌*◌",
        "◌，◌",
        "N.use",
    ];
    let paths = ["M", "from", "use", "a.as", "package.M"].map(|it| (it, Import::module(it)));
    let applied = ["(a.b {0} from)", "( a.b (x) )", "(a.b ..)"];
    let applied = applied.map(|it| ("a.b", Import::module("a.b").by_the_path_as_written(it)));
    for (path, module) in paths.into_iter().chain(applied) {
        for (a, b) in names.iter().flat_map(|a| names.map(|b| (*a, b))) {
            let both = Import {
                names: vec![a.into(), b.into()],
                ..module.clone()
            };
            let renamed = Import {
                names: vec![a.into()],
                ..module
                    .clone()
                    .name_as(b.rsplit('.').next().expect("a name"))
            };
            for (line, brings) in [(both, vec![a, b]), (renamed, vec![a])] {
                let text = crate::names::use_line(&line.marked(true, true)) + "\nuse Z\n";
                let (toks, cst) = parsed(&text);
                let read = |it: &UseLeaf| (it.whole(&text, &toks), it.glob(&text, &toks));
                let meant = brings.iter().map(|it| (format!("{path}.{it}"), false));
                let meant = Vec::from_iter(meant.chain([("Z".into(), false)]));
                assert_eq!(Vec::from_iter(cst.uses().iter().map(read)), meant, "{text}");
                laid(&text, 12);
            }
        }
    }
}
