// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The formatter's two guarantees (spec §7.5, docs/elaborator/s7-report-and-formatter.md), as property tests over
//! generated programs, the corpus in `tests/fmt/` and the surface fixtures (`fixtures/surface`, kept
//! as written and not in canonical form): (1) parse-stability — the output parses to the same CST
//! modulo trivia, spans, needless tokens and the form of `use` lines; (2) idempotence. The `tests/fmt/` files also pin the canonical form
//! itself: `X.antt` must format to `X.expected.antt`, which must be a fixed point.

mod common;
#[path = "common/sexp.rs"]
mod sexp;

#[path = "../src/tests/cells.rs"]
#[expect(dead_code, reason = "this program uses some of it")]
mod cells;

use antt_elab::error::SyntaxErrorKind;
use antt_elab::session::operators::Operator;
use antt_elab::span::Span;
use antt_elab::{fmt, parse_file, plugin};
use antt_text::show::{Assoc, Fixity};
use std::path::{Path, PathBuf};

fn sx(label: &str, src: &str) -> String {
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED)
        .unwrap_or_else(|e| panic!("{label}: {}\n--- in:\n{src}", e.render(src)));
    sexp::file_so(src, &toks, &cst, true)
}

/// On a failure, leave the texts behind for inspection.
fn dump(label: &str, texts: &[(&str, &str)]) -> String {
    let dir = std::env::temp_dir();
    for (name, text) in texts {
        let _ = std::fs::write(
            dir.join(format!(
                "antt-fmt-{}-{name}.antt",
                label.replace([' ', '/'], "-")
            )),
            text,
        );
    }
    format!(
        "(texts written under {} as antt-fmt-{}-*.antt)",
        dir.display(),
        label.replace([' ', '/'], "-")
    )
}

fn check_properties(label: &str, src: &str) {
    check_properties_among(label, src, &[]);
}

/// The properties of a text whose header brings these operators. It gives the layout.
fn check_properties_among(label: &str, src: &str, brought: &[Operator]) -> String {
    let within = |src: &str, width: usize| {
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        fmt::format_among(src, unlimited, &Default::default(), brought, width)
    };
    let before = sx(label, src);
    let out =
        within(src, fmt::WIDTH).unwrap_or_else(|e| panic!("{label}: {}\n{src}", e.render(src)));
    let after = match parse_file(&out, antt_terms::StackBudget::UNLIMITED) {
        Ok((t, c)) => sexp::file_so(&out, &t, &c, true),
        Err(e) => panic!(
            "{label}: the formatted output does not parse: {} {}\n--- input:\n{src}\n--- output:\n{out}",
            e.render(&out),
            dump(label, &[("in", src), ("out", &out)])
        ),
    };
    assert!(
        before == after,
        "{label}: formatting changed the parse\n--- input:\n{src}\n--- output:\n{out}\n--- before: {before}\n--- after:  {after}"
    );
    let plugins = Default::default();
    let guests = antt_elab::token::Guests::new(&plugins, antt_terms::StackBudget::UNLIMITED);
    let read = |text: &str| plugin::file_as_read(text, guests).ok();
    assert!(
        read(src).is_some() && read(src) == read(&out),
        "{label}: the layout is read otherwise\n--- input:\n{src}\n--- output:\n{out}"
    );
    let declared = |it: &&plugin::TokenRead| {
        it.kind == antt_elab::token::TokKind::Rw(antt_elab::token::Rw::Eq)
    };
    let misplaced = (read(src).iter().flatten().filter(declared)).any(|it| it.at.text(src) != "=");
    assert!(!misplaced, "{label}: a place moved\n{src}");
    // (nothing in the text keeps the formatter from its work elsewhere)
    let canary = within(
        &format!("{out}\ncanary : (zx : Zt) → ((zy : Zt) → B)\n"),
        fmt::WIDTH,
    );
    let idle = canary.is_ok_and(|it| !it.contains("canary : (zx zy : Zt) → B"));
    assert!(!idle, "{label}: nothing was removed\n{out}");
    let again = within(&out, fmt::WIDTH).unwrap();
    if out != again {
        panic!(
            "{label}: not idempotent {}\n--- input:\n{src}\n--- first:\n{out}\n--- second:\n{again}",
            dump(label, &[("in", src), ("first", &out), ("second", &again)])
        );
    }
    // one layout, however the lines were broken
    for width in [30, 1_000_000] {
        let Ok(other) = within(src, width) else {
            continue;
        };
        let back = within(&other, fmt::WIDTH).unwrap();
        assert!(
            sx(label, &other) == before && back == out,
            "{label}: another layout by way of {width} columns {}",
            dump(
                label,
                &[
                    ("in", src),
                    ("first", &out),
                    ("other", &other),
                    ("second", &back)
                ]
            )
        );
    }
    // comments survive verbatim, and none is duplicated or merged
    let comments = |s: &str| -> Vec<String> {
        let toks = antt_elab::token::lex(s).unwrap();
        toks.trivia
            .iter()
            .filter_map(|tr| match tr {
                antt_elab::token::Trivium::Comment(sp) => Some(
                    sp.text(s)
                        .lines()
                        .map(str::trim_end)
                        .collect::<Vec<_>>()
                        .join("\n"),
                ),
                _ => None,
            })
            .collect()
    };
    assert_eq!(
        comments(src),
        comments(&out),
        "{label}: comments changed\n--- input:\n{src}\n--- output:\n{out}"
    );
    assert!(!out.contains(" \n") && !out.contains('\t') && (out.is_empty() || out.ends_with('\n')));
    assert!(!out.contains("\n\n\n"), "{label}: two blank lines\n{out}");
    out
}

/// An escape is kept as it is written, needed or not: whether `«then»` may be written bare depends on
/// the operators in scope, which the formatter does not know.
#[test]
fn an_escape_is_kept_as_written() {
    let src = "f   : «in» →   «x»\nf «λ»   = M.«in».g   «λ».«let»   {«=» =   «y»}\n";
    check_properties("escapes", src);
    let out = fmt::format(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    assert_eq!(
        out,
        "f : «in» → «x»\nf «λ» = M.«in».g «λ».«let» {«=» = «y»}\n"
    );
}

/// With one space between them the names `b'` and `'` would be the byte 32.
#[test]
fn the_name_that_is_one_quote_is_written_in_marks() {
    let src = "f = g (b'  ') (b'\n  '.x) 'a ◌'\n";
    check_properties("a quote", src);
    let out = fmt::format(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    assert_eq!(out, "f = g (b' «'») (b' «'».x) 'a ◌'\n");
}

#[test]
fn a_projection_behind_a_bracket_stays_tight() {
    let src = "f   : (g   x).A\nf = h (g x).a.0   (a ,\n  b\n    ).1   (y).k\n";
    check_properties("tight projections", src);
    let out = fmt::format(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    for kept in ["(g x).A", "(g x).a.0 (", ").1 (y).k"] {
        assert!(out.contains(kept), "{kept} in {out}");
    }
}

#[test]
fn instance_brackets_are_tight_inside() {
    let src = "f : ⦃ o   p : A ⦄   → B\nf ⦃ o ⦄⦃ p = -q ⦄ = λ ⦃ x ⦄ ⦃ y = z! ⦄. g⦃ -o = e ⦄\n";
    check_properties("instance brackets", src);
    let out = fmt::format(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    assert_eq!(
        out,
        "f : ⦃o p : A⦄ → B\nf ⦃o⦄ ⦃p = -q⦄ = λ ⦃x⦄ ⦃y = z!⦄. g ⦃-o = e⦄\n"
    );
}

#[test]
fn a_numeral_is_kept_as_it_is_written() {
    let src = "f   : Id ℕ 0x9E37_79B1   0b1_0000\nf = g p.0xA   1_000 0o17   007 0x10ffFF  b' '\n";
    check_properties("numerals", src);
    let out = fmt::format(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    assert_eq!(
        out,
        "f : Id ℕ 0x9E37_79B1 0b1_0000\nf = g p.0xA 1_000 0o17 007 0x10ffFF b' '\n"
    );
}

/// `depth` blocks on one line, each inside the one before, and `innermost` in the last.
fn nest(depth: usize, innermost: &str) -> String {
    "mod _ where ".repeat(depth) + innermost
}

/// That `src` is refused at the token or comment `at`, whose line would be indented by `indent` columns.
fn refused_at(src: &str, at: &str, indent: usize, stack: antt_terms::StackBudget) {
    let e = fmt::format(src, stack).expect_err("indented too far");
    assert_eq!(e.kind, SyntaxErrorKind::ResourceLimit);
    assert_eq!(e.span.text(src), at);
    assert_eq!(
        e.message.to_string(),
        format!(
            "deep nesting: formatting would indent the line that holds this by {indent} columns, past the formatter's limit of {} (which says nothing about whether the text type-checks); nest what stands around it less deeply",
            fmt::MAX_INDENT
        )
    );
    // (and as data)
    use antt_elab::matter::{Matter, resource_limit::Finding};
    let Some(Matter::ResourceLimit(found)) = e.message.matter() else {
        panic!("no matter: {}", e.message)
    };
    let Finding::FormattingWouldIndentTooFar { columns, most } = **found else {
        panic!("another finding: {}", e.message)
    };
    assert_eq!((columns, most), (indent, fmt::MAX_INDENT));
}

/// A block's members stand 2 columns past its own line, so `MAX_INDENT / 2` blocks are laid out and
/// one more is refused, at the first token of the line that would stand too far in.
#[test]
fn a_line_is_indented_by_max_indent_columns_and_no_more() {
    let deepest = fmt::MAX_INDENT / 2;
    antt_terms::with_large_stack(move |stack| {
        let src = nest(deepest, "x = y\n");
        check_properties("the deepest nest", &src);
        let out = fmt::format(&src, stack).unwrap();
        let last = " ".repeat(fmt::MAX_INDENT) + "x = y";
        assert_eq!(out.lines().last(), Some(&*last));

        refused_at(
            &nest(deepest + 1, "x = y\n"),
            "x",
            fmt::MAX_INDENT + 2,
            stack,
        );
        // a line that a comment forces stands further in than its declaration (in the text, right of `x`)
        let src = nest(deepest, "x = -- c\n");
        let src = format!("{src}{}y\n", " ".repeat(src.len()));
        refused_at(&src, "y", fmt::MAX_INDENT + 2, stack);
        // a comment that would begin such a line is itself the place
        let head = nest(deepest + 1, "\n");
        let pad = " ".repeat(head.len());
        let src = format!("{head}{pad}{{- c -}}\n{pad}x = y\n");
        refused_at(&src, "{- c -}", fmt::MAX_INDENT + 2, stack);
        // (one that hangs under `x`, 4 past it, before a `z` that would stand where `x` does)
        let src = nest(deepest, "x = y\n");
        let x = " ".repeat(src.len() - "x = y\n".len());
        let src = format!("{src}{x}  -- c\n{x}z = w\n");
        refused_at(&src, "-- c", fmt::MAX_INDENT + 4, stack);
    });
}

/// A term that is formatted by itself goes on with a line of its host's, which counts like another.
#[test]
fn a_term_on_a_line_indented_too_far_is_refused() {
    let term = |indent| {
        fmt::format_term(
            "f x",
            antt_elab::span::Span::new(0, 3),
            &[],
            &antt_elab::plugin::Plugins::default(),
            fmt::Place {
                column: indent,
                indent,
            },
            antt_terms::StackBudget::UNLIMITED,
        )
        .map_err(|e| e.message.to_string())
    };
    assert_eq!(term(fmt::MAX_INDENT).as_deref(), Ok("f x"));
    let said = term(fmt::MAX_INDENT + 1).expect_err("indented too far");
    let says = format!("by {} columns", fmt::MAX_INDENT + 1);
    assert!(said.contains(&says), "{said}");
}

/// One of the formatter's calls that lay out a piece of text by itself: what it makes of the stretch of `src` from `from` on, which is to
/// stand at `place`.
type Road<'r> = &'r dyn Fn(&str, usize, fmt::Place) -> Result<String, String>;

/// [`fmt::format_term`] of the stretch of `src` from `from` on, as a term that stands at `place`.
fn term_from(src: &str, from: usize, place: fmt::Place) -> Result<String, String> {
    fmt::format_term_among(
        src,
        antt_elab::span::Span::new(from, src.len()),
        &[],
        &antt_elab::plugin::Plugins::default(),
        &[("◌⊞◌".into(), None)],
        place,
        fmt::WIDTH,
        antt_terms::StackBudget::UNLIMITED,
    )
    .map_err(|e| e.message.to_string())
}

/// The words of a host's line before a term that stands at `place`: where there is room, those of a declaration.
fn host_before(place: fmt::Place) -> String {
    let words = match place.column - place.indent {
        0 => String::new(),
        n @ 1..4 => format!("{} ", "=".repeat(n - 1)),
        n => format!("{} = ", "x".repeat(n - 3)),
    };
    format!("{}{words}", " ".repeat(place.indent))
}

/// The signs of [`terms`] that lead the line of their second operand.
const SIGNS: [char; 3] = ['→', '×', '⊞'];

/// The comments of `text`, in order, and all else of it with a mark where each comment stood, the white space taken out,
/// and the separators, which the formatter writes anew (a group over several lines ends in one).
/// The marks behind a sign of [`SIGNS`] are put before it if one of their comments ends its line or begins it, as the formatter may put them.
fn comments_and_the_rest(text: &str) -> (Vec<String>, String) {
    let whole = antt_elab::span::Span::new(0, text.len());
    let (mut comments, mut rest, mut at) = (Vec::new(), String::new(), 0);
    for c in antt_elab::plugin::comments(text, whole) {
        rest.push_str(&text[at..c.start as usize]);
        // (a comment over several lines is kept but for the white space at its lines' ends)
        let lines: Vec<&str> = (text[c.start as usize..c.end as usize].lines())
            .map(str::trim_end)
            .collect();
        let ends_a_line = lines.len() > 1 || lines[0].starts_with("--");
        rest.push_str(if ends_a_line { "\n\u{1}" } else { "\u{1}" });
        comments.push(lines.join("\n"));
        at = c.end as usize;
    }
    rest.push_str(&text[at..]);
    let (mut pieces, mut moved) = (rest.split_inclusive(SIGNS), String::new());
    moved.push_str(pieces.next().unwrap_or_default());
    for piece in pieces {
        let marks = |c: char| c.is_whitespace() || c == '\u{1}';
        let (gap, after) = piece.split_at(piece.len() - piece.trim_start_matches(marks).len());
        let sign = gap.trim_end().contains('\n').then(|| moved.pop()).flatten();
        moved.extend(gap.chars().chain(sign).chain(after.chars()));
    }
    moved.retain(|c| !c.is_whitespace() && !",;|".contains(c));
    (comments, moved)
}

/// What is wrong with the layout `out` that `road` made of the term `src` at `place`, if anything.
fn wrong_with(road: Road<'_>, src: &str, out: &str, place: fmt::Place) -> Option<String> {
    if comments_and_the_rest(src) != comments_and_the_rest(out) {
        return Some("a token or a comment is lost, added, or moved past another".into());
    }
    // (a first `--` comment is kept off what the host wrote before the term)
    let begins = match place.column > place.indent && out.starts_with(" --") {
        true => &out[1..],
        false => out,
    };
    if begins.starts_with(char::is_whitespace) || out.ends_with(char::is_whitespace) {
        return Some("the term begins or ends with white space".into());
    }
    if place.column > place.indent && out.starts_with("--") {
        return Some("a first `--` comment has no space before it".into());
    }
    let whole = antt_elab::span::Span::new(0, out.len());
    let comments = antt_elab::plugin::comments(out, whole);
    for c in &comments {
        let (before, after) = (&out[..c.start as usize], &out[c.end as usize..]);
        let may_touch = |set: &'static str| move |x: char| x.is_whitespace() || set.contains(x);
        if !(before.chars().next_back()).is_none_or(may_touch("({⦃"))
            || !(after.chars().next()).is_none_or(may_touch(")}⦄,;."))
        {
            return Some("a comment touches a token".into());
        }
    }
    // (a line inside a comment is the writer's; a blank line that they left after a comment on a line of its own stays)
    let (mut at, mut after_a_comment) = (0, false);
    for (n, line) in out.split('\n').enumerate() {
        let inside = (comments.iter()).any(|c| (c.start as usize) < at && at < c.end as usize);
        let indented = line.len() - line.trim_start().len();
        if n > 0 && !inside {
            if line.is_empty() && !after_a_comment {
                return Some(
                    "a blank line stands in the term, not after a comment on a line of its own"
                        .into(),
                );
            }
            // (the closer of a group over several lines stands under the line that holds its opener)
            // (and so may any line of a term that begins its line)
            let alone = place.column == place.indent;
            let least = match alone || line.trim_start().starts_with([')', '}', '⦄', ']']) {
                true => place.indent,
                false => place.indent + 1,
            };
            if !line.is_empty() && indented < least {
                return Some(
                    "a line after the first is not indented past the line that the term stands in"
                        .into(),
                );
            }
        }
        after_a_comment = (comments.iter())
            .any(|c| c.end as usize == at + line.len() && (c.start as usize) <= at + indented);
        at += line.len() + 1;
    }
    match road(out, 0, place) {
        Ok(again) if again == out => {}
        Ok(again) => {
            return Some(format!(
                "not idempotent by itself; the second time:\n{again}"
            ));
        }
        Err(e) => return Some(format!("its own layout is refused: {e}")),
    }
    let host = host_before(place);
    match road(&format!("{host}{out}"), place.column, place) {
        Ok(again) if again == out => {}
        Ok(again) => {
            return Some(format!(
                "not idempotent in its host's line; the second time:\n{again}"
            ));
        }
        Err(e) => {
            return Some(format!("its own layout is refused in its host's line: {e}"));
        }
    }
    // where the host's line is a declaration of a file: the file reads as it did
    let read = |term: &str| {
        let file = format!("{host}{term}\n");
        let (toks, cst) = parse_file(&file, antt_terms::StackBudget::UNLIMITED).ok()?;
        Some(sexp::file(&file, &toks, &cst))
    };
    match (host.ends_with(" = ") && place.indent == 0).then(|| (read(src), read(out))) {
        Some((Some(before), after)) if after.as_ref() != Some(&before) => {
            Some("the declaration that holds the term parses differently".into())
        }
        _ => None,
    }
}

/// `road` gives the layouts that `docs/elaborator/s7-report-and-formatter.md` (5) writes down for the comments at a term's two ends.
fn the_ends_are_as_written_down(road: Road<'_>) {
    let at = |column, indent, term: &str| {
        let place = fmt::Place { column, indent };
        road(&format!("{}{term}", host_before(place)), column, place)
    };
    let ok = |text: &str| Ok(text.to_string());
    assert_eq!(at(11, 0, "f x\n-- c"), ok("f x\n    -- c"));
    assert_eq!(
        at(11, 0, "f x\n                    -- c"),
        ok("f x\n    -- c")
    );
    assert_eq!(at(11, 2, "f x\n\n{- c -}"), ok("f x\n      {- c -}"));
    assert_eq!(at(11, 0, "f\n-- c\n\n-- d"), ok("f\n    -- c\n\n    -- d"));
    assert_eq!(at(11, 0, "{- c -}f x"), ok("{- c -} f x"));
    assert_eq!(at(11, 0, "{- c -}\n    f x"), ok("{- c -} f x"));
    assert_eq!(at(11, 0, "-- c\n    f x"), ok(" -- c\n    f x"));
    assert_eq!(at(2, 2, "-- c\n      f x"), ok("-- c\n    f x"));
}

#[test]
fn the_comments_at_a_terms_ends_are_laid_out_as_written_down() {
    the_ends_are_as_written_down(&term_from);
}

/// Terms of each form, token by token.
fn terms() -> &'static [&'static [&'static str]] {
    &[
        &["x"],
        &["f", "x", "y"],
        &["f", "(", "g", "x", ")", "y"],
        &["f", "{", "A", "}", "x"],
        &["f", "⦃", "o", "=", "e", "⦄", "x"],
        &["λ", "r", ".", "f", "r"],
        &["(", "x", ":", "A", ")", "→", "B", "x"],
        &["A", "→", "B", "→", "C"],
        &["(", "x", ":", "A", ")", "×", "B", "×", "C"],
        &["f", "a", "⊞", "b", "⊞", "λ", "x", ".", "x"],
        &["(", "a", ",", "b", ",", "c", ")"],
        &["let", "x", "=", "a", "in", "f", "x"],
        &[
            "elim", "n", "[", "zero", "↦", "a", "|", "suc", "m", "h", "↦", "b", "]",
        ],
        &["(", "p", "q", ").1.2"],
        &["record", "{", "x", "=", "a", ";", "y", "=", "b", "}"],
        &[
            "[", "i", "=", "0", "↦", "a", "|", "i", "=", "1", "↦", "b", "]",
        ],
        &["do", "v", "←", "f", "x", ";", "g", "v"],
        &["λ", "_", ".", "do", "g", "v"],
        &["do", "\n      v", "←", "f", "x", "\n      g", "v"],
        &["f", "{!", "x", "!}", "?", "?h"],
        &[
            "let", "x", ":", "A", "=", "a", "in", "let", "y", "=", "b", "in", "f", "x", "y",
        ],
        &["f", "\"a -- b\"", "x"],
    ]
}

/// Each of `terms`, laid out by `road` at each of seven places: as it is, with each of the gaps below before, behind and between its tokens, and
/// with a gap at both ends at once. It panics if a layout is wrong ([`wrong_with`]), and answers how many were made.
fn with_a_comment_in_each_gap(road: Road<'_>, terms: &[&[&str]]) -> usize {
    // what stands in a gap; a token that follows a line's end goes on at column 4
    let mut gaps: Vec<String> = vec![
        " {- c -} ".into(),
        "{- c -}".into(),
        " {- c -}".into(),
        "{- c -} ".into(),
        " {- c -} {- d -} ".into(),
        " -- c\n    ".into(),
        " -- c\n    -- d\n    ".into(),
        " {- c -} -- d\n    ".into(),
        " {- c\n d -} ".into(),
        " {- c\n d -}\n    ".into(),
        " {- {- c -} -} ".into(),
    ];
    let written_out = gaps.len();
    for column in [0, 1, 2, 4, 5, 9, 40] {
        let pad = " ".repeat(column);
        for comment in ["-- c", "{- c -}", "{- c\n d -}"] {
            gaps.push(format!("\n{pad}{comment}\n    "));
            gaps.push(format!("\n\n{pad}{comment}\n    "));
            gaps.push(format!("\n{pad}{comment}\n\n    "));
            gaps.push(format!("\n{pad}{comment}\n{pad}-- d\n    "));
            gaps.push(format!("\n{pad}{comment}\n\n{pad}-- d\n    "));
            gaps.push(format!(" -- b\n{pad}{comment}\n    "));
        }
    }
    let places = [(0, 0), (2, 0), (4, 0), (11, 0), (4, 4), (11, 4), (30, 2)];
    let (mut tried, mut passed_over, mut wrong) = (0, 0, Vec::new());
    // `against_a_dot`: the one place where the lexer lets no comment stand, since a dot wants a space there
    let mut case = |src: String, place: fmt::Place, against_a_dot: bool| {
        let host = host_before(place);
        match road(&format!("{host}{src}"), place.column, place) {
            Ok(out) => {
                tried += 1;
                if let Some(why) = wrong_with(road, &src, &out, place) {
                    wrong.push(format!(
                        "{why}\n--- at column {}, in a line indented by {}, the term:\n{src}\n--- laid out:\n{out}",
                        place.column, place.indent
                    ));
                }
            }
            Err(_) if against_a_dot => passed_over += 1,
            Err(e) => {
                // the same lines with spaces for the comments: if antt refuses those too, the line breaks have made
                // another text of the term (a `do` block ends at a line that begins left of its statements)
                let mut bare = src.clone().into_bytes();
                let whole = antt_elab::span::Span::new(0, src.len());
                for c in antt_elab::plugin::comments(&src, whole) {
                    for b in &mut bare[c.start as usize..c.end as usize] {
                        *b = if *b == b'\n' { b'\n' } else { b' ' };
                    }
                }
                let bare = String::from_utf8(bare).expect("only whole comments were blanked");
                match road(&format!("{host}{bare}"), place.column, place) {
                    Err(_) => passed_over += 1,
                    Ok(_) => wrong.push(format!(
                        "refused: {e}\n--- at column {}, in a line indented by {}, the term:\n{src}",
                        place.column, place.indent
                    )),
                }
            }
        }
    };
    for term in terms {
        let plain = term.join(" ");
        for (column, indent) in places {
            let place = fmt::Place { column, indent };
            case(plain.clone(), place, false);
            // one gap
            for at in 0..=term.len() {
                for gap in &gaps {
                    let (before, after) = (term[..at].join(" "), term[at..].join(" "));
                    // (nothing of the term follows the last gap, and nothing goes before the first)
                    let gap = match at {
                        0 => gap.trim_start_matches(' '),
                        _ if at == term.len() => gap.trim_end(),
                        _ => gap,
                    };
                    let against_a_dot =
                        (at > 0 && term[at - 1] == "." && !gap.starts_with(char::is_whitespace))
                            || (at < term.len()
                                && term[at].starts_with('.')
                                && !gap.ends_with(char::is_whitespace));
                    case(format!("{before}{gap}{after}"), place, against_a_dot);
                }
            }
            // both ends at once
            for first in gaps.iter().step_by(3) {
                for last in gaps.iter().skip(written_out / 2).step_by(5) {
                    let (first, last) = (first.trim_start_matches(' '), last.trim_end());
                    case(format!("{first}{plain}{last}"), place, false);
                }
            }
        }
    }
    assert!(
        passed_over < tried / 20,
        "{passed_over} of {tried} cases were skipped because antt refused them even without comments: has a term stopped parsing?"
    );
    // (by kind, with the first case of each)
    let mut kinds: Vec<(&str, usize, &str)> = Vec::new();
    for w in &wrong {
        let kind = w.lines().next().unwrap_or_default();
        match kinds.iter_mut().find(|(k, ..)| *k == kind) {
            Some((_, n, _)) => *n += 1,
            None => kinds.push((kind, 1, w)),
        }
    }
    let told: Vec<String> = (kinds.iter())
        .map(|(_, n, first)| format!("{n} x {first}"))
        .collect();
    assert!(
        wrong.is_empty(),
        "{} of {tried} cases are wrong ({passed_over} passed over):\n\n{}",
        wrong.len(),
        told.join("\n\n")
    );
    tried
}

/// A term that is formatted by itself keeps its comments, wherever the lexer lets one stand, and its layout is a fixed point.
#[test]
fn a_term_with_a_comment_anywhere_is_laid_out_to_a_fixed_point() {
    let tried = with_a_comment_in_each_gap(&term_from, terms());
    assert!(
        tried > 100_000,
        "only {tried} cases ran: expected over 100,000"
    );
}

/// A term and its layouts at three widths are read alike ([`plugin::term_as_read`]). With one line moved they are read alike exactly if they still parse to one tree.
#[test]
fn terms_are_read_alike_exactly_if_they_have_one_tree() {
    let (stack, plugins) = (antt_terms::StackBudget::UNLIMITED, Default::default());
    let guests = antt_elab::token::Guests::new(&plugins, stack);
    let (head, at) = (
        "t = ",
        fmt::Place {
            column: 4,
            indent: 0,
        },
    );
    let both = |term: &str| {
        let src = format!("{head}{term}");
        let (toks, cst) = parse_file(&src, stack)
            .ok()
            .filter(|it| it.1.file.len() == 1)?;
        let read = plugin::term_as_read(&src, Span::new(head.len(), src.len()), &[], guests);
        Some((
            sexp::file(&src, &toks, &cst),
            read.expect("it parses in a file"),
        ))
    };
    let blocks = [
        "do a ← f x; b ← (do c ← g a; h c); k a b",
        "do a ← (do p; q); do r a; s",
        "do first_one x; do second_one y; do third_one z; last_one",
        "record { x = do a; y = (b, do c; d,); }",
        "elim n [ | zero ↦ do a; b | suc m ↦ f «m» λ k. do g k; h k ]",
        "f {- c -} (do u ← v; let w = u; k w) -- d",
    ];
    let written = (terms().iter().map(|term| term.join(" "))).chain(blocks.map(String::from));
    let (mut alike, mut apart) = (0, 0);
    for term in written {
        let term = term.replace(" ).", ").");
        let first = both(&term).unwrap_or_else(|| panic!("{term}"));
        for width in [12, 24, fmt::WIDTH] {
            let whole = Span::new(head.len(), head.len() + term.len());
            let src = format!("{head}{term}");
            let out = fmt::format_term_among(&src, whole, &[], &plugins, &[], at, width, stack);
            let out = out.expect("it is laid out");
            assert_eq!(both(&out).as_ref(), Some(&first), "{out}");
            let lines: Vec<&str> = out.lines().collect();
            for (k, by) in (1..lines.len()).flat_map(|k| [-4, -2, 2, 4].map(|by| (k, by))) {
                let bare = lines[k].trim_start();
                let column = (lines[k].len() - bare.len()).saturating_add_signed(by);
                let moved = format!("{}{bare}", " ".repeat(column));
                let moved = [&lines[..k], &[&*moved], &lines[k + 1..]]
                    .concat()
                    .join("\n");
                if let Some((tree, read)) = both(&moved) {
                    assert_eq!(tree == first.0, read == first.1, "{term}\n{moved}");
                    *if tree == first.0 {
                        &mut alike
                    } else {
                        &mut apart
                    } += 1;
                }
            }
        }
    }
    assert!(alike > 100 && apart >= 10, "{alike} alike, {apart} apart");
}

/// A plug-in for the two tests below, which owns the root `Sample`. It lays out a body by trimming it. Or, told of a stretch of the text and of a
/// place (`ask`), it has antt lay out the term that stands there ([`fmt::FmtScope::term`]), keeps what comes of that (`got`), and leaves the body
/// as it is.
#[derive(Default)]
struct Guest {
    ask: cells::Cell<Option<(Span, fmt::Place)>>,
    got: cells::RefCell<Option<Result<String, String>>>,
    /// how many bodies it was handed
    bodies: cells::Cell<usize>,
}

impl plugin::Plugin for Guest {
    fn root(&self) -> &str {
        "Sample"
    }

    fn describe(&self) -> String {
        "the plug-in of the formatter's tests".into()
    }

    fn module(&self, name: &str) -> Result<plugin::PluginModule, String> {
        Err(format!(
            "the formatter asks for no module, and so not for `{name}`"
        ))
    }

    fn build<'t>(
        &self,
        at: &plugin::Bracket<'_>,
        _: &mut plugin::Scope<'_, '_, 't>,
    ) -> Result<antt_elab::build::Node, plugin::Refusal> {
        Err(plugin::Refusal::new(
            at.whole,
            "the formatter builds no use",
        ))
    }

    fn format(
        &self,
        at: &plugin::Bracket<'_>,
        cx: &mut fmt::FmtScope<'_>,
    ) -> Result<String, plugin::Refusal> {
        self.bodies.set(self.bodies.get() + 1);
        let Some((term, place)) = self.ask.take() else {
            return Ok(at.text().trim().to_string());
        };
        let laid_out = cx.term(term, place).map_err(|e| e.message.to_string());
        *self.got.borrow_mut() = Some(laid_out);
        Ok(at.text().to_string())
    }
}

/// The plug-in, what a header that imports its `⟦◌⟧` brings into force, and the plug-in as a host registers it.
fn guest() -> (
    std::sync::Arc<Guest>,
    Vec<antt_elab::token::SyntaxImport>,
    plugin::Plugins,
) {
    let guest = std::sync::Arc::new(Guest::default());
    let syntax =
        plugin::syntax_of_the_header("from Sample.Arith use syntax ⟦◌⟧\n").expect("a header");
    let plugins = plugin::Plugins::new(vec![std::sync::Arc::clone(&guest) as _]).expect("one root");
    (guest, syntax, plugins)
}

/// The blanks at the end of a line go, in a comment too, but not in a body of imported syntax: they may be part of a quoted text of the plug-in's language.
#[test]
fn a_body_keeps_the_blanks_at_the_end_of_its_lines() {
    let (_, _, plugins) = guest();
    let file = |blanks: &str| {
        format!(
            "from Sample.Arith use syntax ⟦◌⟧\n\n{{- a{blanks}\nb -}}\nx =\n    f\n      ⟦\"c  \n  \nd\"⟧\n      ⟦e \nf⟧ {{- g{blanks}\nh -}}\n"
        )
    };
    let laid_out = fmt::format_with(&file("  "), antt_terms::StackBudget::UNLIMITED, &plugins);
    assert_eq!(laid_out.expect("it parses"), file(""));
}

/// A term keeps its comments, and its layout is a fixed point, also where a host calls [`fmt::format_term`] with imported syntax in force and its
/// plug-in at hand: over [`terms`], and over terms that begin or end with a use of that syntax.
#[test]
fn a_term_under_imported_syntax_with_a_comment_anywhere_is_laid_out_to_a_fixed_point() {
    let (guest, syntax, plugins) = guest();
    let road = |src: &str, from: usize, place: fmt::Place| {
        let (at, stack) = (
            Span::new(from, src.len()),
            antt_terms::StackBudget::UNLIMITED,
        );
        fmt::format_term(src, at, &syntax, &plugins, place, stack)
            .map_err(|e| e.message.to_string())
    };
    // (each body is as the plug-in lays it out: [`wrong_with`] parses the declaration with no syntax in force, where `⟦a⟧` is one name)
    let with_uses: &[&[&str]] = &[
        &["⟦a⟧"],
        &["f", "⟦a⟧"],
        &["⟦a⟧", "x"],
        &["⟦a⟧", "(", "g", "⟦b⟧", ")", "⟦c⟧"],
    ];
    the_ends_are_as_written_down(&road);
    let tried = with_a_comment_in_each_gap(&road, terms());
    assert!(
        tried > 100_000,
        "only {tried} cases ran: expected over 100,000"
    );
    assert_eq!(guest.bodies.get(), 0);
    let tried = with_a_comment_in_each_gap(&road, with_uses);
    assert!(
        tried > 10_000,
        "only {tried} cases ran: expected over 10,000"
    );
    assert!(
        guest.bodies.get() > tried,
        "the plug-in was handed {} bodies in {tried} layouts of terms that each hold a use of its syntax: is the syntax in force?",
        guest.bodies.get()
    );
}

/// A term keeps its comments, and its layout is a fixed point, also where a plug-in has antt lay out a term of a body ([`fmt::FmtScope::term`]):
/// over [`terms`].
#[test]
fn a_term_of_a_plugins_body_with_a_comment_anywhere_is_laid_out_to_a_fixed_point() {
    let (guest, syntax, plugins) = guest();
    let road = |src: &str, from: usize, place: fmt::Place| {
        // (the text stands in a body on lines of its own, so that each character of it keeps its column)
        let (text, before) = (format!("⟦\n{src}\n⟧"), "⟦\n".len());
        let term = Span::new(before + from, before + src.len());
        guest.ask.set(Some((term, place)));
        let (whole, stack) = (Span::new(0, text.len()), antt_terms::StackBudget::UNLIMITED);
        let at = fmt::Place {
            column: 0,
            indent: 0,
        };
        fmt::format_term(&text, whole, &syntax, &plugins, at, stack)
            .map_err(|e| e.message.to_string())?;
        guest.got.take().expect("the plug-in was handed the body")
    };
    the_ends_are_as_written_down(&road);
    let tried = with_a_comment_in_each_gap(&road, terms());
    assert!(
        tried > 100_000,
        "only {tried} cases ran: expected over 100,000"
    );
}

/// How [`Breaks`] decides whether a body takes several lines.
#[derive(Clone, Copy)]
enum By {
    /// by the body's text alone: if it is empty, holds `let`, is on several lines, or is long
    Text,
    /// perversely, by where the body stands: if it begins left of column 20
    Column,
}

/// A plug-in for the tests of the shapes around a body that takes several lines. A body's words are split at white space. It lays them out one space apart, or each
/// on a line of its own, one column past `place.indent`; at one place, its own layout comes back as it is. A body beginning with `↑` holds antt, which antt lays out.
/// `shy` is refused where `place.indent` is not 0, `bold` where it is. An empty body is filled with two words. For the body `@` it first has antt lay out
/// [`PEEKED`], if present. `under` puts further lines under the body's first character, `flush` at column 0; `alone` adds a newline, so the closer stands at column 0.
struct Breaks {
    by: By,
    /// how many bodies it was handed
    calls: cells::Cell<usize>,
}

impl plugin::Plugin for Breaks {
    fn root(&self) -> &str {
        "Sample"
    }

    fn describe(&self) -> String {
        "a plug-in that breaks lines".into()
    }

    fn module(&self, name: &str) -> Result<plugin::PluginModule, String> {
        Err(format!(
            "the formatter asks for no module, and so not for `{name}`"
        ))
    }

    fn build<'t>(
        &self,
        at: &plugin::Bracket<'_>,
        _: &mut plugin::Scope<'_, '_, 't>,
    ) -> Result<antt_elab::build::Node, plugin::Refusal> {
        Err(plugin::Refusal::new(
            at.whole,
            "the formatter builds no use",
        ))
    }

    fn format(
        &self,
        at: &plugin::Bracket<'_>,
        cx: &mut fmt::FmtScope<'_>,
    ) -> Result<String, plugin::Refusal> {
        self.calls.set(self.calls.get() + 1);
        let (text, place) = (at.text(), cx.place());
        if let Some(antt) = text.trim_start().strip_prefix('↑') {
            let end = at.body.end as usize;
            let column = place.column + 1;
            let laid_out = cx.term(
                Span::new(end - antt.len(), end),
                fmt::Place { column, ..place },
            )?;
            return Ok(format!("↑{laid_out}"));
        }
        let words: Vec<&str> = text.split_whitespace().collect();
        if let (["@"], Some(from)) = (&*words, at.src.find(PEEKED)) {
            cx.term(Span::new(from, from + PEEKED.len()), place)?;
        }
        let words = if words.is_empty() {
            vec!["e", "f"]
        } else {
            words
        };
        if words.contains(&if place.indent == 0 { "bold" } else { "shy" }) {
            return Err(plugin::Refusal::new(at.body, "not on this line"));
        }
        let flat = words.join(" ");
        let several = match self.by {
            By::Text => {
                words.contains(&"let")
                    || text.trim().is_empty()
                    || text.trim().contains('\n')
                    || flat.chars().count() > 60
            }
            By::Column => place.column < 20,
        };
        let margin = match () {
            _ if words.contains(&"under") => place.column,
            _ if words.contains(&"flush") => 0,
            _ => place.indent + 1,
        };
        let end = if words.contains(&"alone") { "\n" } else { "" };
        Ok(match several {
            true => words.join(&format!("\n{}", " ".repeat(margin))) + end,
            false => flat,
        })
    }
}

/// The term that [`Breaks`] has antt lay out for the body `@`.
const PEEKED: &str = "(⟦let q⟧, y)";

/// The header of the files that [`Breaks`] lays out.
const BREAKS_HEADER: &str = "from Sample.M use syntax ⟦◌⟧\n\n";

/// [`Breaks`], what [`BREAKS_HEADER`] brings into force, and the plug-in as a host registers it.
fn breaks(
    by: By,
) -> (
    std::sync::Arc<Breaks>,
    Vec<antt_elab::token::SyntaxImport>,
    plugin::Plugins,
) {
    let calls = cells::Cell::default();
    let breaks = std::sync::Arc::new(Breaks { by, calls });
    let syntax = plugin::syntax_of_the_header(BREAKS_HEADER).expect("a header");
    let plugins =
        plugin::Plugins::new(vec![std::sync::Arc::clone(&breaks) as _]).expect("one root");
    (breaks, syntax, plugins)
}

/// Lays out twice the file that holds `decls` under [`BREAKS_HEADER`]. The first layout keeps the parse. The second changes nothing.
/// Gives the first layout, less the header, and how many bodies the plug-in was handed for it.
fn settles(label: &str, decls: &str, by: By, stack: antt_terms::StackBudget) -> (String, usize) {
    let (breaks, _, plugins) = breaks(by);
    let lay_out = |text: &str| {
        let before = breaks.calls.get();
        let out = fmt::format_with(text, stack, &plugins)
            .unwrap_or_else(|e| panic!("{label}: {}\n--- in:\n{text}", e.render(text)));
        (out, breaks.calls.get() - before)
    };
    // (of a body the words are kept, and not the white space between them, nor the separators of the antt in it, which are written anew)
    let tree = |text: &str| {
        let (toks, cst) = antt_elab::parse_file_with(text, stack, &plugins)
            .unwrap_or_else(|e| panic!("{label}: {}\n--- in:\n{text}", e.render(text)));
        let mut tree = sexp::file_so(text, &toks, &cst, true);
        let uses = plugin::uses_in_file(text).expect("it was parsed");
        let mut bodies = Vec::from_iter(uses.iter().map(|it| it.body.text(text)));
        // (one body may hold the text of another)
        bodies.sort_by_key(|it| std::cmp::Reverse(it.len()));
        for body in bodies {
            let kept = |c: &char| !c.is_whitespace() && !",;|".contains(*c);
            let words: String = body.chars().filter(kept).collect();
            tree = tree.replace(&format!("⟦{body}⟧"), &format!("⟦{words}⟧"));
        }
        tree
    };
    let src = format!("{BREAKS_HEADER}{decls}");
    let (out, calls) = lay_out(&src);
    assert!(
        tree(&src) == tree(&out),
        "{label}: formatting changed the parse\n--- input:\n{src}\n--- output:\n{out}\n--- before: {}\n--- after:  {}",
        tree(&src),
        tree(&out)
    );
    let (again, _) = lay_out(&out);
    assert!(
        out == again,
        "{label}: not settled in one pass\n--- input:\n{src}\n--- first:\n{out}\n--- second:\n{again}"
    );
    let decls = out.strip_prefix(BREAKS_HEADER).expect("the header stays");
    (decls.to_string(), calls)
}

/// That each text [`settles`] in the layout that is wanted, with so many bodies handed to the plug-in.
fn laid_out_as_wanted(cases: &[(&str, &str, &str, usize)]) {
    let otherwise = cases.iter().filter_map(|&(label, src, wanted, calls)| {
        let (out, took) = settles(label, src, By::Text, antt_terms::StackBudget::UNLIMITED);
        ((&*out, took) != (wanted, calls)).then(|| format!("{label}: {out:?}, {took}"))
    });
    let otherwise: Vec<String> = otherwise.collect();
    assert!(otherwise.is_empty(), "{}", otherwise.join("\n"));
}

/// A separated group or a `do` around a body that its plug-in lays out over several lines gets its multi-line shape
/// (spec §7.5). What holds no such body takes one line. With each case: how many bodies the plug-in is handed.
#[test]
fn what_holds_a_body_of_several_lines_takes_several_lines() {
    let cases = [
        (
            "do",
            "a = do v ← ⟦let q⟧; v\n",
            "a = do\n  v ← ⟦let\n   q⟧\n  v\n",
            2,
        ),
        (
            "tuple",
            "a = h (⟦let q⟧, y)\n",
            "a = h (\n  ⟦let\n   q⟧,\n  y,\n)\n",
            2,
        ),
        (
            "record",
            "a = record { f = ⟦let q⟧; g = y }\n",
            "a = record {\n  f = ⟦let\n   q⟧;\n  g = y;\n}\n",
            2,
        ),
        (
            "cases",
            "a = elim [ zero ↦ ⟦let q⟧ | suc n ↦ y ]\n",
            "a = elim [\n  | zero ↦ ⟦let\n   q⟧\n  | suc n ↦ y\n]\n",
            2,
        ),
        (
            "two deep",
            "a = h (k (⟦let q⟧, y), z)\n",
            "a = h (\n  k (\n    ⟦let\n     q⟧,\n    y,\n  ),\n  z,\n)\n",
            2,
        ),
        (
            "a do in a tuple",
            "a = h (do v ← ⟦let q⟧; v, y)\n",
            "a = h (\n  do\n    v ← ⟦let\n     q⟧\n    v,\n  y,\n)\n",
            2,
        ),
        (
            "only what holds it",
            "a = h (k (x, y), k (⟦let q⟧, y), do v ← ⟦x⟧; v)\n",
            "a = h (\n  k (x, y),\n  k (\n    ⟦let\n     q⟧,\n    y,\n  ),\n  do v ← ⟦x⟧; v,\n)\n",
            4,
        ),
        (
            "a break before the opener",
            "a = h\n    (⟦let q⟧, y)\n",
            "a = h (\n  ⟦let\n   q⟧,\n  y,\n)\n",
            2,
        ),
        (
            "bodies of one line",
            "a = h (⟦x⟧, do v ← ⟦ x  y ⟧; v)\n",
            "a = h (⟦x⟧, do v ← ⟦x y⟧; v)\n",
            4,
        ),
        (
            "no separators",
            "a = (⟦let q⟧ y).0\n",
            "a =\n    (⟦let\n     q⟧\n      y).0\n",
            2,
        ),
        (
            "no group",
            "a = h ⟦let q⟧ y\n",
            "a =\n    h\n      ⟦let\n       q⟧\n      y\n",
            2,
        ),
        (
            "written over several lines and laid out on one",
            "a = h (⟦x\n⟧, y)\n",
            "a = h (⟦x⟧, y)\n",
            2,
        ),
        (
            "antt in a body in antt",
            "a = h (⟦↑ k (⟦let q⟧, z)⟧, y)\n",
            "a = h (\n  ⟦↑k (\n    ⟦let\n     q⟧,\n    z,\n  )⟧,\n  y,\n)\n",
            4,
        ),
    ];
    laid_out_as_wanted(&cases);
}

/// The last line of a body begins where its plug-in chose, so no `do` may be left open on it (spec §7.5). What follows such a body begins a line of antt's own.
/// With each case: how many bodies the plug-in is handed.
#[test]
fn a_do_behind_a_body_of_several_lines_stands_on_a_line_that_antt_began() {
    let cases = [
        (
            "a statement",
            "a = do\n  ⟦let flush⟧ → do w\n  x\n",
            "a = do\n  ⟦let\nflush⟧\n      → do w\n  x\n",
            2,
        ),
        (
            "two statements",
            "a = ⟦let flush⟧ → do w; y\n",
            "a =\n    ⟦let\nflush⟧\n    → do w; y\n",
            2,
        ),
        (
            "a closer alone on its line",
            "a = ⟦let alone⟧ → do w\n",
            "a =\n    ⟦let\n     alone\n⟧\n    → do w\n",
            2,
        ),
        (
            "a last line that is indented",
            "a = ⟦let q⟧ → do w\n",
            "a =\n    ⟦let\n     q⟧\n    → do w\n",
            2,
        ),
        (
            "a do in a do",
            "a = ⟦let q⟧ → do do w\n",
            "a =\n    ⟦let\n     q⟧\n    → do do w\n",
            2,
        ),
        (
            "behind the second body",
            "a = ⟦let q⟧ → ⟦x⟧ → do w\n",
            "a =\n    ⟦let\n     q⟧\n    → ⟦x⟧\n    → do w\n",
            4,
        ),
        (
            "in a do that the body opens first",
            "a = do ⟦let q⟧ → do w\n",
            "a = do\n  ⟦let\n   q⟧\n      → do w\n",
            2,
        ),
        (
            "behind a group that the body opens first",
            "a = h (⟦let q⟧, y) → do w\n",
            "a =\n    h (\n      ⟦let\n       q⟧,\n      y,\n    )\n    → do w\n",
            2,
        ),
        (
            "before an in",
            "a = h ⟦let q⟧ (let y = do w\n    in y).f\n",
            "a =\n    h\n      ⟦let\n       q⟧\n      (let y = do w\n        in y).f\n",
            2,
        ),
        (
            "before a semicolon of the do around it",
            "a = do\n  ⟦let q⟧ → do w\n    ; x\n",
            "a = do\n  ⟦let\n   q⟧\n      → do w\n  x\n",
            2,
        ),
        (
            "ended by a closer",
            "a = h ⟦let q⟧ (do w).f\n",
            "a =\n    h\n      ⟦let\n       q⟧\n      (do w).f\n",
            2,
        ),
        (
            "ended by a separator",
            "a = ⟦let q⟧ → elim [ a ↦ do w | c ↦ do d ]\n",
            "a =\n    ⟦let\n     q⟧\n    → elim [ a ↦ do w | c ↦ do d ]\n",
            2,
        ),
        (
            "before a where",
            "a = ⟦let q⟧ → do w\n  where\n    b = c\n",
            "a =\n    ⟦let\n     q⟧\n    → do w\n  where\n    b = c\n",
            2,
        ),
        (
            "a body of one line",
            "a = ⟦q⟧ → do w\n",
            "a = ⟦q⟧ → do w\n",
            2,
        ),
        (
            "on the next line",
            "a = ⟦let q⟧ →\n    do w\n",
            "a =\n    ⟦let\n     q⟧\n    → do w\n",
            2,
        ),
        (
            "before the body",
            "a = (do w) → ⟦let q⟧\n",
            "a = (do w) → ⟦let\n q⟧\n",
            2,
        ),
    ];
    laid_out_as_wanted(&cases);
}

/// What stands behind a closer on its line is read back as it was written ([`settles`]), wherever that line begins: left of the block around the use, at its
/// column or right of it. `%s` is a body. What counts is how the columns compare, so each text stands in a nest of 1 to 10 blocks, whose items begin at columns
/// 2 to 20, with the closer at each column from 0 to 24. The number of lines of these bodies does not turn on the place, so three runs settle each text.
#[test]
fn what_stands_behind_a_closer_on_its_line_keeps_its_parse() {
    let statements: [&[&str]; 38] = [
        &["v ← ⟦%s⟧ → do w", "x"],
        &["⟦%s⟧ → do w", "x"],
        &["⟦%s⟧ do w", "x"],
        &["⟦%s⟧ → do w; y", "x"],
        &["⟦%s⟧ → do u ← w; u", "x"],
        &["⟦%s⟧ → do do w", "x"],
        &["⟦%s⟧ → do u ← (do w); u", "x"],
        &["⟦%s⟧ → λ z. do w", "x"],
        &["⟦%s⟧ → do w -- c", "x"],
        &["⟦%s⟧ → do w", "  ; y", "x"],
        &["h (⟦%s⟧ → do w", "  , y)", "x"],
        &["record { f = ⟦%s⟧ → do w", "  ; g = y }", "x"],
        &["⟦%s⟧ → ⟦%s⟧ → do w", "x"],
        &["⟦%s⟧ → do ⟦r⟧", "x"],
        &["⟦%s⟧ → do ⟦%s⟧", "x"],
        &["⟦%s⟧ → do h (a, b)", "x"],
        &["h ⟦%s⟧ ⟦↑ let y = do w", "    in y⟧", "x"],
        &["h ⟦%s⟧ ⟦↑ do w⟧", "x"],
        &["x", "⟦%s⟧ → do w"],
        &["let y = ⟦%s⟧ → do w", "x"],
        &["let y = ⟦%s⟧ → do w", "    in y", "x"],
        &["h ⟦%s⟧ (let y = do w", "    in y)", "x"],
        &["h ⟦%s⟧ (do w)", "x"],
        &["h (⟦%s⟧ → do w)", "x"],
        &["h (⟦%s⟧ → do w, y)", "x"],
        &["⟦%s⟧ → (do w)", "x"],
        &["⟦%s⟧ → h (do w, y)", "x"],
        &["⟦%s⟧ → elim [ a ↦ do w | c ↦ do d ]", "x"],
        &["⟦%s⟧ → record { f = do w; g = b }", "x"],
        &["⟦%s⟧ → {! do w !}", "x"],
        &["⟦%s⟧ → do", "  w", "x"],
        &["⟦%s⟧ →", "    do w", "x"],
        &["⟦%s⟧ → w", "x"],
        &["v ← ⟦%s⟧ → w", "x"],
        &["⟦%s⟧ → elim [ a ↦ b | c ↦ d ]", "x"],
        &["⟦%s⟧ → record { f = a; g = b }", "x"],
        &["⟦%s⟧ → let y = a in y", "x"],
        &["⟦%s⟧ → (a, b)", "x"],
    ];
    let declarations: [&[&str]; 10] = [
        &["a = ⟦%s⟧ → do w", "b = c"],
        &["a : ⟦%s⟧ → do w", "a = c"],
        &["a = ⟦%s⟧ → do w", "  where", "    b = c", "d = e"],
        &["a = ⟦%s⟧ where", "  b = ⟦%s⟧ → do w", "  c = e", "d = e"],
        &["a = ⟦%s⟧ where", "  b = c", "d = e"],
        &["a = ⟦%s⟧ → w", "b = c"],
        &["data D (x : ⟦%s⟧) : Type 0 where", "  c : D x", "d = e"],
        &["record R (x : ⟦%s⟧) : Type 0 where", "  f : A", "d = e"],
        &["mod _ (x : ⟦%s⟧) where", "  b = c", "d = e"],
        &["a = ⟦%s⟧ → w", "mutual", "  b = c", "d = e"],
    ];
    let texts = (statements.iter().map(|lines| ("do", *lines)))
        .chain(declarations.iter().map(|lines| ("mod _ where", *lines)));
    let closer_at = |column: usize| format!("let flush {}", "w".repeat(column));
    let bodies: Vec<String> = (["let q", "let under", "let alone"]
        .into_iter()
        .map(String::from))
    .chain((1..=24).map(closer_at))
    .collect();
    for (opener, lines) in texts {
        for (body, depth) in bodies.iter().flat_map(|b| (1..=10).map(move |d| (b, d))) {
            let mut decls = String::new();
            for k in 0..depth {
                let head = if k == 0 && opener == "do" { "a = " } else { "" };
                decls += &format!("{}{head}{opener}\n", " ".repeat(2 * k));
            }
            for line in lines {
                decls += &format!("{}{}\n", " ".repeat(2 * depth), line.replace("%s", body));
            }
            let label = format!("{} with {body}, {depth} deep", lines[0]);
            let uses = decls.matches('⟦').count();
            let (_, calls) = settles(&label, &decls, By::Text, antt_terms::StackBudget::UNLIMITED);
            assert!(
                calls % uses == 0 && calls <= 3 * uses,
                "{label}: {calls} bodies for {uses} uses"
            );
        }
    }
}

/// A term may begin left of the indentation that its caller states: in a second body on the last line of a first ([`fmt::Place::indent`]). Its first line is then like
/// that last line: a `do` that is left open on it gets its own lines, or the `in` would stand right of `w` and be read into the block.
#[test]
fn a_do_on_the_first_line_of_a_term_that_begins_left_of_its_indentation_takes_several_lines() {
    let (_, syntax, plugins) = breaks(By::Text);
    let lay_out = |term: &str, column: usize| {
        let (at, whole) = (fmt::Place { column, indent: 20 }, Span::new(0, term.len()));
        let stack = antt_terms::StackBudget::UNLIMITED;
        fmt::format_term(term, whole, &syntax, &plugins, at, stack)
            .unwrap_or_else(|e| panic!("{}\n{term}", e.message))
    };
    let pad = " ".repeat(22);
    let out = lay_out("let v = do w\n    in z", 0);
    assert_eq!(out, format!("let v = do\n{pad}w\n{pad}in z"));
    assert_eq!(lay_out(&out, 0), out, "it is read back, and is settled");
    // (at or right of the indentation, `w` stands right of every line that antt begins)
    assert_eq!(
        lay_out("let v = do w\n    in z", 20),
        format!("let v = do w\n{}in z", &pad[2..])
    );
}

/// [`settles`] without its counts and its look at the parse, for a plug-in that fills a body.
fn twice(decls: &str) -> String {
    let (_, _, plugins) = breaks(By::Text);
    let lay_out = |text: &str| {
        fmt::format_with(text, antt_terms::StackBudget::UNLIMITED, &plugins)
            .unwrap_or_else(|e| panic!("{}\n--- in:\n{text}", e.render(text)))
    };
    let out = lay_out(&format!("{BREAKS_HEADER}{decls}"));
    assert_eq!(lay_out(&out), out, "not settled in one pass: {decls}");
    out[BREAKS_HEADER.len()..].to_string()
}

/// An empty body begins at the very place where its closer does. It counts as standing in a `do` that this closer ends.
#[test]
fn an_empty_body_that_is_laid_out_over_several_lines_counts_too() {
    assert_eq!(twice("a = do ⟦⟧\n"), "a = do\n  ⟦e\n   f⟧\n");
    for decls in [
        "a = do v ← x; ⟦⟧\n",
        "a = do do ⟦⟧\n",
        "a = h (do ⟦⟧, y)\n",
        "a = {! do ⟦⟧ !}\n",
    ] {
        twice(decls);
    }
}

/// A plug-in may have antt lay out any stretch of the text, so a body may be found to take several lines before the file's own layout comes to it, and after
/// some of the shapes around it were chosen: here a `do`'s, and an outer group's. All are chosen anew. The plug-in is handed 6 bodies, and without the peek 4.
#[test]
fn what_is_learned_of_a_body_in_the_middle_of_a_run_reaches_every_shape_around_it() {
    for (src, wanted) in [
        (
            "a = ⟦@⟧\nb = do v ← (⟦let q⟧, y); v\n",
            "a = ⟦@⟧\nb = do\n  v ← (\n    ⟦let\n     q⟧,\n    y,\n  )\n  v\n",
        ),
        (
            "a = h (⟦@⟧, (⟦let q⟧, y))\n",
            "a = h (\n  ⟦@⟧,\n  (\n    ⟦let\n     q⟧,\n    y,\n  ),\n)\n",
        ),
    ] {
        let (out, calls) = settles(src, src, By::Text, antt_terms::StackBudget::UNLIMITED);
        assert_eq!((&*out, calls), (wanted, 6));
    }
}

/// Places where a body stands in the terms of Rattle, a host that links antt with a plug-in of its own: `%s` is a body.
const RATTLES_PLACES: [(&str, &str); 21] = [
    ("do", "λ r. do v ← (⟦%s⟧).entry; ⌜ r ≡ v ⌝"),
    (
        "do2",
        "λ r. do v ← (⟦%s⟧).entry; w ← (⟦%s⟧).exit; ⌜ r ≡ v ⌝",
    ),
    (
        "doblock",
        "λ r. do\n      v ← (⟦%s⟧).entry\n      ⌜ r ≡ v ⌝",
    ),
    ("bind", "λ r. (⟦%s⟧).entry >>= λ v. ⌜ r ≡ v ⌝"),
    ("paren", "λ r. ((⟦%s⟧).entry >>= λ v. ⌜ r ≡ v ⌝)"),
    ("tuple", "h (⟦%s⟧, ⟦%s⟧, y)"),
    ("rec", "h (record { a = ⟦%s⟧; b = y })"),
    ("let", "let a = ⟦%s⟧ in h a"),
    ("letm", "let a = ⟦%s⟧ in let b = ⟦%s⟧ in h a"),
    ("app", "h a ⟦%s⟧ b ⟦%s⟧ c"),
    ("claim", "⌜ ⟦%s⟧ ≡ ⟦%s⟧ ⌝"),
    ("bare", "⟦%s⟧"),
    ("dopar", "h (do v ← (⟦%s⟧).entry; ⌜ v ⌝) b"),
    ("dodo", "do v ← (do w ← (⟦%s⟧).entry; ⌜ w ⌝); ⌜ v ⌝"),
    ("listdo", "h (do v ← (⟦%s⟧).entry; ⌜ v ⌝, y)"),
    ("lamt", "λ r. ∀ₛ (λ i. do v ← (⟦%s⟧).entry; ⌜ i ≡ v ⌝)"),
    ("if", "if a then ⟦%s⟧ else (do v ← (⟦%s⟧).entry; ⌜ v ⌝)"),
    (
        "star",
        "(⟦%s⟧).exit >>= λ v. ⌜ a ⌝ ∗ ((⟦%s⟧).entry >>= λ w. ⌜ b ⌝)",
    ),
    ("quote", "h (do v ← (f ⟦%s⟧ ⟦%s⟧).entry; ⌜ v ⌝; ⌜ v ⌝)"),
    ("cm", "h (⟦%s⟧, -- c\n y)"),
    ("dom", "do v ← (⟦%s⟧).entry; ⌜ v ⌝ -- c"),
];

/// Bodies that Rattle writes at [`RATTLES_PLACES`], in its own language. To [`Breaks`] they differ only in their length and in where they are broken. They are kept whole for what
/// antt's lexer has to pass over unread: quotes, braces and comment signs, which outside a body would mean something to it.
const RATTLES_BODIES: [(&str, &str); 31] = [
    ("let", "{ let q = x; q }"),
    ("lets", "{ let q = x; let p = q; p + q }"),
    ("nested", "{ let q = { let p = x; p }; q }"),
    ("bare", "{ x }"),
    ("blockblock", "{ { x } }"),
    ("if", "if x > 1 { x } else { 2 }"),
    (
        "iflong",
        "if x > 1 && x < 200 && x != 77 && x != 78 { x } else { let q = x; q }",
    ),
    ("ifstmt", "{ if x > 1 { g(); } x }"),
    ("match", "match x { 0 => 1, _ => x }"),
    ("matchb", "match x { 0 => { let q = x; q } _ => x }"),
    ("for", "{ for i in 0..x { g(i); } x }"),
    ("while", "{ while x > 1 { g(); } x }"),
    ("loop", "loop { break x; }"),
    ("letelse", "{ let (1 | 2) = x else { return 3 }; x }"),
    ("comment", "{ /* c */ let q = x; q }"),
    ("lcomment", "{ // c\n let q = x; q }"),
    ("tail", "x // c\n"),
    ("mid", "{ let q = x; // c\n q }"),
    ("innerl", "{\n // c\n x\n}"),
    ("str", "{ let s = b\"a\n b\"; x }"),
    ("raw", "{ let s = br#\"a\n b\"#; x }"),
    ("call", "f({ let q = x; q }, y)"),
    ("callarr", "f([1, 2, { let q = x; q }])"),
    (
        "long",
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa(bbbbbbbbbbbbbbbbbbbbbbbbbb, cccccccccccccccccccccccccccc, dddddddddddddddddd)",
    ),
    ("struct", "S { a: { let q = x; q }, b: 1 }"),
    ("chain", "x + { let q = x; q } + y"),
    ("unsafe", "unsafe { g(); x }"),
    ("expr", "x + 1"),
    ("assign", "{ x = 1; y += 2; x }"),
    ("multi", "{ let a = 1;\n\n\n let b = 2; a }"),
    ("index", "a[{ let q = x; q }]"),
];

/// Each of Rattle's bodies at each of Rattle's places is settled in one pass: as a declaration's value in a file, and as a term that a host has laid
/// out by itself ([`fmt::format_term`]: "laid out again at the same place, the text does not change").
#[test]
fn rattles_bodies_at_rattles_places_are_settled_in_one_pass() {
    let stack = antt_terms::StackBudget::UNLIMITED;
    let mut reshaped = 0;
    for ((place, term), (body, text)) in
        (RATTLES_PLACES.iter()).flat_map(|p| RATTLES_BODIES.iter().map(move |b| (*p, *b)))
    {
        let (label, term) = (format!("{body} at {place}"), term.replace("%s", text));
        let uses = term.matches('⟦').count();
        let (_, calls) = settles(&label, &format!("a = {term}\n"), By::Text, stack);
        assert!(calls == uses || calls == 2 * uses, "{label}: {calls} calls");
        reshaped += usize::from(calls > uses);
        let (_, syntax, plugins) = breaks(By::Text);
        for (column, indent) in [(0, 0), (4, 4), (23, 2)] {
            let at = fmt::Place { column, indent };
            let lay_out = |term: &str| {
                let src = format!("{}{term}", host_before(at));
                let whole = Span::new(src.len() - term.len(), src.len());
                fmt::format_term(&src, whole, &syntax, &plugins, at, stack)
                    .unwrap_or_else(|e| panic!("{label} at {at:?}: {}\n{src}", e.message))
            };
            let out = lay_out(&term);
            let again = lay_out(&out);
            assert!(
                out == again,
                "{label} at {at:?}: not settled in one pass\n--- input:\n{term}\n--- first:\n{out}\n--- second:\n{again}"
            );
        }
    }
    // (if few texts change shape, this loop tests nothing)
    assert!(reshaped > 100, "only {reshaped} files were laid out twice");
}

/// Comments around a body that takes several lines, in a `do` or a group that is written on one line.
#[test]
fn comments_beside_a_body_of_several_lines_are_settled_in_one_pass() {
    for (k, src) in [
        "a = do v ← ⟦let q⟧; {- c -} v\n",
        "a = do {- c -} v ← ⟦let q⟧; v\n",
        "a = do v ← ⟦let q⟧ {- c -}; v\n",
        "a = do v ← ⟦let q⟧; v {- c -}\n",
        "a = do v ← ⟦let q⟧; v -- c\n",
        "a = h ({- c -} ⟦let q⟧, y)\n",
        "a = h (⟦let q⟧ {- c -}, y)\n",
        "a = h (⟦let q⟧, {- c -} y)\n",
        "a = h (⟦let q⟧, y {- c -})\n",
        "a = h (⟦let q⟧, y) -- c\n",
        "a = h {- c -} (⟦let q⟧, y)\n",
        "a = do v ← ⟦let q⟧; v\n  -- c\nb = x\n",
        "a = do v ← ⟦let q⟧; v\n-- c\nb = x\n",
    ]
    .into_iter()
    .enumerate()
    {
        let stack = antt_terms::StackBudget::UNLIMITED;
        let (out, _) = settles(&format!("comment {k}"), src, By::Text, stack);
        assert_eq!(
            out.matches("c").count(),
            1,
            "the comment is kept, once\n{out}"
        );
    }
}

/// A body that takes one line where lines have no width, and several where it comes to stand: the `do` that was left open on its last line is opened.
#[test]
fn a_do_that_is_left_open_on_the_last_line_of_a_body_is_opened() {
    let long = "n".repeat(fmt::WIDTH - 20);
    let src = format!("a = let {long} = e in ⟦b w⟧ → do w\nb = c\n");
    let stack = antt_terms::StackBudget::UNLIMITED;
    let wanted = format!("a =\n    let {long} = e in\n    ⟦b\n     w⟧ → do\n      w\nb = c\n");
    assert_eq!(settles("astray", &src, By::Column, stack), (wanted, 3));
}

/// The bound on the runs, met: under a plug-in whose lines turn on the column, each run may bring one more body to a place where it takes several lines.
/// Here a body does so left of column 20. Its last word is long, so what follows it on its last line stands right of that, and keeps to one line in that
/// run. The next run opens the group around the body, and the group inside begins a line of its own, left of column 20. So `n` bodies take `n + 1` runs, the one
/// with no width among them. The result is settled all the same ([`settles`]).
#[test]
fn the_shapes_are_settled_in_one_run_more_than_there_are_bodies_and_dos_at_the_worst() {
    let n = 4;
    let body = format!("b {}", "w".repeat(16));
    let term = (0..n).fold("z".to_string(), |inner, _| format!("k (⟦{body}⟧, {inner})"));
    let stack = antt_terms::StackBudget::UNLIMITED;
    let (out, calls) = settles("by the column", &format!("a = {term}\n"), By::Column, stack);
    assert_eq!(
        calls,
        n * (n + 1),
        "{n} bodies in each of {n} + 1 runs\n{out}"
    );
    assert_eq!(
        out.matches("⟦b\n").count(),
        n,
        "each takes several lines\n{out}"
    );
    // So it is with blocks: each run opens one more `do`, until the bodies begin right of column 20.
    let term = (0..n).fold("z".to_string(), |inner, _| format!("⟦{body}⟧ → do {inner}"));
    let (out, calls) = settles(
        "by the column, `do`s",
        &format!("a = {term}\n"),
        By::Column,
        stack,
    );
    assert_eq!((calls, out.matches("do\n").count()), (n * 4, 2), "{out}");
}

/// The first refusal that is met ends the layout: one that only the second run meets, and one that a second run would not have met.
#[test]
fn the_first_refusal_that_is_met_ends_the_layout() {
    for (word, calls) in [("shy", 4), ("bold", 2)] {
        let (breaks, _, plugins) = breaks(By::Text);
        let src = format!("{BREAKS_HEADER}a = h (⟦let q⟧, ⟦{word}⟧)\n");
        let e = fmt::format_with(&src, antt_terms::StackBudget::UNLIMITED, &plugins)
            .expect_err("the plug-in refuses the word");
        assert_eq!(e.span.text(&src), word);
        assert_eq!(breaks.calls.get(), calls, "{word}");
    }
}

/// What settling costs, in bodies handed to the plug-in, whose lines go by the text: each body twice, however many groups stand around it and however
/// many bodies the file has. So too for bodies in the antt of bodies, with a group to open at each level: what was learned of a body is
/// kept for the whole text, or the cost would double with each level.
#[test]
fn settling_costs_a_second_run() {
    antt_terms::with_large_stack(|stack| {
        let deep = 400;
        let nest = format!("a = {}⟦let q⟧{}\n", "h (".repeat(deep), ", y)".repeat(deep));
        assert_eq!(settles("a deep nest", &nest, By::Text, stack).1, 2);
        let many: String = (0..1000)
            .map(|k| format!("a{k} = h (⟦let q⟧, y)\n"))
            .collect();
        assert_eq!(settles("many bodies", &many, By::Text, stack).1, 2000);
        let m = 30;
        let chain = (1..m).fold("⟦let q⟧".to_string(), |inner, _| {
            format!("⟦↑ h ({inner}, y)⟧")
        });
        let (_, calls) = settles(
            "bodies in bodies",
            &format!("a = h ({chain}, y)\n"),
            By::Text,
            stack,
        );
        assert_eq!(calls, 2 * m);
    });
}

/// The tree of a `use` line that a host's own text holds keeps its comments, and its layout is a fixed point ([`fmt::format_use_tree`]).
#[test]
fn a_use_tree_with_a_comment_anywhere_is_laid_out_to_a_fixed_point() {
    let road = |src: &str, from: usize, place: fmt::Place| {
        let (at, stack) = (
            Span::new(from, src.len()),
            antt_terms::StackBudget::UNLIMITED,
        );
        fmt::format_use_tree(src, at, place, fmt::WIDTH, stack).map_err(|e| e.message.to_string())
    };
    let lines: &[&[&str]] = &[
        &["M"],
        &["A.B", "as", "C"],
        &["M.{", "a", "}"],
        &[
            "M.{",
            "a",
            "as",
            "b",
            ",",
            "syntax",
            "⟦◌⟧",
            ",",
            "N.{",
            "c",
            "}",
            "}",
        ],
    ];
    let tried = with_a_comment_in_each_gap(&road, lines);
    assert!(
        tried > 10_000,
        "only {tried} cases ran: expected over 10,000"
    );
}

#[test]
fn the_word_package_counts_in_the_width_of_a_use_tree() {
    let laid_out = |last: &str| {
        let src = format!(
            "use package.{}.{last}.{{b, c}}",
            "a".repeat(fmt::WIDTH - 24)
        );
        let (at, place) = (
            Span::new(4, src.len()),
            fmt::Place {
                column: 4,
                indent: 0,
            },
        );
        fmt::format_use_tree(
            &src,
            at,
            place,
            fmt::WIDTH,
            antt_terms::StackBudget::UNLIMITED,
        )
        .unwrap()
    };
    assert!(laid_out("Fits").ends_with(".Fits.{b, c}"));
    assert!(laid_out("Opens").ends_with(".Opens.{\n  b, c,\n}"));
}

fn cases() -> u64 {
    (std::env::var("ANTT_FMT_CASES").ok())
        .and_then(|s| s.parse().ok())
        .unwrap_or(300)
}

#[test]
fn generated_programs() {
    for seed in 0..cases() {
        let src = common::program(seed);
        check_properties(&format!("seed {seed}"), &src);
    }
}

/// `src` with one thing done to it: cut short, or a token dropped, doubled, swapped with the next, or replaced or joined by a piece of syntax.
fn broken(rng: &mut common::Rng, src: &str) -> String {
    const PIECES: &[&str] = &[
        "(", ")", "{", "}", "[", "]", ".", ";", ",", "@", "\"", "«", "»", "{-", "-}", "--", "{!",
        "!}", "\n", "\n ", "\n      ", " ", "\t", "\\", "←", "◌", "?", "_", "|", "=", ":", "→",
        "↦", "λ", "0", "0x", ".0", "where", "do", "let", "in", "elim", "as", "use", "mod", "pub",
        "open", "record", "data", "module", "mutual", "abbrev", "pattern", "package", "syntax",
        "unfold", "Type", "hcom", "\u{200b}", "\r", "⦃", "⦄", "instance", "b'",
    ];
    let toks = antt_elab::token::lex(src).expect("the text is whole").toks;
    let nth = rng.below(toks.len());
    let span = |k: usize| {
        let at = toks[k.min(toks.len() - 1)].span;
        (at.start as usize, at.end as usize)
    };
    let ((from, to), (next, end), piece) = (span(nth), span(nth + 1), rng.pick(PIECES));
    let (before, it, after) = (&src[..from], &src[from..to], &src[to..]);
    match rng.below(7) {
        0 => src[..src.floor_char_boundary(rng.below(src.len()))].to_string(),
        1 => format!("{before}{after}"),
        2 => format!("{before}{it} {it}{after}"),
        3 if to <= next => {
            let (between, other) = (&src[to..next], &src[next..end]);
            format!("{before}{other}{between}{it}{}", &src[end..])
        }
        4 => format!("{before}{piece}{after}"),
        5 => format!("{before}{it}{piece}{after}"),
        _ => format!("{before}{piece} {it}{after}"),
    }
}

/// A text that has been damaged is refused at a place in it, in words; or it is read, and then the formatter's guarantees hold. Nothing panics. (About three seconds.)
#[test]
fn broken_text_is_refused_at_a_place_or_read() {
    let n: u64 = std::env::var("ANTT_BROKEN_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(6_000);
    let mut whole: Vec<String> = (0..100).map(common::program).collect();
    whole.extend((corpus().iter()).map(|path| std::fs::read_to_string(path).expect("readable")));
    let (mut refused, mut wrong) = (0, Vec::new());
    for seed in 0..n {
        let mut rng = common::Rng::new(seed);
        let src = &whole[rng.below(whole.len())];
        let src = broken(&mut rng, src);
        let held = std::panic::catch_unwind(|| {
            let Err(e) = parse_file(&src, antt_terms::StackBudget::UNLIMITED) else {
                check_properties(&format!("broken {seed}"), &src);
                return false;
            };
            let (from, to) = (e.span.start as usize, e.span.end as usize);
            assert!(
                from <= to && src.get(from..to).is_some(),
                "the refusal's place {from}..{to} is not in the text"
            );
            assert!(
                !e.message.to_string().is_empty() && !e.render(&src).is_empty(),
                "a refusal with no words"
            );
            true
        });
        match held {
            Ok(no) => refused += u64::from(no),
            Err(_) => wrong.push(seed),
        }
    }
    assert_eq!(wrong, [0; 0], "these seeds panicked, as printed above");
    // (too few: the damage does too little; all: the formatter was never asked)
    assert!(
        n < 100 || (refused > n / 4 && refused < n),
        "{refused} of {n} were refused"
    );
}

/// The generator's names as parts of operators of every shape. They stand in any order, as in a text that does not check.
#[test]
fn generated_programs_among_operators() {
    let brought = [
        ("◌f◌", Some(6)),
        ("◌g◌", Some(1)),
        ("◌A◌B◌", Some(2)),
        ("x◌y◌p◌", Some(0)),
        ("x◌y◌", Some(0)),
        ("zero◌suc", None),
        ("α₁◌α₁", None),
        ("◌xs", Some(9)),
        ("◌⊥◌even?", Some(9)),
        ("ℕ◌", Some(8)),
        ("◌[]◌", None),
    ]
    .map(|(name, level): (&str, Option<u32>)| {
        let assoc = [Assoc::Non, Assoc::Left][name.len() % 2];
        (name.to_string(), level.map(|level| Fixity { assoc, level }))
    });
    for seed in 0..cases() {
        let src = common::program(seed);
        check_properties_among(&format!("seed {seed}"), &src, &brought);
    }
}

/// A comment moves a break only where its line is nearly full, so each text is laid out within many widths.
#[test]
fn generated_programs_crowded_with_comments() {
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    for seed in 0..cases() {
        let src = common::Gen::crowded_with_comments(seed).program();
        check_properties(&format!("crowded {seed}"), &src);
        for width in (20..fmt::WIDTH).step_by(4) {
            let within = |src: &str| {
                fmt::format_among(src, unlimited, &Default::default(), &[], width).unwrap()
            };
            let out = within(&src);
            assert_eq!(within(&out), out, "seed {seed}, {width} columns:\n{src}");
        }
    }
}

#[test]
fn generated_terms_crowded_with_comments() {
    let places = [(0, 0), (11, 0), (8, 8), (30, 2), (60, 56), (85, 8)];
    for seed in 0..cases() {
        for (column, indent) in places {
            let place = fmt::Place { column, indent };
            let src = common::Gen::crowded_with_comments(seed).term(column, indent);
            let in_its_line =
                |term: &str| term_from(&format!("{}{term}", host_before(place)), column, place);
            let out = in_its_line(&src).unwrap_or_else(|why| panic!("seed {seed}: {why}\n{src}"));
            let said = format!("seed {seed} at {place:?}:\n{src}\n---\n{out}");
            assert_eq!(in_its_line(&out).as_ref(), Ok(&out), "{said}");
            // (cut out of a line that is indented far, a layout may read otherwise)
            if indent < 10 {
                assert_eq!(wrong_with(&term_from, &src, &out, place), None, "{said}");
            }
        }
    }
}

#[test]
fn generated_programs_with_bodies_of_several_lines() {
    let uses = &[
        "⟦a⟧",
        "⟦let q⟧",
        "⟦let under q⟧",
        "⟦let flush q⟧",
        "⟦let q alone⟧",
        "⟦a_long_word_of_a_body a_long_word_of_a_body a_long_word⟧",
        "⟦↑f (⟦let q⟧, do a; b) x⟧",
        "⟦↑a_function_with_a_long_name (its first argument) (its second argument) λ x. x⟧",
    ];
    for seed in 0..cases() {
        let src = format!("a = b\n{}", common::Gen::with_uses(seed, uses).program());
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let (out, _) = settles(&format!("seed {seed}"), &src, By::Text, unlimited);
        let comments = |text: &str| comments_and_the_rest(text).0;
        assert_eq!(comments(&src), comments(&out), "seed {seed}:\n{src}");
    }
}

/// However tuples, records and applications alternate, a deep nest keeps within the width.
#[test]
fn a_deep_nest_of_mixed_groups_keeps_within_the_width() {
    let level = |inner: String, k: usize| match k % 3 {
        0 => format!("(a_name_of_some_length, f a_name_of_some_length (g {inner} a_name))"),
        1 => format!("(record {{ a_label = h {inner} a_name_of_some_length; b = c }})"),
        _ => format!("(a_name_of_some_length, {inner})"),
    };
    let src = format!("x = {}\n", (0..200).fold("z".to_string(), level));
    antt_terms::with_large_stack(move |_| {
        let out = check_properties_among("mixed nest", &src, &[]);
        assert!(
            out.lines().all(|l| l.chars().count() <= fmt::WIDTH),
            "{out}"
        );
    });
}

#[test]
fn generated_nests() {
    antt_terms::with_large_stack(|_| {
        for seed in 0..cases() {
            let src = common::Gen::new(seed).nest();
            check_properties(&format!("nest {seed}"), &src);
        }
    });
}

fn corpus() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fmt");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| {
            p.extension().is_some_and(|x| x == "antt")
                && !p.to_string_lossy().ends_with(".expected.antt")
        })
        .collect();
    files.sort();
    assert!(!files.is_empty(), "no corpus under {}", dir.display());
    files
}

/// Appends every `.antt` file under `dir`, at any depth, except `.core.antt` ones, in sorted order.
fn surface_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .filter_map(Result::ok)
        .map(|e| e.path())
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            surface_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "antt")
            && !p.to_string_lossy().ends_with(".core.antt")
        {
            out.push(p);
        }
    }
}

#[test]
fn surface_fixtures_keep_their_parse_and_reach_a_fixed_point() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface");
    let mut files = Vec::new();
    surface_files(&root, &mut files);
    assert!(
        files.len() > 100,
        "found only {} surface fixtures under {}",
        files.len(),
        root.display()
    );
    eprintln!("FMT-PROPERTIES: {} surface fixture(s)", files.len());
    // the parser and the formatter recurse as deep as the brackets they read, and these inputs are
    // written for other purposes: run on the kernel's large stack, as `antt fmt` does
    antt_terms::with_large_stack(move |_| {
        for path in &files {
            let label = path
                .strip_prefix(&root)
                .unwrap()
                .to_string_lossy()
                .to_string();
            let src = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{label}: {e}"));
            // (a fixture that does not parse fails here by name; the fixture gate refuses one too)
            check_properties(&label, &src);
        }
    });
}

#[test]
fn corpus_properties_and_goldens() {
    for path in corpus() {
        let label = path.file_name().unwrap().to_string_lossy().to_string();
        let src = std::fs::read_to_string(&path).unwrap();
        check_properties(&label, &src);
        let expected_path = path.with_extension("expected.antt");
        if std::env::var_os("ANTT_BLESS_FMT_GOLDENS").is_some() {
            let out = fmt::format(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
            std::fs::write(&expected_path, out).unwrap();
        }
        let expected = std::fs::read_to_string(&expected_path)
            .unwrap_or_else(|e| panic!("{}: {e}", expected_path.display()));
        let out = fmt::format(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
        assert!(
            out == expected,
            "{label}: output differs from {} (ANTT_BLESS_FMT_GOLDENS=1 renews it: read the diff)\n--- got:\n{out}",
            expected_path.display()
        );
        assert_eq!(
            fmt::format(&expected, antt_terms::StackBudget::UNLIMITED).unwrap(),
            expected,
            "{label}: the golden is not a fixed point"
        );
    }
}
