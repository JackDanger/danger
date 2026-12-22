// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Native literals in core text.

use super::*;

const ALL: [&str; 2] = ["--allow-native-ext", "nat,list,char,string"];

fn of(sort: &str, term: &str) -> String {
    format!("t : \"Prim.Id\" {{0}} \"Prim.Native.{sort}\" ({term}) ({term})\nt = \"Prim.refl\"\n")
}

/// The main kernel has no room for so long a text in one term.
#[test]
fn a_body_that_fills_a_table_is_named_and_the_rest_is_checked() {
    let (text, long) = ("\"Prim.Native.String.String\"", "a".repeat(40 << 20));
    let module = format!(
        "symbol \"N.@{{f}}\" ≤ ⊤\n\n\"N.f.@unfolding\" : {text}\n\"N.f.@unfolding\" = \\string \"{long}\"\n\n\
         sealed \"N.f\" : Sub {text} [Υ \"N.@{{f}}\" ↦ \"N.f.@unfolding\"]\n"
    );
    let dir = Scratch::new("rows");
    let into = dir.checked("c", &[["N", &module, ""]]);
    let words = ["not checked: in the check of `N.f.@unfolding`", "is full"];
    ends(&[ALL[0], ALL[1], "--kernel", "new", &into], 3, &words);
}

#[test]
fn a_literal_is_read_as_it_is_printed() {
    let dir = Scratch::new("read");
    for (sort, term) in [
        ("Nat.ℕ", r"\nat 0"),
        ("Nat.ℕ", r"\nat 340282366920938463463374607431768211456"),
        ("Char.Char", r#"\char "\"""#),
        ("Char.Char", r#"\char "\0""#),
        ("String.String", r#"\string """#),
        ("String.String", r#"\string "a\" -- {- \\""#),
        ("String.String", r#"\string "\n\u{202e}λ) \\nat 1""#),
    ] {
        let text = of(sort, term);
        let stated = text.lines().next().expect("a line");
        let args = [
            ALL[0],
            ALL[1],
            "--show",
            "t",
            &dir.put("t.core.antt", &text),
        ];
        ends(&args, 0, &[&format!("\n{stated}\n")]);
    }
    // (where a face cannot hold, a literal may be applied or projected from)
    for term in [r"\nat 5 (\nat 6)", r"\nat 5 @ 0", r"(\nat 5).x"] {
        let stated = format!("t : Sub {{}} [⊥ ↦ {term}]");
        let text = dir.put("t.core.antt", format!("{stated}\nt = in_s (record {{}})\n"));
        let args = [ALL[0], ALL[1], "--show", "t", &text];
        ends(&args, 0, &[&format!("\n{stated}\n")]);
    }
}

#[test]
fn what_is_no_literal_is_refused() {
    let dir = Scratch::new("refused");
    for (sort, term, words) in [
        ("Nat.ℕ", r"\nat 007", r"write this literal `\nat 7`"),
        ("Nat.ℕ", r"\nat 5x", "is no literal"),
        ("Nat.ℕ", r#"\nat "5""#, "is no literal"),
        ("Nat.ℕ", r"\nat  5", "a backslash begins"),
        ("Nat.ℕ", "\\nat\n  5", "a backslash begins"),
        ("Nat.ℕ", r"\nat -5", "a backslash begins"),
        ("Nat.ℕ", r"\ 5", "a backslash begins"),
        ("Nat.ℕ", r"\list 5", "no literals of `list`"),
        ("Nat.ℕ", r"\Nat 5", "no literals of `Nat`"),
        ("Nat.ℕ", r#""Prim.Native.Nat.suc" \nat 5"#, "in parentheses"),
        ("Nat.ℕ", r#"\string "5""#, "t: "),
        ("Char.Char", r#"\char "ab""#, "is no literal"),
        ("Char.Char", r#"\char "\u{d800}""#, "is no literal"),
        (
            "String.String",
            r#"\string "\x41""#,
            r#"literal `\string "A"`"#,
        ),
        ("String.String", "\\string \"a\n  ", "a backslash begins"),
        ("String.String", "\\string \"\u{202e}\"", "U+202E"),
    ] {
        let text = dir.put("t.core.antt", of(sort, term));
        ends(&[ALL[0], ALL[1], &text], 1, &[words]);
    }
    let text = dir.put("t.core.antt", "t : Type 0\nt = \\nat 5\n");
    ends(&[&text], 1, &["--allow-native-ext"]);
}

/// What the extensions are trusted for, at samples: each operation's answer is what its built-in definition computes.
#[test]
fn native_code_agrees_with_the_built_in_definitions() {
    let written = |ext: &str, all: &[&str]| {
        Vec::from_iter(all.iter().map(|it| match ext {
            "nat" => format!("(\\nat {it})"),
            _ => format!("(\\{ext} {})", antt_text::quoted::write(it)),
        }))
    };
    let samples = |sort: &str| match sort.rsplit('.').next() {
        Some("ℕ\"") => written("nat", &["0", "1", "2", "3", "4", "6", "7", "12"]),
        Some("String\"") => written("string", &["", "a", "ab", "b", "λa", "a→", "𝔅λ", "aab"]),
        _ => written(
            "char",
            &[
                "\0",
                "\u{7f}",
                "\u{80}",
                "\u{7ff}",
                "\u{800}",
                "\u{ffff}",
                "\u{10000}",
            ],
        ),
    };
    let (all, mut text) = (built_in::MODULES.map(|it| it.1).concat(), String::new());
    let scalars = antt_native::ALL.iter().filter_map(|it| it.scalar());
    for op in scalars.flat_map(|it| it.ops()) {
        let body = format!("\"{op}.@unfolding\"");
        let ty = all.split(&format!("\n{body} ")).nth(1).expect("stated");
        let mut sorts = Vec::from_iter(ty.split_whitespace().filter(|it| it.starts_with('"')));
        let (answer, mut calls) = (sorts.pop().expect("a type"), vec![String::new()]);
        for sort in sorts {
            let samples = samples(sort);
            let longer = |call| samples.iter().map(move |it| format!("{call} {it}"));
            calls = Vec::from_iter(calls.iter().flat_map(longer));
        }
        for call in calls {
            let t = format!("t{}", text.len());
            text += &format!(
                "{t} : \"Prim.Id\" {{0}} {answer} (\"{op}\" {call}) ({body} {call})\n{t} = \"Prim.refl\"\n"
            );
        }
    }
    let dir = Scratch::new("agree");
    let text = dir.put("t.core.antt", text);
    let args = ["--kernel", "both", ALL[0], ALL[1], &text];
    ends(&args, 0, &["checked: 1695 items"]);
    // (the numbers that are characters)
    for n in [0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10_ffff, 0x11_0000] {
        let term = format!("\"Prim.Native.Char.char\" (\\nat {n}) record {{}}");
        let text = dir.put("t.core.antt", of("Char.Char", &term));
        let status = char::from_u32(n).is_none();
        ends(&[ALL[0], ALL[1], &text], status.into(), &[]);
    }
}
