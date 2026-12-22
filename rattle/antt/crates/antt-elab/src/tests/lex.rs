// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lexer tests (spec §2.1, docs/elaborator/s2-lexing-layout-mixfix.md).

use crate::error::SyntaxErrorKind;
use crate::token::{Rw, TokKind, Trivium, lex};

fn kinds(src: &str) -> Vec<(TokKind, &str)> {
    let toks = lex(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
    toks.toks
        .iter()
        .map(|t| (t.kind, t.span.text(src)))
        .filter(|(k, _)| *k != TokKind::Eof)
        .collect()
}

fn lex_err(src: &str) -> String {
    match lex(src) {
        Ok(t) => panic!("expected a lexical error, got {:?}", t.toks),
        Err(e) => {
            assert_eq!(e.kind, SyntaxErrorKind::Parse);
            e.render(src)
        }
    }
}

#[test]
fn names_are_maximal_runs() {
    use TokKind::*;
    assert_eq!(
        kinds("[] [[◌]] +-comm x=y ∣◌∣ a--b even? x' α₁"),
        vec![
            (Name, "[]"),
            (Name, "[[◌]]"),
            (Name, "+-comm"),
            (Name, "x=y"),
            (Name, "∣◌∣"),
            (Name, "a--b"),
            (Name, "even?"),
            (Name, "x'"),
            (Name, "α₁")
        ]
    );
    // free-standing, the same characters are reserved words
    assert_eq!(
        kinds("[ | ] = : → λ _ ×"),
        vec![
            (Rw(self::Rw::LBrack), "["),
            (Rw(self::Rw::Bar), "|"),
            (Rw(self::Rw::RBrack), "]"),
            (Rw(self::Rw::Eq), "="),
            (Rw(self::Rw::Colon), ":"),
            (Rw(self::Rw::Arrow), "→"),
            (Rw(self::Rw::Lambda), "λ"),
            (Rw(self::Rw::Underscore), "_"),
            (Rw(self::Rw::Times), "×"),
        ]
    );
    // `λx` is one name, not λ then x (Agda's rule; the space is required)
    assert_eq!(kinds("λx"), vec![(Name, "λx")]);
    // delimiters split runs without spaces
    assert_eq!(
        kinds("f(x,y){z;w}"),
        vec![
            (Name, "f"),
            (LParen, "("),
            (Name, "x"),
            (Comma, ","),
            (Name, "y"),
            (RParen, ")"),
            (LBrace, "{"),
            (Name, "z"),
            (Semi, ";"),
            (Name, "w"),
            (RBrace, "}")
        ]
    );
    assert_eq!(
        kinds("f⦃-x⦄-- y"),
        vec![
            (Name, "f"),
            (LInstance, "⦃"),
            (Name, "-x"),
            (RInstance, "⦄")
        ]
    );
}

/// The lexer has no rule on the parts of a name: `_` is a name character like another to it. (That
/// each part between `_` places be a name is a rule of antt's operator notation, which the scope
/// checker holds the names antt's own text declares and binds to: tests/scope.rs.)
#[test]
fn a_names_parts_are_not_the_lexers_business() {
    use TokKind::*;
    assert_eq!(
        kinds(
            "◌rw◌ count◌0 and◌elim◌left [◌] λ◌ ◌?a◌ ◌--◌ ◌inj◌ a__b M.◌rw◌ Sg.tail_pair_0 r .◌in◌"
        ),
        vec![
            (Name, "◌rw◌"),
            (Name, "count◌0"),
            (Name, "and◌elim◌left"),
            (Name, "[◌]"),
            (Name, "λ◌"),
            (Name, "◌?a◌"),
            (Name, "◌--◌"),
            (Name, "◌inj◌"),
            (Name, "a__b"),
            (QName, "M.◌rw◌"),
            (QName, "Sg.tail_pair_0"),
            (Name, "r"),
            (ProjName, ".◌in◌"),
        ]
    );
    // what `not_a_name` refuses are exactly the runs that alone do not lex as a name
    for part in [
        "do", "in", "λ", "∧", "[", "|", "=", ":", "0", "42", "0x1f", "?", "?x", "--", "--x", "x",
        "+", "[]", "even?", "a--b", "Type₁", "do'", "rw",
    ] {
        let alone = lex(part).unwrap();
        let is_name = alone.toks.first().is_some_and(|t| t.kind == Name);
        assert_eq!(crate::token::not_a_name(part).is_none(), is_name, "{part}");
    }
    // and a name with such a part is no operator's; nor is one atom, whatever it holds
    for name in [
        "◌do◌",
        "count◌0",
        "and◌elim◌left",
        "[◌]",
        "λ◌",
        "◌?a◌",
        "◌--◌",
        "a◌◌b",
        "max_len",
        "_+_",
    ] {
        assert!(!crate::fixity::is_operator_name(name), "{name}");
    }
    assert!(crate::fixity::is_operator_name("◌_+_◌"));
    for name in [
        "◌inj◌",
        "do'◌",
        "◌rw◌",
        "∷◌",
        "even?◌",
        "[[◌]]",
        "count◌plus",
    ] {
        assert!(crate::fixity::is_operator_name(name), "{name}");
    }
}

/// An escaped name, `«in»` (§2.1): one name, whatever it spells. The token's span is the whole of
/// what is written; its text is the name.
#[test]
fn an_escaped_name_is_one_name_whatever_it_spells() {
    use TokKind::*;
    // (kind, as written, what it spells)
    let read = |src: &str| -> Vec<(TokKind, String, String)> {
        let toks = lex(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
        (0..toks.len() - 1)
            .map(|k| crate::token::TokIx(k as u32))
            .map(|t| {
                assert_eq!(
                    toks.is_escaped(t),
                    toks.written(src, t).contains('«'),
                    "{src}"
                );
                let (written, text) = (toks.written(src, t), toks.text(src, t));
                (toks.kind(t), written.to_string(), text.to_string())
            })
            .collect()
    };
    let one = |k: TokKind, w: &str, t: &str| vec![(k, w.to_string(), t.to_string())];
    // a reserved word, the start of a comment, a part that is no name, two holes
    // together, an operator's name, punctuation that is a name character
    for name in ["in", "λ", "→", ":", "=", "|", "--", "--x", "x"] {
        assert_eq!(
            read(&format!("«{name}»")),
            one(Name, &format!("«{name}»"), name)
        );
    }
    for name in [
        "count_0", "a__b", "_+_", "0x1f", "0b", "0b6a", "1_000", "1_",
    ] {
        let escaped = format!("«{name}»");
        assert_eq!(read(&escaped), one(Name, &escaped, name));
    }
    // an escape may touch a hole: it is one atom of an operator's name
    assert_eq!(read("◌_+_◌"), one(Name, "◌_+_◌", "◌_+_◌"));
    assert_eq!(read("◌«+»◌"), one(Name, "◌«+»◌", "◌+◌"));
    assert_eq!(read("◌«in»◌"), one(Name, "◌«in»◌", "◌in◌"));
    assert_eq!(read("a_◌_b"), one(Name, "a_◌_b", "a_◌_b"));
    assert_eq!(
        read("if◌«then»◌else◌"),
        one(Name, "if◌«then»◌else◌", "if◌then◌else◌")
    );
    assert_eq!(read("M.◌_+_◌"), one(QName, "M.◌_+_◌", "M.◌_+_◌"));
    assert_eq!(read("M.a_b.f"), one(QName, "M.a_b.f", "M.a_b.f"));
    // a segment of a qualified name, first, middle or last; a projection's field
    assert_eq!(read("M.«in».f"), one(QName, "M.«in».f", "M.in.f"));
    assert_eq!(read("«in».f"), one(QName, "«in».f", "in.f"));
    assert_eq!(read("M.«--»"), one(QName, "M.«--»", "M.--"));
    assert_eq!(
        read("r .«in»"),
        vec![
            (Name, "r".to_string(), "r".to_string()),
            (ProjName, ".«in»".to_string(), ".in".to_string())
        ]
    );
    // among other tokens, each keeps its own text; brackets and a binder's dot may touch it
    assert_eq!(
        read("λ «in». («in» x)")
            .into_iter()
            .map(|t| t.2)
            .collect::<Vec<_>>(),
        ["λ", "in", ".", "(", "in", "x", ")"]
    );
    // the layout pass carries the table along
    let src = "abbrev f : ℕ\nf = «in»\n";
    let laid = crate::layout::layout(src, lex(src).unwrap()).unwrap();
    let names: Vec<&str> = (0..laid.len())
        .map(|k| crate::token::TokIx(k as u32))
        .filter(|&t| laid.kind(t) == Name)
        .map(|t| laid.text(src, t))
        .collect();
    assert_eq!(names, ["f", "ℕ", "f", "in"]);
    // in a hole, whose `!}` may touch it as it may touch a run
    assert_eq!(
        read("{! «in»!}")
            .into_iter()
            .map(|t| t.2)
            .collect::<Vec<_>>(),
        ["{!", "in", "!}"]
    );
    // in a comment the two characters are text like any other
    assert_eq!(kinds("x -- «forall» » «\n{- » -} y").len(), 2);
}

/// A syntax error's note on the nearest name with a part that is no name passes over a name written
/// escaped, which is not held to that rule, and over the name of a syntax behind a word.
#[test]
fn the_note_on_a_bad_part_passes_over_an_escaped_name() {
    let note = |src: &str| {
        let toks = lex(src).unwrap();
        crate::token::bad_part_near(src, &toks.toks, toks.len())
            .map(|(at, name)| crate::token::bad_part_note_of(at, name))
            .map(|note| crate::message::antt_syntax::parts(note.as_slice()))
    };
    assert!(note("a◌in◌b x").is_some_and(|n| n.contains("the part `in`")));
    assert_eq!(note("a_in_b x"), None);
    assert_eq!(note("«λ_» x"), None);
    assert_eq!(note("from M use syntax sum [◌], syntax q{◌}\n\nx"), None);
}

/// What is no escape: each is an error at the place that is wrong.
#[test]
fn what_an_escape_may_not_be() {
    for (src, says) in [
        ("«»", "with no name in it"),
        ("«_»", "`_` is no name"),
        ("«?b»", "no name begins with `?`"),
        ("«?»", "no name begins with `?`"),
        ("«a b»", "a space cannot stand in an escaped name"),
        ("«a", "is not closed by a `»` on its line"),
        ("«a\n»", "is not closed by a `»` on its line"),
        ("«a.b»", "`.` cannot stand in an escaped name"),
        ("«a(b)»", "`(` cannot stand in an escaped name"),
        ("«a,»", "`,` cannot stand in an escaped name"),
        ("««a»»", "`«` cannot stand in an escaped name"),
        ("«deriving»", "`deriving` is no name, escaped or not"),
        ("M.«deriving».g", "`deriving` is no name, escaped or not"),
        ("«@3»", "`@` cannot stand in an escaped name"),
        ("a»", "with no `«` before it"),
        ("»", "with no `«` before it"),
        ("«a»b", "or a space after it"),
        ("«a»«b»", "or a space after it"),
        ("a«b»", "or a space before it"),
        ("M.a«b»", "or a space before it"),
        ("M.«a»b", "or a space after it"),
        ("◌«a»b", "or a space after it"),
        ("a◌b«c»", "or a space before it"),
    ] {
        let e = lex_err(src);
        assert!(e.contains(says), "{src}: {e}");
    }
    // a character no text may hold is refused as itself
    assert!(lex_err("«a\u{200b}»").contains("U+200B"));
}

#[test]
fn numerals_holes_placeholder() {
    use TokKind::*;
    assert_eq!(
        kinds("0 42 ? ?goal _ {! x !} {!x!} {!!}"),
        vec![
            (Numeral(0), "0"),
            (Numeral(42), "42"),
            (Hole, "?"),
            (NamedHole, "?goal"),
            (Rw(self::Rw::Underscore), "_"),
            (HoleOpen, "{!"),
            (Name, "x"),
            (HoleClose, "!}"),
            (HoleOpen, "{!"),
            (Name, "x"),
            (HoleClose, "!}"),
            (HoleOpen, "{!"),
            (HoleClose, "!}"),
        ]
    );
    // a numeral too large for u32 is still one token, of a kind accepted only as a term
    assert_eq!(kinds("99999999999"), vec![(BigNumeral, "99999999999")]);
    assert!(lex_err("p .99999999999").contains("too large"));
    // `!` is an ordinary name character away from `}`
    assert_eq!(kinds("x! !"), vec![(Name, "x!"), (Name, "!")]);
}

#[test]
fn a_numeral_has_four_bases_and_separators() {
    use TokKind::*;
    assert_eq!(
        kinds("0x1f 0x1F 0o37 0b1_1111 1_000 0x0 007 p .0x1"),
        vec![
            (Numeral(31), "0x1f"),
            (Numeral(31), "0x1F"),
            (Numeral(31), "0o37"),
            (Numeral(31), "0b1_1111"),
            (Numeral(1000), "1_000"),
            (Numeral(0), "0x0"),
            (Numeral(7), "007"),
            (Name, "p"),
            (ProjNum(1), ".0x1"),
        ]
    );
    assert_eq!(
        kinds("0xffff_ffff 0x1_0000_0000"),
        vec![
            (Numeral(u32::MAX), "0xffff_ffff"),
            (BigNumeral, "0x1_0000_0000")
        ]
    );
    assert!(lex_err("p .0x1_0000_0000").contains("too large"));
    // a run with any other character is a name
    assert_eq!(
        kinds("0≤n 3kg 0A 0x≡0 1_+_"),
        vec![
            (Name, "0≤n"),
            (Name, "3kg"),
            (Name, "0A"),
            (Name, "0x≡0"),
            (Name, "1_+_"),
        ]
    );
    for (text, says) in [
        (
            "0X1F",
            "a numeral's prefix is written in lower case: write `0x1F`",
        ),
        (
            "0x",
            "`0x` is read as a numeral in hexadecimal, since it begins `0x`, and it has no digits: add some, as in `0x0`, or, for a name, write `«0x»`",
        ),
        (
            "0b_",
            "`0b_` is read as a numeral in binary, since it begins `0b`, and it has no digits",
        ),
        (
            "0b2",
            "`0b2` is read as a numeral in binary, since it begins `0b`, and `2` is not a digit there: mend it, or, for a name, write `«0b2»`",
        ),
        (
            "0o18",
            "in octal, since it begins `0o`, and `8` is not a digit there",
        ),
        (
            "0xfg",
            "in hexadecimal, since it begins `0x`, and `g` is not a digit there",
        ),
        (
            "1__0",
            "in a numeral each `_` must stand alone between two digits: write `1_0`",
        ),
        ("1_", "write `1`"),
        ("0x_1", "write `0x1`"),
        ("0x1_", "write `0x1`"),
        ("p .0b2", "`2` is not a digit there"),
        ("M.0b", "`0b` is read as a numeral in binary"),
        ("1.0x1", "a numeral after a numeral and a dot"),
        ("p.99999999999", "is too large for a projection"),
        // a prefix in upper case and a second fault: the message names the second, and any spelling that it offers is well formed
        ("0X_1", "write `0x1`"),
        ("0Bit", "`i` is not a digit there"),
        ("0X", "add some, as in `0x0`"),
    ] {
        let said = lex_err(text);
        assert!(said.contains(says), "{text}: {said}");
    }
    assert_eq!(
        crate::token::part_not_a_name("x◌0x1f"),
        Some((4, "0x1f", "a numeral".to_string()))
    );
    assert_eq!(
        crate::token::part_not_a_name("x◌0b"),
        Some((4, "0b", "a malformed numeral".to_string()))
    );
}

/// `b' '` is the byte 32, so a print that has the name `'` behind the name `b'` writes it escaped. Behind a dot a byte is a place.
#[test]
fn no_print_makes_a_byte_of_two_names() {
    let head = "data N : Type 0 where\n  z : N\n\ndata P (n : N) : Type 0 where\n\n";
    for (text, shown) in [
        (
            "g : (b' : N → N) («'» : N) → P (b' «'»)\ng b' «'» = ?\n",
            "P (b' «'»)",
        ),
        (
            "g : (b' : N → N) («'» : record { x : N }) → P (b' «'».x)\ng b' «'» = ?\n",
            "P (b' «'».x)",
        ),
        (
            "g : (b' : record { «'» : N }) → P b'.«'»\ng b' = ?\n",
            "P b'.«'»",
        ),
        (
            "infixl 9 ◌'\n◌' : N → N\nx ' = x\n\ng : (b' : N) → P (b' «'»)\ng b' = ?\n",
            "P (◌' b')",
        ),
    ] {
        let src = format!("{head}{text}");
        let said: Vec<String> = super::with_large_stack(move |stack| {
            let checked = crate::session::check_file(&src, stack);
            let goals = checked.decls.iter().flat_map(|d| &d.goals);
            goals.map(crate::report::goal_type_text).collect()
        });
        assert!(said.len() == 1 && said[0].starts_with(shown), "{said:?}");
    }
    assert_eq!(
        lex("(p).b'0'").map(|t| t.toks[3].kind).ok(),
        Some(TokKind::ProjNum(48))
    );
}

/// antt's printers tell variables of one name apart by a mark at the end: `x x' x'' x3`.
#[test]
fn a_name_with_a_printers_mark_is_still_a_name() {
    let is_name =
        |run: &str| lex(run).is_ok_and(|t| t.toks.len() == 2 && t.toks[0].kind == TokKind::Name);
    assert!(is_name("0a") && !is_name("0x") && !is_name("0b1") && !is_name("1_"));
    // every run of up to four of these characters
    let alphabet = ["0", "1", "a", "b", "x", "o", "X", "_", "'"];
    let mut longest: Vec<String> = vec![String::new()];
    for _ in 0..4 {
        longest = (longest.iter())
            .flat_map(|run| alphabet.map(|c| format!("{run}{c}")))
            .collect();
        for run in longest.iter().filter(|run| is_name(run)) {
            for mark in [1, 2, 3, 10] {
                let marked = antt_text::print::Names::suffixed(run, mark);
                // (`b'0` with a prime is spelled as a byte is, so it is written `«b'0'»` to stay a name)
                let written = crate::names::written(&marked);
                assert!(is_name(&written), "{run}: {marked}");
                // (and it reads back as itself, not as the spelling of another name)
                let itself = |name: &str| crate::names::spelled(name) == name;
                assert!(!itself(run) || itself(&marked), "{run}: {marked}");
            }
        }
    }
    // four nested binders all named `0a`, as the error on `g` prints them; `h` is written in that printed form and must check
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

g : Id (ℕ → ℕ → ℕ → ℕ → ℕ) (λ 0a. λ 0a. λ 0a. λ 0a. 0a) (λ a b c d. a)
g = refl

h : ℕ → ℕ → ℕ → ℕ → ℕ
h = λ 0a 0a' 0a'' 0a3. 0a3
";
    let said: Vec<String> = super::with_large_stack(move |stack| {
        let checked = crate::session::check_file(src, stack);
        let errors = checked.decls.iter().flat_map(|d| &d.errors);
        errors.map(|e| e.message.finding()).collect()
    });
    assert!(
        said.len() == 1 && said[0].contains("lands at index `λ 0a 0a' 0a'' 0a3. 0a3`"),
        "{said:?}"
    );
}

#[test]
fn a_numerals_decimal_digits() {
    let decimal = |written: &str| {
        let read = crate::token::Numeral::read(written).unwrap().unwrap();
        read.decimal().into_owned()
    };
    for (written, digits) in [
        ("1_000", "1000"),
        ("0x0", "0"),
        ("b'a'", "97"),
        ("b'\\0'", "0"),
        ("0b0000_0000_0", "0"),
        ("0x9e37_79b1_85eb_ca87", "11400714785074694791"),
        // powers of ten, where a group of nine decimal digits is all zeros
        ("0x3b9aca00", "1000000000"),
        ("0xde0b6b3a7640000", "1000000000000000000"),
        (
            "0o635456171177204003635000000000",
            "1000000000000000000000000000",
        ),
        (
            "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            "115792089237316195423570985008687907853269984665640564039457584007913129639935",
        ),
    ] {
        assert_eq!(decimal(written), digits, "{written}");
    }
    // against Rust's own reading, at every length that fits 128 bits
    for (prefix, base, longest) in [("0x", 16, 32), ("0o", 8, 42), ("0b", 2, 128)] {
        let mut seed = 1u64;
        for length in 1..=longest {
            let digits: String = (0..length)
                .map(|_| {
                    seed = seed
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    char::from_digit((seed >> 33) as u32 % base, base).unwrap()
                })
                .collect();
            let number = u128::from_str_radix(&digits, base).unwrap();
            assert_eq!(decimal(&format!("{prefix}{digits}")), number.to_string());
        }
    }
}

#[test]
fn the_four_dots() {
    use TokKind::*;
    assert_eq!(
        kinds("M.N.f Data.Nat.◌+◌"),
        vec![(QName, "M.N.f"), (QName, "Data.Nat.◌+◌")]
    );
    assert_eq!(
        kinds("r .f p .0 (.g"),
        vec![
            (Name, "r"),
            (ProjName, ".f"),
            (Name, "p"),
            (ProjNum(0), ".0"),
            (LParen, "("),
            (ProjName, ".g")
        ]
    );
    assert_eq!(
        kinds("λ x y. t  (i. A)  ∀ i. φ  λ x . t"),
        vec![
            (Rw(self::Rw::Lambda), "λ"),
            (Name, "x"),
            (Name, "y"),
            (Dot, "."),
            (Name, "t"),
            (LParen, "("),
            (Name, "i"),
            (Dot, "."),
            (Name, "A"),
            (RParen, ")"),
            (Name, "∀"),
            (Name, "i"),
            (Dot, "."),
            (Name, "φ"),
            (Rw(self::Rw::Lambda), "λ"),
            (Name, "x"),
            (Dot, "."),
            (Name, "t"),
        ]
    );
    // a dot at end of file is a binder dot (followed by nothing)
    assert_eq!(kinds("x."), vec![(Name, "x"), (Dot, ".")]);
    // errors, each naming the legal shapes
    assert!(lex_err("(x.)").contains("qualified name"));
    // (a dot right after `)` projects, and so does one right after such a projection)
    assert_eq!(
        kinds("(x).g.0.«in»")[3..],
        [(ProjName, ".g"), (ProjNum(0), ".0"), (ProjName, ".«in»")]
    );
    // (what may stand before the dot is the parser's to say, so a host still finds where such a text ends)
    assert_eq!(kinds("{}.g")[2], (ProjName, ".g"));
    // (the number of a positional field may follow a name's dot. A numeral has no fraction)
    assert_eq!(kinds("x.0"), vec![(QName, "x.0")]);
    assert_eq!(kinds("x.1.f"), vec![(QName, "x.1.f")]);
    assert!(lex_err("1.5").contains("no fractional part"));
    assert!(lex_err("λ x.--c").contains("begins a comment"));
    // reserved words are fine as segments: generated names are spelled that way
    assert_eq!(kinds("f.where.g"), vec![(QName, "f.where.g")]);
    assert!(lex_err("(.)").contains("none of those"));
    // …while a lone dot with a space after it is lexically a binder dot, for the parser to reject
    assert_eq!(
        kinds("( . )"),
        vec![(LParen, "("), (Dot, "."), (RParen, ")")]
    );
}

#[test]
fn comments_and_trivia() {
    use TokKind::*;
    let src = "-- header\n\n\nf -- trailing\n  {- block {- nested -} -} x --not-a-name\ny";
    let toks = lex(src).unwrap();
    let real: Vec<_> = toks.toks.iter().filter(|t| t.kind != Eof).collect();
    assert_eq!(
        real.iter().map(|t| t.span.text(src)).collect::<Vec<_>>(),
        vec!["f", "x", "y"]
    );
    // `f`: leading = header comment then a 2-blank-line run; trailing = the same-line comment
    let f = real[0];
    assert_eq!(
        toks.trivia[f.leading.0 as usize..f.leading.1 as usize].len(),
        2
    );
    assert!(
        matches!(toks.trivia[f.leading.0 as usize], Trivium::Comment(s) if s.text(src) == "-- header")
    );
    assert!(matches!(
        toks.trivia[f.leading.0 as usize + 1],
        Trivium::Blank(2)
    ));
    assert!(
        matches!(toks.trivia[f.trailing.0 as usize], Trivium::Comment(s) if s.text(src) == "-- trailing")
    );
    // `x`: the block comment on its line leads it; `--not-a-name` trails it (`--` begins a run)
    let x = real[1];
    assert!(
        matches!(toks.trivia[x.leading.0 as usize], Trivium::Comment(s) if s.text(src) == "{- block {- nested -} -}")
    );
    assert!(
        matches!(toks.trivia[x.trailing.0 as usize], Trivium::Comment(s) if s.text(src) == "--not-a-name")
    );
    assert_eq!((x.line, x.col), (4, 27));
    assert_eq!((real[2].line, real[2].col), (5, 0));
    assert!(lex_err("{- open").contains("unterminated"));
    // `{-` opens a comment even glued to a name; `--` inside a run does not
    assert_eq!(kinds("a{-c-}b"), vec![(Name, "a"), (Name, "b")]);
    // right after an escape it does
    assert_eq!(
        kinds("«a»-- c\nr.«in»-- c"),
        vec![(Name, "«a»"), (QName, "r.«in»")]
    );
}

/// A quoted text is one token, quotes and all. How it is read: `antt_text::quoted`, with its own tests.
#[test]
fn a_quoted_text_is_one_token() {
    use TokKind::*;
    assert_eq!(
        kinds(r#"f "a b" "" "λ(x).{y}" x"y"z"#),
        vec![
            (Name, "f"),
            (Text, r#""a b""#),
            (Text, r#""""#),
            (Text, r#""λ(x).{y}""#),
            // (the quote is a delimiter: it ends a name, and a name may follow it at once)
            (Name, "x"),
            (Text, r#""y""#),
            (Name, "z"),
        ]
    );
    // an escaped quote does not end it, and what stands in it is nobody's syntax
    assert_eq!(kinds(r#""a\"b\\" "[[ ]] «""#).len(), 2);
    // a quote in a comment is a comment's
    assert_eq!(kinds("x -- \"\ny {- \" -} z").len(), 3);
    for (src, words) in [
        ("x = \"abc", "no closing quote on its line"),
        ("x = \"abc\ny\"", "no closing quote on its line"),
        (r#"x = "a\qb""#, "no such escape"),
        (r#"x = "\u{d800}""#, "no Unicode scalar value"),
    ] {
        assert!(lex_err(src).contains(words), "{src}: {}", lex_err(src));
    }
    assert!(lex_err("x = \"a\tb\"").contains("tab character"));
}

/// In a quoted text nothing begins a comment (spec §2.1), and after it a comment does.
#[test]
fn a_comment_does_not_begin_in_a_quoted_text() {
    for src in [
        r#""a -- b""#,
        r#""--""#,
        r#""{-""#,
        r#""a{-b-}c""#,
        r#""(--""#,
        r#""\" -- ""#,
        r#""a--b""#,
        r#""-}""#,
        r#""a -\u{2d} b""#,
    ] {
        assert_eq!(kinds(src), vec![(TokKind::Text, src)]);
        let then = format!("{src} -- \"\n{src} {{- \" -}} x");
        assert_eq!(
            kinds(&then),
            vec![
                (TokKind::Text, src),
                (TokKind::Text, src),
                (TokKind::Name, "x")
            ]
        );
    }
}

#[test]
fn columns_count_code_points() {
    let toks = lex("αβγ δ\n  𝕀 x").unwrap();
    let cols: Vec<_> = toks.toks.iter().map(|t| (t.line, t.col)).collect();
    assert_eq!(cols, vec![(0, 0), (0, 4), (1, 2), (1, 4), (1, 5)]);
}

#[test]
fn refused_characters() {
    assert!(lex_err("f\tx").contains("tab"));
    assert!(lex_err("f\r\nx").contains("carriage return"));
    assert!(lex_err("f\u{200B}x").contains("U+200B"));
    assert!(lex_err("-- sneaky \u{202E} comment").contains("U+202E"));
    // (it ends a name, and the language has no use for it; a mark on a name is what antt prints, and no surface syntax)
    for text in [
        "f @ x",
        "f@x",
        "f @ 1",
        "(f)@1",
        "f n@0",
        "f «n»@0",
        "f 1@1",
        "f _@2",
    ] {
        assert!(lex_err(text).contains("unexpected character `@`"), "{text}");
    }
    for marked in ["f n@1", "f n@12", "f n@10", "f «n»@1"] {
        let said = lex_err(marked);
        let begins = said.find("a name with a mark, `x@1`,").expect(marked);
        // (what to write stands within the message's first 200 bytes: docs/elaborator/s7-report-and-formatter.md §7.2)
        let advice = "just outside what hides it: `let m = p x in …`";
        let ends = said.find(advice).expect(marked) + advice.len();
        assert!(ends - begins <= 200, "{marked}: {}", ends - begins);
    }
    // (the mark 0 is another thing: nothing is hidden)
    for marked in ["f 1@0", "f 12@0", "f _@0"] {
        assert!(
            lex_err(marked).contains("a name with the mark `@0`"),
            "{marked}"
        );
    }
    assert!(lex_err("f\u{00A0}x").contains("U+00A0"));
    assert!(lex_err("-- split\u{2028}here").contains("U+2028"));
    assert!(lex_err("\u{FEFF}f").contains("byte-order mark"));
    // an error's span covers the whole offending character
    let e = lex("ab\u{200B}").unwrap_err();
    assert_eq!((e.span.start, e.span.end), (2, 5));
}

/// One character of each class of `antt-text`'s table, a control character and an odd space, in
/// every kind of place a surface text has: each is an error that names the character, at the
/// character. (`·` marks the place. The classes themselves are tested beside the table.)
#[test]
fn a_forbidden_character_is_refused_wherever_it_stands() {
    let places = [
        "Empty· : Type 0",
        "·Empty : Type 0",
        "Em·pty : Type 0",
        "x : Ty·pe 0",
        "x : Type 0·",
        "x : Type ·0",
        "x = a +· b",
        "x = a -·- b",
        "x = M.·f",
        "x = M·.f",
        "x = p .·0",
        "x = ?·goal",
        "x = {! a · !}",
        "x = {!· !}",
        "x = ( ·)",
        "x :· A",
        "use Data.·Nat",
        "from Data.Nat use ze·ro",
        "-- a · comment",
        "-·- not a comment",
        "x = a -- trailing ·",
        "{- a · comment -}",
        "{- hidden end -·}\nx = a\n-}",
        "{- hidden end -·}\nx = a",
        "{·- not a comment -}",
        "{- {- nested · -} -}",
        "x = a\n·",
        "·",
    ];
    let characters = [
        '\u{1D173}',
        '\u{202E}',
        '\u{FE0F}',
        '\u{2800}',
        '\u{E000}',
        '\u{378}',
        '\u{FFFE}',
        '\u{E0FFF}',
        '\u{627}',
        '\u{1B}',
        '\u{200A}',
    ];
    for place in places {
        for c in characters {
            let src = place.replace('·', &c.to_string());
            let e = match lex(&src) {
                Ok(t) => panic!("{src:?} lexed: {:?}", t.toks),
                Err(e) => e,
            };
            let at = src.find(c).unwrap();
            assert_eq!(
                (e.span.start as usize, e.span.end as usize),
                (at, at + c.len_utf8()),
                "{src:?}: {}",
                e.message.finding()
            );
            let code = format!("U+{:04X}", u32::from(c));
            assert!(
                e.message.finding().contains(&code),
                "{src:?}: {}",
                e.message.finding()
            );
        }
    }
}

/// The keyword list that the Agda translator keeps by hand names every reserved word that is spelled like a name, so that it
/// never emits one as an identifier.
#[test]
fn the_translators_keyword_list_names_every_reserved_word() {
    let translator = include_str!("../../../../tools/agda2antt/src/names.rs");
    for (word, rw) in crate::token::RESERVED {
        if rw.is_wordlike() {
            assert!(
                translator.contains(&format!("\"{word}\"")),
                "tools/agda2antt/src/names.rs RESERVED lacks `{word}`"
            );
        }
    }
}

/// [`antt_text::show::open_brace_needs_a_space_before`] and [`antt_text::show::close_brace_needs_a_space_after`], checked against the lexer. Names that begin
/// with each character (ASCII and some beyond) are written after `{`, `(`, `,` and `;`, in plain text. Names that end with it are written before `}`,
/// `)`, `,` and `;`, in plain text, in a probe and in a comment. Tight and with a space, the tokens are to be the same except where the two functions say
/// otherwise. So if the lexer comes to read one of these pairs as one token, this test fails. At a dot, which is written tight on purpose (`x .f`,
/// `M.f`, `λ x. t`), each such name is to give the token that is meant.
#[test]
fn the_lexer_says_what_a_brace_is_kept_from() {
    use antt_text::show::{close_brace_needs_a_space_after, open_brace_needs_a_space_before};
    // (what a text comes to: its tokens, or that it is refused)
    let tokens = |src: &str| -> Option<Vec<(TokKind, String)>> {
        let toks = lex(src).ok()?;
        let texts = toks
            .toks
            .iter()
            .map(|t| (t.kind, t.span.text(src).to_string()));
        Some(texts.collect())
    };
    let is_a_name = |word: &str| {
        tokens(word).is_some_and(
            |t| matches!(&t[..], [(TokKind::Name, all), (TokKind::Eof, _)] if all == word),
        )
    };
    let characters = || {
        ('!'..='~')
            .chain("λ→ℓ∷¬×≡₁'▢…⟦⟧".chars())
            .filter(|c| crate::token::is_name_char(*c))
    };
    let (mut began, mut ended) = (0, 0);
    let mut at_a_dot = Vec::new();
    for c in characters() {
        // ---- after an opening delimiter, and after a separator
        let name = format!("{c}a");
        if is_a_name(&name) {
            began += 1;
            let (field, item) = (format!(".{name}"), format!("M.{name}"));
            let meant = [
                (
                    format!("x {field}"),
                    vec![(TokKind::Name, "x"), (TokKind::ProjName, &field)],
                ),
                (item.clone(), vec![(TokKind::QName, &item)]),
            ];
            for (text, meant) in &meant {
                let got = tokens(text).unwrap_or_default();
                let got: Vec<(TokKind, &str)> = got.iter().map(|(k, t)| (*k, t.as_str())).collect();
                if got[..got.len().saturating_sub(1)] != meant[..] {
                    at_a_dot.push(text.clone());
                }
            }
            for (open, close) in [
                ("{", " = x}"),
                ("(", ")"),
                ("(x,", ")"),
                ("{x = y;", " = z}"),
            ] {
                let tight = tokens(&format!("f {open}{name}{close}"));
                let spaced = tokens(&format!("f {open} {name}{close}"));
                assert!(spaced.is_some(), "{open} {name}{close}");
                let kept = open == "{" && open_brace_needs_a_space_before(c);
                assert_eq!(tight != spaced, kept, "`{open}` and then `{name}`");
            }
        }
        // ---- before a closing delimiter, and before a separator: in plain text, in a probe, in a comment
        let name = format!("a{c}");
        if is_a_name(&name) {
            ended += 1;
            let binder = format!("λ {name}. x");
            let kinds: Vec<TokKind> = (tokens(&binder).unwrap_or_default().iter())
                .map(|(k, _)| *k)
                .collect();
            if kinds
                != [
                    TokKind::Rw(Rw::Lambda),
                    TokKind::Name,
                    TokKind::Dot,
                    TokKind::Name,
                    TokKind::Eof,
                ]
            {
                at_a_dot.push(binder);
            }
            for close in ["}", ")", ",", ";"] {
                let (before, after) = match close {
                    "}" => ("f {x = ", ""),
                    ")" => ("f (", ""),
                    "," => ("f (", " y)"),
                    _ => ("f {x = ", " y = z}"),
                };
                let written = |gap: &str| format!("{before}{name}{gap}{close}{after}");
                // (in plain text nothing is misread)
                assert_eq!(
                    tokens(&written("")),
                    tokens(&written(" ")),
                    "`{name}` and then `{close}`"
                );
                assert!(
                    tokens(&written("")).is_some(),
                    "`{name}` and then `{close}`"
                );
                let in_a_probe = |gap: &str| tokens(&format!("g {{! {} !}} h", written(gap)));
                let in_a_comment = |gap: &str| tokens(&format!("g {{- {} -}} h", written(gap)));
                let misread =
                    in_a_probe("") != in_a_probe(" ") || in_a_comment("") != in_a_comment(" ");
                let kept = close == "}" && close_brace_needs_a_space_after(c);
                assert_eq!(
                    misread, kept,
                    "`{name}` and then `{close}`, in a probe or a comment"
                );
            }
        }
    }
    assert_eq!(
        at_a_dot, [""; 0],
        "at a dot these are not read as they are meant"
    );
    // (the test has something to bite on: most characters can begin a name and end one)
    assert!(began > 70 && ended > 70, "{began} {ended}");
    // What a name cannot begin with, so that no printer writes it bare: two dashes begin a comment after a space and after a delimiter.
    assert!(!is_a_name("--a") && is_a_name("a--b") && is_a_name("-a"));
    assert_eq!(crate::names::written("--a"), "«--a»");
}

/// [`crate::token::segments`] says of each segment of a dotted name what the lexer says of the same word where it stands alone.
#[test]
fn the_segments_of_a_dotted_name_are_classified_as_words_that_stand_alone() {
    use TokKind::{Name, Numeral, QName};
    // (kind, what it spells, as it stands in the text)
    let of = |src: &str| -> Vec<(TokKind, String, String)> {
        let toks = lex(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
        assert_eq!(toks.toks[0].kind, QName, "{src}");
        crate::token::segments(src, toks.toks[0].span)
            .map(|s| (s.kind, s.text.to_string(), s.span.text(src).to_string()))
            .collect()
    };
    let seg = |kind, text: &str, written: &str| (kind, text.to_string(), written.to_string());
    assert_eq!(
        of("package.lib.«in».0"),
        [
            seg(TokKind::Rw(Rw::Package), "package", "package"),
            seg(Name, "lib", "lib"),
            seg(Name, "in", "«in»"),
            seg(Numeral(0), "0", "0"),
        ]
    );
    // the escape makes the difference, as it does for a word that stands alone
    assert_eq!(
        of("«package».x"),
        [seg(Name, "package", "«package»"), seg(Name, "x", "x")]
    );
    assert_eq!(
        of("f.where.g"),
        [
            seg(Name, "f", "f"),
            seg(TokKind::Rw(Rw::Where), "where", "where"),
            seg(Name, "g", "g"),
        ]
    );
    // one classifier: behind a dot each word is what it is alone
    for word in [
        "package",
        "«package»",
        "in",
        "«in»",
        "Type",
        "x",
        "◌+◌",
        "[]",
        "0",
        "1_000",
        "0x1f",
        "?",
        "?x",
        "λ",
        "=",
    ] {
        let alone = kinds(word)[0].0;
        assert_eq!(of(&format!("a.{word}"))[1].0, alone, "{word}");
        assert_eq!(of(&format!("{word}.a"))[0].0, alone, "{word}");
    }
    // by itself the word is a reserved word like any other, and escaped a name
    assert_eq!(kinds("package"), [(TokKind::Rw(Rw::Package), "package")]);
    assert_eq!(kinds("«package»"), [(Name, "«package»")]);
    assert_eq!(
        kinds("r .package"),
        [(Name, "r"), (TokKind::ProjName, ".package")]
    );
}

#[test]
fn places_and_parts_alternate() {
    for written in ["◌", "◌◌", "a◌◌b", "a◌◌«b»", "M.◌", "r .◌"] {
        let said = lex_err(written);
        assert!(said.contains("is no operator's name"), "{written}: {said}");
    }
    assert!(lex_err("«a◌b»").contains("cannot stand in an escaped name"));
}

/// The lexer's tables give the same answers as the rules they were built from.
#[test]
fn the_tables_of_characters_and_words_follow_their_rules() {
    use antt_text::lexer::is_forbidden;
    for c in '\0'..='\u{7F}' {
        let drawn = !(c.is_control() || c.is_whitespace());
        assert_eq!(is_forbidden(c), !drawn && c != ' ' && c != '\n', "{c:?}");
        let in_a_name = drawn && !"(){}.;,@\"".contains(c);
        assert_eq!(crate::token::is_name_char(c), in_a_name, "{c:?}");
    }
    for (word, reserved) in crate::token::RESERVED {
        assert_eq!(Rw::lookup(word), Some(*reserved));
        assert_eq!(Rw::lookup(&format!("{word}'")), None);
    }
    assert_eq!(Rw::lookup(""), None);
}
