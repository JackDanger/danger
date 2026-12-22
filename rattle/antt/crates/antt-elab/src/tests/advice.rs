// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An error's advice stands apart from what it found: `message.finding()` says
//! what was found, `advice` what to write instead, and `words` is the two as antt's own front ends
//! print them.

use crate::elab::error::{ElabError, ElabErrorKind as EK};
use crate::session::check_file;
use crate::span::Span;

#[test]
fn the_words_are_the_message_and_then_the_advice() {
    let found = ElabError::new(
        EK::CannotInfer,
        Span::default(),
        "a tuple needs a type here",
    );
    assert_eq!(found.advice(), None);
    assert_eq!(found.words(), "a tuple needs a type here");
    let advised = found.advise("use a typed `let`");
    assert_eq!(advised.message.finding(), "a tuple needs a type here");
    assert_eq!(advised.advice().as_deref(), Some("use a typed `let`"));
    assert_eq!(
        advised.words(),
        "a tuple needs a type here; use a typed `let`"
    );
    assert_eq!(
        advised.render("t"),
        "1:1: CannotInfer: a tuple needs a type here; use a typed `let`"
    );
    assert_eq!(
        advised.advise("or annotate it").advice().as_deref(),
        Some("use a typed `let`; or annotate it")
    );
}

#[test]
fn an_aside_stands_last_and_once() {
    let found = ElabError::new(
        EK::CannotInfer,
        Span::default(),
        "a tuple needs a type here",
    );
    let mut plain = found.clone();
    plain.message.add_aside("(an aside)");
    plain.message.add_aside("(an aside)");
    assert_eq!(plain.words(), "a tuple needs a type here\n(an aside)");
    assert_eq!(plain.advice(), None);
    // (advised afterward, it still has the aside once)
    let mut later = plain.advise("use a typed `let`");
    later.message.add_aside("(an aside)");
    assert_eq!(
        later.words(),
        "a tuple needs a type here\n(an aside); use a typed `let`"
    );
    let mut advised = found.advise("use a typed `let`");
    advised.message.add_aside("(an aside)");
    advised.message.add_aside("(an aside)");
    assert_eq!(advised.message.finding(), "a tuple needs a type here");
    assert_eq!(
        advised.words(),
        "a tuple needs a type here; use a typed `let`\n(an aside)"
    );
}

#[test]
fn a_term_that_needs_a_type_advises_apart_from_saying_so() {
    const SRC: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data One : Type 0 where
  mk : One

data Two : Type 0 where
  mk : Two

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev endpoint : ℕ
endpoint = let k = 0 in zero

abbrev numeral : ℕ
numeral = let k = 2 in zero

abbrev lambda : ℕ
lambda = let k = λ x. x in zero

abbrev tuple : ℕ
tuple = let k = (zero , zero) in zero

abbrev match : ℕ
match = let k = elim [ zero ↦ zero | suc n ↦ zero ] in zero

abbrev system : ℕ
system = let k = [ ] in zero

abbrev glued : ℕ
glued = let k = vin 0 zero zero in zero

abbrev form : (n m : ℕ) → n ≡ m → m ≡ m
form n m e = let q = rw e refl in q

abbrev constructor : ℕ
constructor = let k = mk in zero
";
    let said = super::with_large_stack(move |_| {
        (check_file(SRC, antt_terms::StackBudget::UNLIMITED)
            .decls
            .iter())
        .filter_map(|d| Some((d.name.clone(), d.errors.first()?.clone())))
        .collect::<Vec<_>>()
    });
    // each refused declaration, with the remedy that its advice names
    let expected = [
        ("endpoint", "a typed `let`"),
        ("numeral", "a typed `let`"),
        ("lambda", "a typed `let`"),
        ("tuple", "a typed `let`"),
        ("match", "a typed `let`"),
        ("system", "a typed `let`"),
        ("glued", "a signature"),
        ("form", "a typed `let x : T"),
        ("constructor", "a typed `let`"),
    ];
    assert_eq!(
        said.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        expected.map(|(n, _)| n),
        "{said:?}"
    );
    for ((name, e), (_, remedy)) in said.iter().zip(expected) {
        assert_eq!(e.kind, EK::CannotInfer, "{name}: {e:?}");
        let advice = e.advice().unwrap_or_default();
        assert!(advice.contains(remedy), "{name}: {e:?}");
        assert!(!e.message.finding().contains(remedy), "{name}: {e:?}");
        assert_eq!(
            e.words(),
            format!("{}; {advice}", e.message.finding()),
            "{name}"
        );
    }
}

#[test]
fn the_clause_compiler_advises_apart_from_saying_what_it_found() {
    const SRC: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

data IsZ : ℕ → Type 0 where
  isz : IsZ zero

abbrev stuck : (n : ℕ) → IsZ (n + zero) → ℕ
stuck n z = elim z [ isz ↦ λ e₁ e₂. suc n ]

abbrev bare : ℕ
bare = elim [ zero ↦ zero | suc n ↦ zero ]

abbrev named : ℕ → ℕ
named zero = zero
named (suc (n → h)) = h
";
    let said = super::with_large_stack(move |_| {
        (check_file(SRC, antt_terms::StackBudget::UNLIMITED)
            .decls
            .iter())
        .filter_map(|d| Some((d.name.clone(), d.errors.first()?.clone())))
        .collect::<Vec<_>>()
    });
    // each refused declaration, with the first words of its advice
    let expected = [
        ("stuck", "write a function by clauses"),
        ("bare", "to match on a value `e`, write `elim e [ … ]`"),
        ("named", "write the field's pattern alone"),
    ];
    assert_eq!(
        said.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        expected.map(|(n, _)| n),
        "{said:?}"
    );
    for ((name, e), (_, remedy)) in said.iter().zip(expected) {
        let advice = e.advice().unwrap_or_default();
        assert!(advice.starts_with(remedy), "{name}: {e:?}");
        assert!(!e.message.finding().contains(remedy), "{name}: {e:?}");
        assert_eq!(
            e.words(),
            format!("{}; {advice}", e.message.finding()),
            "{name}"
        );
    }
}

/// What was found can be had without the advice, as a message and in lines ([`crate::message::Message::without_the_advice`]). All else that the message holds stays: the hints among
/// what was found, which limits it speaks of raising, a host's handle.
#[test]
fn what_was_found_is_had_without_the_advice() {
    use crate::message::{Part, RunLimit};
    let mut found = ElabError::new(
        EK::CannotInfer,
        Span::default(),
        "a tuple needs a type here",
    );
    found
        .message
        .append(Part::ToDo(" (note: give it one)".into()));
    found.message.speaks_of_raising(RunLimit::Steps);
    found.message.of_the_hosts(crate::span::Handle(5));
    // a message that advises nothing is what it was
    assert_eq!(found.message.without_the_advice(), found.message);
    for advised in [
        found.clone().advise("use a typed `let`"),
        found.clone().advise_perhaps("use a typed `let`"),
        found
            .clone()
            .advise("use a typed `let`")
            .advise("or annotate it"),
    ] {
        assert_ne!(advised.message, found.message);
        let left = advised.message.without_the_advice();
        assert_eq!(left, found.message);
        assert_eq!(
            (
                left.advice(),
                left.hosts(),
                left.raising().collect::<Vec<_>>()
            ),
            (None, Some(crate::span::Handle(5)), vec![RunLimit::Steps])
        );
        assert_eq!(
            left.to_string(),
            "a tuple needs a type here (note: give it one)"
        );
        assert_eq!(
            advised.lines_of_what_was_found(0, &|_| None),
            found.lines(0)
        );
    }
}

/// An aside that was put after the advice is no advice. It stays, after what was found: where it stands in a message that advises nothing.
#[test]
fn an_aside_stays_where_the_advice_goes() {
    let found = ElabError::new(
        EK::CannotInfer,
        Span::default(),
        "a tuple needs a type here",
    );
    let mut unadvised = found.clone();
    unadvised.message.add_aside("(an aside)");
    let mut advised = found.clone().advise("use a typed `let`");
    advised.message.add_aside("(an aside)");
    assert_eq!(
        advised.advice().as_deref(),
        Some("use a typed `let`\n(an aside)")
    );
    assert_eq!(advised.message.without_the_advice(), unadvised.message);
    // (advised after the aside was put: the aside stands in what was found already)
    let later = unadvised.clone().advise("use a typed `let`");
    assert_eq!(later.message.without_the_advice(), unadvised.message);
    // (advised again after the aside: that goes too)
    let again = advised.clone().advise("or annotate it");
    assert_eq!(again.message.without_the_advice(), unadvised.message);
    assert_eq!(
        advised.lines_of_what_was_found(0, &|_| None),
        ["a tuple needs a type here", "  (an aside)"]
    );
}

/// In lines that are too long for one, where the advice would lead: what was found is laid out as a message is that never had the advice, in the caller's own spelling.
#[test]
fn what_was_found_is_laid_out_in_the_callers_spelling() {
    use crate::message::{Part, Place};
    let src = "ab";
    let place = Place::new(src, &crate::span::LineMap::new(src), Span::new(1, 2));
    let (long, other) = ("a".repeat(120), "b".repeat(120));
    let found = ElabError::new(
        EK::TypeMismatch,
        Span::default(),
        crate::m![
            format!("the term `{long}` at "),
            place,
            format!(" has not the type `{other}`")
        ],
    );
    let advised = found.clone().advise("write `c`");
    let theirs = |part: &Part| matches!(part, Part::Place(_)).then(|| "THEIR PLACE".to_string());
    let lines = advised.lines_of_what_was_found(0, &theirs);
    assert_eq!(lines, found.lines_spelling(0, &theirs));
    assert!(
        lines.len() > 1 && lines.concat().contains("at THEIR PLACE has not"),
        "{lines:?}"
    );
    // (the control: with the advice, that leads)
    assert_eq!(advised.lines_spelling(0, &theirs)[0], "write `c`");
    assert!(!lines.concat().contains("write `c`"), "{lines:?}");
}

/// What it is for: `search` gives its standing paragraph as advice, the same for every call of one form. So a front end tells what was found at each call, and the paragraph once.
#[test]
fn the_standing_paragraph_of_search_can_be_told_once() {
    const SRC: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

one : (P : ℕ → Type 0) (n : ℕ) → P n
one P n = search

two : (P : ℕ → Type 0) (m n : ℕ) → P (suc m)
two P m n = search
";
    let said = super::with_large_stack(move |_| {
        (check_file(SRC, antt_terms::StackBudget::UNLIMITED)
            .decls
            .iter())
        .filter_map(|d| Some((d.name.clone(), d.errors.first()?.clone())))
        .collect::<Vec<_>>()
    });
    let [(_, one), (_, two)] = &said[..] else {
        panic!("{said:?}")
    };
    assert_eq!(
        (&one.kind, &two.kind),
        (&EK::NoProofFound, &EK::NoProofFound)
    );
    assert!(one.message.advice().is_some() && one.message.advice() == two.message.advice());
    assert_ne!(one.message.found(), two.message.found());
    let paragraph = "what is tried: ";
    for e in [one, two] {
        let (whole, found) = (
            e.lines(0).concat(),
            e.lines_of_what_was_found(0, &|_| None).concat(),
        );
        assert!(
            whole.contains(paragraph) && !found.contains(paragraph),
            "{whole}"
        );
        assert!(found.starts_with("`search`: no proof of `P "), "{found}");
    }
}
