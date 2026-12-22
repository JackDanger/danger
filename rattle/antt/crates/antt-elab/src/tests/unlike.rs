// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one pair in which the normal forms of a refusal's two sides differ (`session/words/unlike.rs`).

use crate::elab::error::{ElabError, Related};
use crate::message::Part;

/// `plus` and `times` are abstract, so a call of either is stuck. `Wide k` unfolds to 512 copies of `P zero` and then `P k`: over 4,096 bytes in
/// which `k` comes last.
const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

times : ℕ → ℕ → ℕ
times zero m = zero
times (suc n) m = plus m (times n m)

data P : ℕ → Type 0 where
  mk : (n : ℕ) → P n

abbrev D0 : Type 0
D0 = P zero × P zero

abbrev D1 : Type 0
D1 = D0 × D0

abbrev D2 : Type 0
D2 = D1 × D1

abbrev D3 : Type 0
D3 = D2 × D2

abbrev D4 : Type 0
D4 = D3 × D3

abbrev D5 : Type 0
D5 = D4 × D4

abbrev D6 : Type 0
D6 = D5 × D5

abbrev D7 : Type 0
D7 = D6 × D6

abbrev D8 : Type 0
D8 = D7 × D7

abbrev Wide : ℕ → Type 0
Wide k = D8 × P k

abbrev Twice : ℕ → Type 0
Twice k = Wide k × Wide k

abbrev Both : ℕ → ℕ → Type 0
Both j k = Wide j × Wide k

data Q : (ℕ → ℕ) → Type 0 where
  mq : (f : ℕ → ℕ) → Q f

abbrev WQ : (ℕ → ℕ) → ℕ → Type 0
WQ f k = Q f × Wide k

data R : (ℕ × ℕ) → Type 0 where
  mr : (p : ℕ × ℕ) → R p

abbrev WR : (ℕ × ℕ) → ℕ → Type 0
WR p k = R p × Wide k
";

/// The first error of `name` in `HEAD` followed by `text`.
fn refusal(text: &str, name: &str) -> ElabError {
    let (src, name) = (format!("{HEAD}\n{text}"), name.to_string());
    super::with_large_stack(move |_| {
        let checked = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (checked.decls.iter().find(|d| d.name == name)).expect("declared");
        d.errors.first().expect("refused").clone()
    })
}

/// A pair as an error holds it: its two halves with their labels, and at how many places.
type Held = ([(String, String); 2], u32);

/// The pair that `e` holds as data.
fn pair(e: &ElabError) -> Option<Held> {
    e.related.iter().find_map(|r| match r {
        Related::Unlike { sides, places } => {
            let [one, other] = &**sides;
            let half = |(is, term): &(String, Part)| (is.clone(), term.print().into_text());
            Some(([half(one), half(other)], *places))
        }
        _ => None,
    })
}

/// The same pair as the message's last addition holds it ([`crate::matter::Added::WhatTheyCompute`]): its two halves as they are spelled, the expected side's first, and at how many
/// places. The message is then all data.
fn pair_added(e: &ElabError) -> Option<((String, String), usize)> {
    use crate::matter::{Added, Compared, SideIs, Told};
    let Some(Added::WhatTheyCompute {
        compared: Compared::Types,
        one,
        other,
        told: Told::TheOnePair { places },
    }) = e.message.added().last()
    else {
        return None;
    };
    assert_eq!((&one.is, &other.is), (&SideIs::Expected, &SideIs::Found));
    assert_eq!(e.message.since(), crate::message::Since::Whole);
    let spelled = |term: &crate::matter::ShownTerm| {
        crate::message::antt_syntax::part(&term.part()).to_string()
    };
    Some(((spelled(&one.term), spelled(&other.term)), *places))
}

fn labeled(expected: &str, found: &str) -> [(String, String); 2] {
    [("expected", expected), ("found", found)].map(|(is, t)| (is.to_string(), t.to_string()))
}

/// What the refusal said where the two normal forms are alike for 4,096 bytes, and still says where there is no one pair.
const ALIKE_SO_FAR: &str =
    "computed as far as they go, the first 4096 bytes of the two types are identical: ";

/// The two normal forms are alike for more than 4,096 bytes, and differ in one pair.
#[test]
fn a_place_past_the_end_of_the_printed_text_is_shown() {
    let e = refusal(
        "w : (n : ℕ) → Wide n → Wide (plus n zero)\nw n x = x\n",
        "w",
    );
    let said = e.words();
    assert!(
        said.starts_with("computed as far as they go, the two types differ only where one has `plus n 0` (expected) and the other has `n` (found): expected type `Wide (plus n 0)`, but this has type `Wide n`"),
        "{said}"
    );
    assert_eq!(pair(&e), Some((labeled("plus n 0", "n"), 1)));
    let halves = ("plus n 0".to_string(), "n".to_string());
    assert_eq!(pair_added(&e), Some((halves, 1)));
    // (the two halves are terms, which a front end spells in its own syntax; the words around them hold no syntax)
    let [
        Part::Words(_),
        Part::Term(_),
        Part::Words(_),
        Part::Term(_),
        Part::Words(_),
        Part::Words(end),
        ..,
    ] = e.message.found()
    else {
        panic!("{:?}", e.message.found().iter().take(7).collect::<Vec<_>>())
    };
    assert_eq!(&**end, ": ");
    // (and the summary is still the refusal's own sentence)
    assert!(crate::report::summary(&said).starts_with("expected type `Wide (plus n 0)`"));
}

/// The refusal of a comparison that waits for `k`: `found`, a type over `n`, against `F k n`, which then computes to `expected`.
fn waited(found: &str, expected: &str) -> ElabError {
    let text = format!(
        "abbrev F : ℕ → ℕ → Type 0\nF zero n = {expected}\nF (suc k) n = ℕ\n\nabbrev G : ℕ → Type 0\nG n = D8 × P (suc n) × ℕ\n\n\
         late : (n k : ℕ) → F k n → P k → ℕ\nlate n k x p = zero\n\nw : (n : ℕ) → ({found}) → ℕ\nw n x = late n _ x (mk zero)\n"
    );
    refusal(&text, "w")
}

/// Two sides that differ in two ways past what a message quotes are printed further. Of one that is written out, the part that has waited is told.
#[test]
fn the_sides_of_a_comparison_that_waited_are_read_further() {
    let written_out = (0..9).fold("P zero".to_string(), |d, _| format!("({d} × {d})"));
    let (one, other) = ("`P (suc n) × ℕ`", "`P n × P 0`");
    let e = waited("G n", "D8 × P n × P zero");
    assert_eq!(pair(&e), None, "PREMISE");
    let told = format!(
        "computed as far as they go, the two sides differ only where one has {other} (left) and the other has {one} (right): `"
    );
    assert!(e.words().contains(&told), "{}", e.words());
    let e = waited(
        &format!("{written_out} × P (suc n) × ℕ"),
        "D8 × P n × P zero",
    );
    assert!(
        e.words().starts_with("`P n` ≟ `P (suc n)`"),
        "{}",
        e.words()
    );
}

/// Two names of one bound variable differ in length, so the two prints are cut at unlike places. A cut is no difference.
#[test]
fn a_cut_behind_a_longer_name_is_no_difference() {
    let past_the_last_cut =
        "(D8 × D8 × D8 × D8) × (D8 × D8 × D8 × D8) × (D8 × D8 × D8 × D8) × (D8 × D8 × D8 × D8)";
    let e = waited(
        &format!("((y : ℕ) → P y) × ({past_the_last_cut}) × P (suc n) × ℕ"),
        &format!("((a-longer-name : ℕ) → P a-longer-name) × ({past_the_last_cut}) × P n × P zero"),
    );
    let said = e.words();
    assert!(
        said.contains("computed as far as they go, the first 65536 bytes of the two sides are identical apart from the names of bound variables"),
        "{said}"
    );
}

/// One pair at several places is said once, with how often.
#[test]
fn one_pair_at_two_places_is_one_pair() {
    let e = refusal(
        "t : (n : ℕ) → Twice n → Twice (plus n zero)\nt n x = x\n",
        "t",
    );
    assert!(
        (e.words()).starts_with("computed as far as they go, the two types differ only where one has `plus n 0` (expected) and the other has `n` (found), in 2 places: "),
        "{}",
        e.words()
    );
    assert_eq!(pair(&e), Some((labeled("plus n 0", "n"), 2)));
    let halves = ("plus n 0".to_string(), "n".to_string());
    assert_eq!(pair_added(&e), Some((halves, 2)));
}

/// Two sides that look unlike in two ways have no one pair: either might be the harmless one. Nothing is pointed at, in words or in data.
#[test]
fn two_different_pairs_are_not_told() {
    let e = refusal(
        "b : (n : ℕ) → Both n n → Both (plus n zero) (times n zero)\nb n x = x\n",
        "b",
    );
    assert!(e.words().starts_with(ALIKE_SO_FAR), "{}", e.words());
    assert_eq!(pair(&e), None);
}

/// antt holds a function equal to its η-expansion, and the walk does not know that. With a real difference after it, such a place makes two ways
/// of looking unlike, so nothing is pointed at. The tuple of a pair's projections is printed as the pair if the other side has the pair there, so the real difference is told.
#[test]
fn a_harmless_difference_is_never_pointed_at() {
    let ef = "ef : (g : ℕ → ℕ) (n : ℕ) → WQ g n → WQ (λ x. g x) (plus n zero)\nef g n x = x\n";
    let e = refusal(ef, "ef");
    assert_eq!(pair(&e), None, "{}", e.words());
    assert!(!e.words().contains("differ only where"), "{}", e.words());
    let er = "er : (p : ℕ × ℕ) (n : ℕ) → WR p n → WR (p.0 , p.1) (plus n zero)\ner p n x = x\n";
    let e = refusal(er, "er");
    assert_eq!(pair(&e), Some((labeled("plus n 0", "n"), 1)));
    // (alone, such a place is no difference, and the text is accepted)
    let src =
        format!("{HEAD}\nok : (g : ℕ → ℕ) (n : ℕ) → WQ g n → WQ (λ x. g x) n\nok g n x = x\n");
    super::with_large_stack(move |_| {
        let checked = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (checked.decls.iter().find(|d| d.name == "ok")).expect("declared");
        assert!(d.errors.is_empty(), "{:?}", d.errors);
    });
}

/// An abstract definition stays folded in the normal forms, as it was where the two sides were compared: `wrap x` is `same x` inside, and
/// `wrap` is not `same` here.
#[test]
fn what_is_abstract_at_the_refusal_is_abstract_in_the_pair() {
    let e = refusal(
        "same : ℕ → ℕ\nsame x = x\n\nwrap : ℕ → ℕ\nwrap x = same x\n\nab : (n : ℕ) → WQ same n → WQ wrap n\nab n x = x\n",
        "ab",
    );
    assert_eq!(
        pair(&e),
        Some((labeled("wrap", "same"), 1)),
        "{}",
        e.words()
    );
}

/// A closed numeral is printed as one thing, and is not taken apart.
#[test]
fn a_numeral_is_one_thing() {
    let e = refusal(
        "k : Wide (suc (suc (suc zero))) → Wide (suc (suc zero))\nk x = x\n",
        "k",
    );
    assert_eq!(pair(&e), Some((labeled("2", "3"), 1)), "{}", e.words());
    let e = refusal(
        "o : (n : ℕ) → Wide (suc (suc (suc zero))) → Wide (suc (suc n))\no n x = x\n",
        "o",
    );
    assert_eq!(
        pair(&e),
        Some((labeled("suc (suc n)", "3"), 1)),
        "{}",
        e.words()
    );
    // (under as many successors on both sides, what stands under them)
    let e = refusal(
        "s : (n : ℕ) → Wide (suc (suc n)) → Wide (suc (suc (plus n zero)))\ns n x = x\n",
        "s",
    );
    assert_eq!(
        pair(&e),
        Some((labeled("plus n 0", "n"), 1)),
        "{}",
        e.words()
    );
}

/// The two other rules that make a pair larger than the first unlike nodes, so that it reads as what was written.
#[test]
fn a_pair_is_what_was_written() {
    // (unlike heads: the calls, not `plus` against `times`)
    let e = refusal(
        "h : (n : ℕ) → Wide (times n zero) → Wide (plus n zero)\nh n x = x\n",
        "h",
    );
    assert_eq!(pair(&e), Some((labeled("plus n 0", "times n 0"), 1)));
    // (one function, unlike in both arguments: the calls, not `plus i j` against `i`)
    let e = refusal(
        "a : (i j : ℕ) → Wide (plus i j) → Wide (plus (plus i j) zero)\na i j x = x\n",
        "a",
    );
    assert_eq!(
        pair(&e),
        Some((labeled("plus (plus i j) 0", "plus i j"), 1))
    );
    // (one function, unlike in one argument: that argument)
    let e = refusal(
        "c : (i j : ℕ) → Wide (plus i j) → Wide (plus i (plus j zero))\nc i j x = x\n",
        "c",
    );
    assert_eq!(pair(&e), Some((labeled("plus j 0", "j"), 1)));
}

/// A pair that mentions a variable bound on the way down to it is not told: the two sides may call that variable differently, or not
/// at all. One that stands beneath a binder and does not mention it is told.
#[test]
fn a_pair_that_mentions_a_binder_above_it_is_not_told() {
    let e = refusal(
        "u : ((k : ℕ) → Wide k) → (k : ℕ) → Wide (plus k zero)\nu f = f\n",
        "u",
    );
    assert_eq!(pair(&e), None, "{}", e.words());
    let e = refusal(
        "v : (n : ℕ) → ((k : ℕ) → Wide n) → (k : ℕ) → Wide (plus n zero)\nv n f = f\n",
        "v",
    );
    assert_eq!(
        pair(&e),
        Some((labeled("plus n 0", "n"), 1)),
        "{}",
        e.words()
    );
}

/// Where nothing is gained, nothing changes. Two sides that are unlike as wholes hold no pair. A short mismatch, of which computing shows
/// nothing new, keeps its message, and holds the pair as data alone. So do two normal forms whose texts are whole: the clause from the
/// texts shows the place, and quotes two short ones whole, which says more than the pair.
#[test]
fn it_is_silent_where_it_has_nothing_to_add() {
    let e = refusal(
        "abbrev A1 : Type 0\nA1 = ℕ\n\nabbrev A2 : Type 0\nA2 = P zero\n\nr : A1 → A2\nr x = x\n",
        "r",
    );
    assert_eq!(pair(&e), None, "{}", e.words());
    let e = refusal(
        "abbrev F : ℕ → Type 0\nF k = P (suc (plus k zero))\n\nabbrev G : ℕ → Type 0\nG k = P (suc k)\n\nq : (n : ℕ) → G n → F n\nq n x = x\n",
        "q",
    );
    assert!(
        (e.words()).starts_with("computed as far as they go, the two types are `P (suc (plus n 0))` (expected) and `P (suc n)` (found): expected type `F n`, but this has type `G n`"),
        "{}",
        e.words()
    );
    assert_eq!(pair(&e), Some((labeled("plus n 0", "n"), 1)));
    let e = refusal("s : (n : ℕ) → P n → P (plus n zero)\ns n x = x\n", "s");
    assert!(
        (e.words()).starts_with("expected type `P (plus n 0)`, but this has type `P n`"),
        "{}",
        e.words()
    );
    assert_eq!(pair(&e), Some((labeled("plus n 0", "n"), 1)));
}

/// The other refusals that have two sides, each with its own labels.
#[test]
fn a_wrong_index_and_a_wrong_boundary_have_their_pairs() {
    let held = |one: (&str, &str), other: (&str, &str)| {
        Some((
            [one, other].map(|(is, t)| (is.to_string(), t.to_string())),
            1,
        ))
    };
    let e = refusal(
        "ix : (n : ℕ) → P (suc (plus n zero))\nix n = mk (suc n)\n",
        "ix",
    );
    assert_eq!(
        pair(&e),
        held(
            ("the constructor's", "n"),
            ("the expected type's", "plus n 0")
        ),
        "{}",
        e.words()
    );
    let e = refusal(
        "bd : (n : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ suc (plus n zero) | i = 1 ↦ suc n ]\nbd n = λ i. suc n\n",
        "bd",
    );
    assert_eq!(
        pair(&e),
        held(("found", "n"), ("required", "plus n 0")),
        "{}",
        e.words()
    );
}

/// Past 64 places nothing is told: the walk has not kept all, so it cannot say that the pair is the only one.
#[test]
fn with_more_places_than_it_keeps_it_tells_nothing() {
    const MANY: &str = "abbrev E0 : ℕ → Type 0\nE0 k = P k × P k\n\nabbrev E1 : ℕ → Type 0\nE1 k = E0 k × E0 k\n\nabbrev E2 : ℕ → Type 0\nE2 k = E1 k × E1 k\n\nabbrev E3 : ℕ → Type 0\nE3 k = E2 k × E2 k\n\nabbrev E4 : ℕ → Type 0\nE4 k = E3 k × E3 k\n\nabbrev E5 : ℕ → Type 0\nE5 k = E4 k × E4 k\n\nabbrev E6 : ℕ → Type 0\nE6 k = E5 k × E5 k\n\n";
    let e = refusal(
        &format!("{MANY}m5 : (n : ℕ) → E5 n → E5 (plus n zero)\nm5 n x = x\n"),
        "m5",
    );
    assert_eq!(
        pair(&e),
        Some((labeled("plus n 0", "n"), 64)),
        "{}",
        e.words()
    );
    let e = refusal(
        &format!("{MANY}m6 : (n : ℕ) → E6 n → E6 (plus n zero)\nm6 n x = x\n"),
        "m6",
    );
    assert_eq!(pair(&e), None, "{}", e.words());
}

/// A half of more than 160 bytes is not told as a term, and goes out as data alone.
#[test]
fn a_long_half_is_not_told() {
    let long = format!("{}n{}", "(plus n ".repeat(24), ")".repeat(24));
    let e = refusal(
        &format!("lh : (n : ℕ) → Wide (times {long} n) → Wide (plus {long} n)\nlh n x = x\n"),
        "lh",
    );
    assert!(pair(&e).is_some(), "{}", e.words());
    assert!(
        !e.words()
            .contains("computed as far as they go, the two types differ only"),
        "{}",
        e.words()
    );
}

/// Numerals of two types that are both shaped like the natural numbers are not alike.
#[test]
fn two_of_one_type_is_not_two_of_another() {
    let e = refusal(
        "data M : Type 0 where\n  mz : M\n  ms : M → M\n\ndata Any : Type 1 where\n  any : (A : Type 0) → A → Any\n\ndata PA : Any → Type 0 where\n  pa : (a : Any) → PA a\n\nabbrev WA : Any → Type 0\nWA a = D8 × PA a\n\ntt : WA (any M (ms (ms mz))) → WA (any ℕ (suc (suc zero)))\ntt x = x\n",
        "tt",
    );
    assert_eq!(pair(&e), None, "{}", e.words());
}

/// A side with a hole in it has no normal form, so there is no pair.
#[test]
fn a_side_with_a_hole_has_no_pair() {
    let e = refusal("o : (n : ℕ) → Wide n → Wide (plus n ?)\no n x = x\n", "o");
    assert_eq!(pair(&e), None, "{}", e.words());
}

/// The clause follows the one on where the two differ as printed, if the message begins with that.
#[test]
fn it_follows_the_clause_about_the_print() {
    let long = "(plus (plus (plus (plus (plus (plus (plus (plus n n) n) n) n) n) n) n) n)";
    let e = refusal(
        &format!("l : (n : ℕ) → Both {long} n → Both {long} (plus n zero)\nl n x = x\n"),
        "l",
    );
    let said = e.words();
    assert!(
        said.starts_with(
            "as printed, the two types differ only where one has `(plus n 0)` (expected)"
        ),
        "{said}"
    );
    assert!(
        said.contains("(found); computed as far as they go, the two types differ only where one has `plus n 0` (expected) and the other has `n` (found): expected type `Both "),
        "{said}"
    );
}

/// That one type ends where the other goes on is said once: of the computed types only if the printed ones do not show it.
#[test]
fn that_one_side_goes_on_is_said_once() {
    let long = format!("{}n{}", "(plus ".repeat(16), " n)".repeat(16));
    let head = format!(
        "abbrev One : ℕ → Type 0\nOne n = P {long}\n\nabbrev At : ℕ → Type 0\nAt k = P k\n\nabbrev Two : ℕ → Type 0\nTwo n = One n × P n\n\n"
    );
    for (statement, begins) in [
        (format!("At {long} → At {long} × P n"), "as printed"),
        ("One n → Two n".to_string(), "computed as far as they go"),
    ] {
        let e = refusal(
            &format!("{head}l : (n : ℕ) → {statement}\nl n x = x\n"),
            "l",
        );
        let said = e.words();
        assert!(
            said.starts_with(&format!(
                "{begins}, the two types agree until one ends (found), and the other goes on with `× P n` (expected): "
            )),
            "{said}"
        );
        assert_eq!(said.matches("agree until").count(), 1, "{said}");
    }
}

/// A variable that only the pair shows, and that the clause passes over, is listed as not in scope.
#[test]
fn a_variable_that_only_the_pair_shows_is_listed_as_not_in_scope() {
    let e = refusal(
        "data T (A : Type 0) : Type 0 where\n\nabbrev W : {M : Type 0} → M → Type 0\nW {M = M} m = D8 × T M\n\n\
         w : {M : Type 0} (m : M) → W m → D8 × T ℕ\nw m x = x\n",
        "w",
    );
    let said = e.words();
    assert!(
        said.contains("differ only where one has `ℕ` (expected) and the other has `M` (found)"),
        "{said}"
    );
    let listed = Related::NotInScope { name: "M".into() };
    assert!(e.related.contains(&listed), "{:?}", e.related);
}

/// `antt report` has the pair under `related`.
#[test]
fn the_report_has_the_pair() {
    let e = refusal(
        "w : (n : ℕ) → Wide n → Wide (plus n zero)\nw n x = x\n",
        "w",
    );
    let it = (e.related.iter())
        .find(|r| matches!(r, Related::Unlike { .. }))
        .expect("a pair");
    let json = crate::report::related_json(it, &|_| serde_json::Value::Null);
    assert_eq!(
        json,
        serde_json::json!({
            "kind": "only-difference",
            "sides": [{"is": "expected", "text": "plus n 0"}, {"is": "found", "text": "n"}],
            "places": 1,
        })
    );
}

/// A half that is the stuck call of a function of a `mutual` block is shown as the call, as it is in the two sides. The pair was
/// looked for in the normal forms as they are, in which a stuck eliminator's cases are computed too. antt makes definitions of the cases of such a
/// block's functions, so there no call was known again, and over `mutual` data types the half was printed in the kernel's form:
/// "the other has `elim Ty {0} (λ x. Ty) (λ x. Tys) (λ w. tyInt w) … τ`", beside lines that said `raw τ`. It is now looked for in the two as they
/// are shown.
#[test]
fn a_half_that_is_a_call_of_a_mutual_blocks_function_is_shown_as_the_call() {
    let e = refusal(
        "mutual
  data Ty : Type 0 where
    tyInt : ℕ → Ty
    tyPtr : Ty
    tyRef : Ty → Ty
    tyStr : Tys → Ty

  data Tys : Type 0 where
    tnil : Tys
    tcons : Ty → Tys → Tys

abbrev mutual
  raw : Ty → Ty
  raw (tyInt w) = tyInt w
  raw tyPtr = tyPtr
  raw (tyRef τ) = tyPtr
  raw (tyStr τs) = tyStr (raws τs)

  raws : Tys → Tys
  raws tnil = tnil
  raws (tcons τ τs) = tcons (raw τ) (raws τs)

data Cell : Ty → Type 0 where
  cell : (τ : Ty) → Cell τ

idc : (σ : Ty) → Cell σ → Cell σ
idc σ c = c

data Box : Type 0 where
  box : (σ : Ty) → Cell σ → Box

data Holds : Box → Type 0 where
  holds : (b : Box) → Holds b

lem : (τ : Ty) → Holds (box _ (idc _ (idc _ (idc _ (cell (raw τ))))))
lem τ = holds _

g : (τ : Ty) → Holds (box _ (idc _ (idc _ (idc _ (cell τ)))))
g τ = lem τ
",
        "g",
    );
    let said = e.words();
    // (the two texts are long enough for the clause to say where they differ, and not to quote them whole)
    assert!(
        said.contains("computed as far as they go, the two types differ only where one has `τ` (expected) and the other has `raw τ` (found), in 5 places: "),
        "{said}"
    );
    assert!(!said.contains("elim "), "{said}");
}
