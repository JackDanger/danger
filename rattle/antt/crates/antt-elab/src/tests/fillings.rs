// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `crate::fillings`: what is printed for a blank, and most of the reasons for printing nothing.

use crate::elab::Blank;
use crate::fillings::{Answer, Declined, ROUNDS, Request, answer, edited};

const PRE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Eq {A : Type 0} (a : A) : A → Type 0 where
  rfl : Eq a a

abbrev same : {A : Type 0} → (a : A) → Eq a a
same a = rfl

abbrev same' : {a : ℕ} → Eq a a
same' = rfl

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev app : {A B : Type 0} → (A → B) → A → B
app f x = f x

infixl 20 ◌⊕◌
abbrev ◌⊕◌ : {A : Type 0} → A → A → A
a ⊕ b = a

";

/// The answer for `PRE` followed by `text`; `at`: the byte of `text` where this word first stands.
fn ask_with(text: &str, at: Option<&str>, rounds: u32) -> (String, Answer) {
    let src = format!("{PRE}{text}");
    let at = at.map(|w| (PRE.len() + text.find(w).expect("the word stands in the text")) as u32);
    let s = src.clone();
    let a = antt_terms::with_large_stack(move |stack| {
        crate::elab::WAYS_TO_THE_NAMES.set((0, 0, 0));
        let a = answer(&Request {
            path: super::scratch_path(),
            text: &s,
            at,
            limits: antt_terms::store::Limits::on(stack),
            natives: Default::default(),
            cache: None,
            rounds,
        });
        let differing = crate::elab::WAYS_TO_THE_NAMES.get().2;
        assert_eq!(
            differing, 0,
            "answers from the names noted that differ from writable_in's"
        );
        a
    });
    (src, a)
}

fn ask(text: &str, at: Option<&str>) -> (String, Answer) {
    ask_with(text, at, ROUNDS)
}

/// The part of the edited file after `PRE`.
fn after(src: &str, a: &Answer) -> String {
    assert_eq!(a.stopped, None);
    edited(src, &a.changes)[PRE.len()..].to_string()
}

/// The one filling's reason.
fn declined(a: &Answer) -> &Declined {
    assert_eq!(a.stopped, None);
    let [f] = &a.fillings[..] else {
        panic!("one filling was expected: {:?}", a.fillings)
    };
    assert!(a.changes.is_empty(), "{:?}", a.changes);
    f.outcome.as_ref().expect_err("a reason was expected")
}

#[test]
fn a_blank_that_meets_a_let_whose_value_holds_a_let_has_its_text() {
    let text = "pin : (a b : ℕ) → Id ℕ a b → ℕ\npin a b e = a\n\nabbrev d : ℕ → ℕ\nd a = let h : ℕ = let x : ℕ = a in zero in pin h _ refl\n";
    let (_, a) = ask(text, Some("_ refl"));
    assert_eq!(a.fillings[0].outcome, Ok("h".to_string()));
}

/// Its rows are read again under each side of the face, whether they are one term or not.
#[test]
fn a_tube_on_a_face_with_two_sides_has_its_text() {
    let one = ("a", "hcom 0 1");
    let by_side = ("idf {A = Eq (p i) (p i) → ℕ} (λ _. a) (same _)", one.1);
    for (tube, how) in [one, by_side, ("a", "com 0 1 (j. ℕ)")] {
        let text = format!(
            "t : (a : ℕ) (p : Path ℕ a (suc a)) (i : 𝕀) → ℕ\nt a p i = let y : ℕ = _ in let e : Eq y ({how} ({tube}) [ i = 0 ∨ i = 1 ↦ k. {tube} ]) = rfl in y\n"
        );
        let (_, a) = ask(&text, Some("_ in"));
        assert!(a.fillings[0].outcome.is_ok(), "{:?}", a.fillings);
    }
}

#[test]
fn the_type_of_a_short_constructor_has_its_text() {
    let text = "data Pr (A B : Type 0) : Type 0 where\n  pr : A → B → Pr A B\n\nt : Pr ℕ ℕ\nt = idf (pr zero) zero\n";
    let (_, a) = ask(text, Some("idf (pr"));
    assert_eq!(a.fillings[0].outcome, Ok("ℕ → Pr ℕ ℕ".to_string()));
}

#[test]
fn an_underscore_is_replaced_by_what_it_was_solved_to() {
    let (src, a) = ask(
        "abbrev t : Eq (suc zero) (suc zero)\nt = same' {a = _}\n",
        Some("_}"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev t : Eq (suc zero) (suc zero)\nt = same' {a = suc zero}\n"
    );
    assert_eq!(a.fillings[0].blank, Blank::Underscore);
    assert_eq!(a.fillings[0].outcome, Ok("suc zero".to_string()));
}

#[test]
fn an_omitted_instance_argument_is_written_in_its_brackets() {
    let both = "instance abbrev z : ℕ\nz = zero\n\nabbrev at : ⦃a : ℕ⦄ → Eq a a → ℕ\nat e = zero\n\nabbrev t : Eq zero zero → ℕ\n";
    let (src, a) = ask(&format!("{both}t e = at e\n"), Some("at e\n"));
    assert_eq!(after(&src, &a), format!("{both}t e = at ⦃a = z⦄ e\n"));
    assert_eq!(a.fillings.len(), 1);
    assert_eq!(a.fillings[0].binder.shown(), "⦃a⦄");
}

#[test]
fn a_label_that_would_hide_a_variable_gives_up_its_binder() {
    let (_, a) = ask(
        "R : (n : ℕ) → record { x : ℕ ; y : Eq n x } → ℕ\nR n r = n\n\n\
         t : ℕ → ℕ\nt x = app {A = _} (R x) (record { x = x ; y = rfl })\n",
        Some("_}"),
    );
    let written = a.fillings[0].outcome.clone();
    assert_eq!(
        written,
        Ok("record { x as x' : ℕ ; y : Eq x x' }".to_string())
    );
}

#[test]
fn a_binder_that_gets_a_prime_is_kept_from_a_declared_name() {
    let (_, a) = ask(
        "x' : ℕ\nx' = zero\n\nthree : ℕ → ℕ → ℕ → ℕ\nthree a b c = a\n\n\
         abbrev Fun : Type 0\nFun = (x : ℕ) → ℕ → ℕ\n\n\
         k : (F : Fun) → ((y : ℕ) → Path (ℕ → ℕ) (F y) (λ (x : ℕ). three x' x y)) → ℕ\nk F e = zero\n\n\
         t : ℕ\nt = k _ (λ x i z. three x' z x)\n",
        Some("_ (λ"),
    );
    let written = a.fillings[0].outcome.clone();
    assert_eq!(written, Ok("(λ x. λ x''. three x' x'' x)".to_string()));
}

#[test]
fn an_underscore_that_is_an_argument_gets_parentheses() {
    let (src, a) = ask(
        "abbrev t : Eq (suc zero) (suc zero)\nt = same {A = ℕ} _\n",
        Some("_\n"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev t : Eq (suc zero) (suc zero)\nt = same {A = ℕ} (suc zero)\n"
    );
}

#[test]
fn an_omitted_implicit_goes_in_braces_after_the_head() {
    let (src, a) = ask("abbrev t : ℕ\nt = idf zero\n", Some("idf"));
    assert_eq!(after(&src, &a), "abbrev t : ℕ\nt = idf {A = ℕ} zero\n");
    let f = &a.fillings[0];
    assert_eq!(
        (f.blank, f.of.as_str(), f.binder.name.as_str()),
        (Blank::Implicit, "idf", "A")
    );
}

#[test]
fn a_brace_is_kept_from_a_dash() {
    let idm = "abbrev idm : { -A : Type 0} → -A → -A\nidm x = x\n\n";
    let (src, a) = ask(
        &format!("{idm}abbrev t : ℕ\nt = idm zero\n"),
        Some("idm zero"),
    );
    assert_eq!(
        after(&src, &a),
        format!("{idm}abbrev t : ℕ\nt = idm {{ -A = ℕ}} zero\n")
    );
    let (src, a) = ask(
        "abbrev u : (x- : ℕ) → Eq x- x-\nu x- = same'\n",
        Some("same'"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev u : (x- : ℕ) → Eq x- x-\nu x- = same' {a = x- }\n"
    );
}

#[test]
fn several_at_one_head_go_in_the_signatures_order() {
    let (src, a) = ask("abbrev t : ℕ\nt = app suc zero\n", Some("app"));
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} suc zero\n"
    );
}

#[test]
fn one_that_is_written_is_left_alone() {
    let (src, a) = ask("abbrev t : ℕ\nt = app {B = ℕ} suc zero\n", Some("app"));
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} suc zero\n"
    );
    assert_eq!(a.fillings.len(), 1);
}

#[test]
fn a_head_that_is_an_argument_gets_parentheses() {
    let (src, a) = ask(
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} idf zero\n",
        Some("idf"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} (idf {A = ℕ}) zero\n"
    );
}

#[test]
fn an_argument_of_a_keyword_form_gets_parentheses() {
    for (written, filled) in [
        (
            "coe 0 1 (i. Eq one one) same'",
            "coe 0 1 (i. Eq one one) (same' {a = one})",
        ),
        (
            "hcom 0 1 same' [ i = 0 ↦ j. rfl ]",
            "hcom 0 1 (same' {a = one}) [ i = 0 ↦ j. rfl ]",
        ),
    ] {
        let text =
            format!("abbrev one : ℕ\none = suc zero\n\nt : 𝕀 → Eq one one\nt i = {written}\n");
        let (src, a) = ask(&text, Some("same'"));
        let all = edited(&src, &a.changes);
        assert_eq!(all.lines().last(), Some(&*format!("t i = {filled}")));
    }
}

/// Braces go before the dot of a projection, in parentheses with their head, and behind a tight projection that ends an argument.
#[test]
fn a_head_that_is_projected_from_gets_parentheses() {
    let pre = "record R (A : Type 0) : Type 0 where\n  x : A → A\n\nd : {A : Type 0} → R A\nd {A} = record { x = λ a. a }\n\n\
               g : {A : Type 0} → A → R A\ng {A} a = d {A = A}\n\ntwo : (ℕ → ℕ) → {B : Type 0} → B → B\ntwo f b = b\n\nt : ℕ\nt = ";
    for (written, filled) in [
        ("d.x zero", "(d {A = ℕ}).x zero"),
        ("scratch.T.d.x zero", "(scratch.T.d {A = ℕ}).x zero"),
        ("(d).x zero", "(d {A = ℕ}).x zero"),
        ("(g zero).x zero", "(g {A = ℕ} zero).x zero"),
        ("two d.x zero", "two (d {A = ℕ}).x {B = ℕ} zero"),
        ("two (g zero).x zero", "two (g {A = ℕ} zero).x {B = ℕ} zero"),
    ] {
        let (src, a) = ask(&format!("{pre}{written}\n"), None);
        let all = edited(&src, &a.changes);
        assert_eq!(all.lines().last(), Some(&*format!("t = {filled}")));
    }
}

#[test]
fn an_operator_in_operator_form_is_written_before_its_operands() {
    let (src, a) = ask("abbrev t : ℕ\nt = zero ⊕ suc zero\n", Some("⊕"));
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (zero) (suc zero)\n"
    );
}

#[test]
fn each_operator_of_a_chain_is_asked_at_and_answered_for_alone() {
    let text = "abbrev t : ℕ\nt = zero ⊕ suc zero ⊕ zero\n";
    // (`infixl`: the second operator heads the whole, the first its left operand)
    let (src, a) = ask(text, Some("⊕ zero"));
    assert_eq!(a.fillings.len(), 1, "{:?}", a.fillings);
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (zero ⊕ suc zero) (zero)\n"
    );
    let (src, a) = ask(text, Some("⊕ suc"));
    assert_eq!(a.fillings.len(), 1, "{:?}", a.fillings);
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = (◌⊕◌ {A = ℕ} (zero) (suc zero)) ⊕ zero\n"
    );
    let (src, a) = ask(text, Some("t :"));
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} ((◌⊕◌ {A = ℕ} (zero) (suc zero))) (zero)\n"
    );
}

#[test]
fn two_applications_that_begin_at_one_byte_are_both_answered_for() {
    let (src, a) = ask("abbrev t : ℕ\nt = idf zero ⊕ idf zero\n", Some("t :"));
    assert_eq!(a.fillings.len(), 3, "{:?}", a.fillings);
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (idf {A = ℕ} zero) (idf {A = ℕ} zero)\n"
    );
}

#[test]
fn a_comment_between_an_operators_operands_stays() {
    let (src, a) = ask(
        "abbrev t : ℕ\nt = zero -- left\n  ⊕ -- op\n  suc zero -- right\n",
        Some("⊕"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (zero) -- left\n  -- op\n  (suc zero) -- right\n"
    );
}

#[test]
fn an_edit_that_breaks_the_layout_costs_its_own_blank_only() {
    let text = "abbrev t : ℕ\nt = idf u where u : ℕ\n                u = zero\nabbrev v : ℕ\nv = idf zero\n";
    let (src, a) = ask(text, None);
    assert_eq!(a.stopped, None);
    assert!(
        edited(&src, &a.changes).ends_with("v = idf {A = ℕ} zero\n"),
        "{:?}",
        a.fillings
    );
    let mut broke = a
        .fillings
        .iter()
        .filter(|f| src[f.ask as usize..].starts_with("idf u"));
    let why = broke
        .next()
        .and_then(|f| f.outcome.as_ref().err())
        .map(Declined::kind);
    assert_eq!(why, Some("refused"), "{:?}", a.fillings);
}

#[test]
fn a_constructors_implicit_field_is_written() {
    let text = "data Vec : ℕ → Type 0 where\n  nil : Vec zero\n  \
                cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)\n\nabbrev t : Vec (suc zero)\nt = cons zero nil\n";
    let (src, a) = ask(text, Some("cons zero"));
    assert!(
        after(&src, &a).ends_with("t = cons {n = zero} zero nil\n"),
        "{:?}",
        a.fillings
    );
    assert_eq!(a.fillings[0].blank, Blank::Field);
}

#[test]
fn an_operators_application_that_begins_with_the_operator_in_prefix_form_is_answered_for() {
    let (src, a) = ask("abbrev t : ℕ\nt = ◌⊕◌ zero zero ⊕ zero\n", Some("t :"));
    assert_eq!(a.fillings.len(), 2, "{:?}", a.fillings);
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (◌⊕◌ {A = ℕ} zero zero) (zero)\n"
    );
}

#[test]
fn blanks_without_a_place_that_begin_at_one_byte_are_all_listed_and_asked_for_at_the_declaration() {
    let text = "infixl 20 ◌⊗◌\nabbrev ◌⊗◌ : ℕ → {A : Type 0} → A → ℕ\nn ⊗ a = n\n\nabbrev t : ℕ\nt = zero ⊗ zero ⊗ zero\n";
    let (src, a) = ask(text, None);
    let mine: Vec<_> = a.fillings.iter().filter(|f| f.of == "◌⊗◌").collect();
    assert_eq!(mine.len(), 2, "{:?}", a.fillings);
    assert!(
        mine.iter()
            .all(|f| src[f.ask as usize..].starts_with("t : ℕ")),
        "{mine:?}"
    );
}

#[test]
fn asked_at_a_blank_near_the_start_of_a_where_bound_clause_that_blank_is_answered_for() {
    let text = "abbrev averyverylongname : ℕ\naveryverylongname = go (idf zero)\n  where\n  go : ℕ → ℕ\n  go x = idf x\n";
    let (_, a) = ask(text, Some("idf x"));
    assert_eq!(a.fillings.len(), 1, "{:?}", a.fillings);
}

#[test]
fn a_written_blank_that_no_elaboration_reached_is_listed() {
    let (_, a) = ask("abbrev t : _\nt = _\n", None);
    let mine: Vec<_> = (a.fillings.iter())
        .filter(|f| f.at.start as usize >= PRE.len())
        .map(|f| f.outcome.as_ref().map_err(Declined::kind))
        .collect();
    assert_eq!(
        mine,
        [Err("unadmitted"), Err("unadmitted")],
        "{:?}",
        a.fillings
    );
}

#[test]
fn a_name_that_begins_an_operand_answers_for_itself_only() {
    let (_, a) = ask("abbrev t : ℕ\nt = idf zero ⊕ zero\n", Some("idf"));
    let heads: Vec<&str> = a.fillings.iter().map(|f| f.of.as_str()).collect();
    assert_eq!(heads, ["idf"]);
}

#[test]
fn the_place_to_ask_at_is_the_blank_the_head_or_the_operator() {
    let text = "abbrev t : ℕ\nt = idf zero ⊕ idf {A = _} zero\n";
    let (src, a) = ask(text, Some("t :"));
    let asked: Vec<&str> = (a.fillings.iter())
        .map(|f| {
            src[f.ask as usize..]
                .split_whitespace()
                .next()
                .unwrap_or_default()
        })
        .collect();
    assert_eq!(asked, ["idf", "⊕", "_}"]);
}

#[test]
fn a_name_of_the_same_module_block_is_written_without_the_blocks_parameters() {
    let text = "mod _ {X : Type 0} (x0 : X) where\n  abbrev cst : X\n  cst = x0\n\n  \
                abbrev u : Eq cst cst\n  u = same {A = X} _\n";
    let (src, a) = ask(text, Some("_\n"));
    assert!(
        after(&src, &a).ends_with("u = same {A = X} cst\n"),
        "{:?}",
        a.fillings
    );
}

/// A solution that mentions an abstract definition is written with the definition's name. It makes no difference whether
/// the blank stands under an `unfolding` line that unfolds the definition. (The driver elaborates the file again with each
/// text written in, and declines a text with which the file does not come out as before.)
#[test]
fn a_definition_that_unfolds_where_the_blank_stands_is_written_by_its_name() {
    let f = "f : ℕ → ℕ\nf x = suc x\n\n";
    let g: &str = &format!("{f}g : ℕ → ℕ\nunfolding f\ng x = f x\n\n");
    for (before, claim, line, text) in [
        (f, "Eq (f zero) (suc zero)", "unfolding f\n", "f zero"),
        (f, "Eq (f zero) (f zero)", "unfolding f\n", "f zero"),
        // (where nothing unfolds it)
        (f, "Eq (f zero) (f zero)", "", "f zero"),
        (g, "Eq (g zero) (suc zero)", "unfolding g\n", "g zero"),
        // (what `g`'s own line names unfolds with it)
        (g, "Eq (f zero) (g zero)", "unfolding g\n", "f zero"),
    ] {
        let p = |body: &str| format!("{before}p : {claim}\n{line}p = {body}\n");
        let (src, a) = ask(&p("same'"), Some("same'"));
        let written = format!("same' {{a = {text}}}");
        assert_eq!(after(&src, &a), p(&written), "{:?}", a.fillings);
    }
}

/// The same holds for a function of a `mutual` block, and for a definition of the `mod _` block that the blank stands
/// in, which is written without the block's parameters. (Under an `unfolding` line a proof stands before those parameters
/// in the blank's context.)
#[test]
fn so_is_a_function_of_a_mutual_block_and_a_definition_of_the_same_module_block() {
    let block = "mutual\n  data E : Type 0 where\n    e0 : E\n    e1 : O → E\n  data O : Type 0 where\n    o1 : E → O\n\n\
                 mutual\n  ev : E → ℕ\n  ev e0 = zero\n  ev (e1 o) = suc (od o)\n  od : O → ℕ\n  od (o1 e) = suc (ev e)\n\n";
    let p =
        |body: &str| format!("{block}p : Eq (od (o1 e0)) (suc zero)\nunfolding ev\np = {body}\n");
    let (src, a) = ask(&p("same'"), Some("same'"));
    let written = p("same' {a = od (o1 e0)}");
    assert_eq!(after(&src, &a), written, "{:?}", a.fillings);
    let q = |body: &str| {
        format!(
            "mod _ (k : ℕ) where\n  h : ℕ → ℕ\n  h x = k\n\n  q : Eq (h zero) k\n  unfolding h\n  q = {body}\n"
        )
    };
    let (src, a) = ask(&q("same'"), Some("same'"));
    assert_eq!(after(&src, &a), q("same' {a = h zero}"), "{:?}", a.fillings);
}

#[test]
fn asked_at_a_declarations_name_all_its_blanks_are_given() {
    let (src, a) = ask(
        "abbrev t : ℕ\nt = idf (idf zero)\nabbrev u : ℕ\nu = idf zero\n",
        Some("t :"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = idf {A = ℕ} (idf {A = ℕ} zero)\nabbrev u : ℕ\nu = idf zero\n"
    );
}

#[test]
fn asked_of_the_file_all_blanks_are_given() {
    let (src, a) = ask(
        "abbrev t : ℕ\nt = idf zero\nabbrev u : ℕ\nu = idf zero\n",
        None,
    );
    assert_eq!(a.stopped, None);
    let text = edited(&src, &a.changes);
    assert!(
        text.ends_with("abbrev t : ℕ\nt = idf {A = ℕ} zero\nabbrev u : ℕ\nu = idf {A = ℕ} zero\n"),
        "{text}"
    );
}

#[test]
fn a_named_blocks_blanks_are_given_by_declaration() {
    let x = "mod X (k : ℕ) where\n  data V : ℕ → Type 0 where\n    c : {n : ℕ} → V n\n\n  u : V k\n  u = c\n\n  t : V zero\n";
    let (src, a) = ask(&format!("{x}  t = c\n"), Some("t :"));
    assert_eq!(after(&src, &a), format!("{x}  t = c {{n = zero}}\n"));
    let t = "mod T where\n  data T : Type 0 where\n    c : T\n\n  t : T\n";
    let (src, a) = ask(&format!("{t}  t = idf c\n"), Some("t :"));
    assert_eq!(after(&src, &a), format!("{t}  t = idf {{A = T}} c\n"));
}

#[test]
fn nothing_is_elaborated_for_a_place_that_can_hold_no_blank() {
    let (_, a) = ask("abbrev t : ℕ\nt = idf zero\n", Some("="));
    assert_eq!((a.elaborations, a.fillings.len()), (0, 0));
}

#[test]
fn declined_there_is_no_place_after_an_operators_operand() {
    let text = "infixl 20 ◌⊗◌\nabbrev ◌⊗◌ : ℕ → {A : Type 0} → A → A\nn ⊗ a = a\n\nabbrev t : ℕ\nt = zero ⊗ zero\n";
    let (_, a) = ask(text, Some("t :"));
    assert_eq!(declined(&a).kind(), "place");
}

#[test]
fn declined_the_declaration_is_not_admitted() {
    let (_, a) = ask("abbrev t : ℕ\nt = idf (idf {A = _} rfl)\n", Some("_}"));
    assert_eq!(declined(&a).kind(), "unadmitted");
}

#[test]
fn declined_the_solution_names_a_variable_that_is_shadowed() {
    let (_, a) = ask(
        "abbrev t : (n : ℕ) → ℕ → Eq n n\nt n = λ n. same {A = ℕ} _\n",
        Some("_\n"),
    );
    assert_eq!(declined(&a).kind(), "name");
}

#[test]
fn declined_the_solution_names_a_variable_that_the_clause_does_not_name() {
    let (_, a) = ask(
        "abbrev t : (n : ℕ) → Eq n n\nt _ = same {A = ℕ} _\n",
        Some("_\n"),
    );
    assert_eq!(declined(&a).kind(), "name");
}

#[test]
fn declined_the_solution_names_an_implicit_argument_that_the_clause_does_not_bind() {
    let (_, a) = ask(
        "abbrev t : {X : Type 0} → X → X\nt x = idf x\n",
        Some("idf"),
    );
    assert!(
        declined(&a)
            .why()
            .contains("cannot name (antt calls it `X`)"),
        "{}",
        declined(&a).why()
    );
    // (bound, as the reason says to, it is written)
    let (src, a) = ask(
        "abbrev t : {X : Type 0} → X → X\nt {X = X} x = idf x\n",
        Some("idf"),
    );
    assert!(
        after(&src, &a).ends_with("t {X = X} x = idf {A = X} x\n"),
        "{:?}",
        a.fillings
    );
}

/// What cannot be written otherwise is written as a goal shows it: an extension type, a field's implicit argument, a name that an `open` line brings.
#[test]
fn the_last_spelling_is_a_goals() {
    let path = "abbrev p : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]\np = λ i. zero\n\
                abbrev q : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]\nq = idf p\n";
    let field = "record R : Type 1 where\n  id : {A : Type 0} → A → A\n\n\
                 abbrev t : (r : R) (a : ℕ) → Eq (r.id a) (r.id a)\nt r a = same'\n";
    let opened = "record S : Type 0 where\n  ε : ℕ\n  op : ℕ → ℕ → ℕ\n\n\
                  mod _ (M : ℕ × S) where\n  open M.1 use ε, op\n\n  \
                  abbrev t : (a : ℕ) → Eq (op ε a) (op ε a)\n  t a = same'\n";
    for (text, at, ends) in [
        (path, "idf", "q = idf {A = (i : 𝕀) → ℕ [ i = 0 ↦ 0 ]} p\n"),
        (field, "same'", "t r a = same' {a = r.id a}\n"),
        (opened, "same'", "t a = same' {a = op ε a}\n"),
    ] {
        let (src, a) = ask(text, Some(at));
        assert!(after(&src, &a).ends_with(ends), "{:?}", a.fillings);
    }
}

#[test]
fn a_solution_that_shares_a_part_is_written_out() {
    let part = format!("{}a{}", "h a (".repeat(20), ")".repeat(20));
    let (h, both) = (
        "h : ℕ → ℕ → ℕ\nh m n = m\n",
        format!("(h ({part}) ({part}))"),
    );
    let t = |body: &str| format!("{h}abbrev t : (a : ℕ) → Eq {both} {both}\nt a = {body}\n");
    let (src, a) = ask(&t("same'"), Some("same'\n"));
    let part = part.replace("(a)", "a");
    let written = format!("same' {{a = h ({part}) ({part})}}");
    assert_eq!(after(&src, &a), t(&written));
    // before an arrow
    let w = format!("{h}data W : ℕ → Type 0 where\n  w : W zero\n");
    let u = |ty: &str| {
        format!(
            "{w}abbrev u : (a : ℕ) → (W {both} → ℕ) → W {both} → ℕ\nu a e = idf {{A = {ty} → ℕ}} e\n"
        )
    };
    let (src, a) = ask(&u("_"), Some("_ → ℕ}"));
    let written = format!("W (h ({part}) ({part}))");
    assert_eq!(after(&src, &a), u(&written));
}

#[test]
fn declined_the_text_would_be_too_long() {
    let big = format!("{}zero{}", "(idf ".repeat(900), ")".repeat(900));
    let (_, a) = ask(
        &format!("abbrev t : Eq {big} {big}\nt = same {{A = ℕ}} _\n"),
        Some("_\n"),
    );
    assert_eq!(declined(&a).kind(), "long");
}

#[test]
fn a_name_that_means_something_else_where_it_would_stand_is_written_whole() {
    // (the `_` is the file's `k`; written there, `k` is the `where` block's)
    for name in ["t", "Prim"] {
        let text = format!(
            "{K}abbrev {name} : ℕ\n{name} = go\n  where\n  k : ℕ\n  k = zero\n  go : ℕ\n  go = «use» _ e\n"
        );
        let (_, a) = ask(&text, Some("_ e"));
        assert_eq!(a.fillings[0].outcome, Ok("scratch.T.k".into()), "{name}");
    }
}

/// After these, `«use» _ e` solves its `_` to the file's `k`.
const K: &str = "abbrev pub «use» : (a : ℕ) → Eq a a → ℕ\n«use» a p = a\n\nabbrev pub k : ℕ\nk = zero\n\nabbrev pub e : Eq k k\ne = rfl\n\n";

#[test]
fn declined_the_declaration_is_not_admitted_however_its_name_is_written() {
    // (written there, `k` would be the `let`'s; with a hole there is no item to show it)
    for name in ["t", "«t»"] {
        let text =
            format!("{K}abbrev {name} : let k : ℕ = zero in Eq («use» _ e) zero\n{name} = ?\n");
        let (_, a) = ask(&text, Some("_ e) zero"));
        assert_eq!(declined(&a).kind(), "unadmitted", "{name}");
    }
}

#[test]
fn declined_a_blocks_header_over_a_declaration_that_is_not_admitted() {
    let text = format!(
        "{K}mod _ (y : let k : ℕ = zero in Eq («use» _ e) zero) where\n  abbrev pub t : ℕ\n  t = ?\n"
    );
    let (_, a) = ask(&text, Some("_ e) zero"));
    assert_eq!(declined(&a).kind(), "unadmitted");
}

#[test]
fn declined_the_second_declaration_of_a_name() {
    let (_, a) = ask(
        "abbrev t : ℕ\nt = zero\n\nabbrev t : ℕ\nt = idf {A = _} zero\n",
        Some("_}"),
    );
    assert_eq!(declined(&a).kind(), "unadmitted");
}

#[test]
fn a_data_type_is_asked_about_at_its_name() {
    let text = "data D : Type 0 where\n  c : Eq (idf zero) zero → D\n";
    let (src, a) = ask(text, Some("D :"));
    assert!(
        after(&src, &a).contains("Eq {A = ℕ} (idf {A = ℕ} zero) zero"),
        "{:?}",
        a.fillings
    );
}

#[test]
fn so_is_one_in_text_that_no_kernel_item_keeps() {
    // the type at a λ's binder; an argument of a recursive call that its hypothesis does not take;
    // a `where`-bound function's signature
    let texts = [
        "abbrev t : Eq k k → ℕ\nt = let k : ℕ = zero in λ (x : Eq _ k). zero\n",
        "data W : ℕ → Type 0 where\n  w0 : W k\n  w1 : W k → W zero\n\nabbrev f : (n : ℕ) → W n → ℕ\n\
         f n w0 = zero\nf n (w1 d) = let k : ℕ = zero in f _ d\n",
        "abbrev pub t : ℕ\nt = go zero\n  where\n  go : (let k : ℕ = zero in let u : ℕ = «use» _ e in ℕ) → ℕ\n  \
         go x = zero\n",
    ];
    for text in texts {
        let at = if text.contains("Eq _ k") {
            "_ k)"
        } else if text.contains("f _ d") {
            "_ d"
        } else {
            "_ e"
        };
        let (_, a) = ask(&format!("{K}{text}"), Some(at));
        assert_eq!(a.fillings[0].outcome, Ok("scratch.T.k".into()), "{text}");
    }
}

#[test]
fn declined_a_variables_name_is_a_nearer_lets() {
    let text = format!(
        "{K}abbrev t : (x : ℕ) → Eq x x → ℕ\nt x = let x : ℕ = x in λ (q : Eq _ x). zero\n"
    );
    let (_, a) = ask(&text, Some("_ x)"));
    assert_eq!(declined(&a).kind(), "name");
}

#[test]
fn a_variable_is_written_by_the_clauses_name_for_it() {
    // (in a function that splits, the solution calls the argument by the signature's name, `x`)
    let text = format!(
        "{K}abbrev f : (x : ℕ) → Eq x x → ℕ → ℕ\nf a p zero = zero\nf a p (suc n) = «use» _ p\n"
    );
    let (src, a) = ask(&text, Some("_ p"));
    assert!(
        after(&src, &a).ends_with("f a p (suc n) = «use» a p\n"),
        "{:?}",
        a.fillings
    );
}

#[test]
fn a_variable_that_a_match_determines_is_written_where_the_solution_is_that_variable() {
    // (the match makes `m` equal to `w1`'s unnamed field. A blank of a recursive call has no metavariable in the clause
    // compiler's reading, and both are answered from the reading of the clause as written)
    let text = "data W : ℕ → Type 0 where\n  w0 : W zero\n  w1 : {m : ℕ} → W m → W m\n\n\
                abbrev f : {n : ℕ} → W n → ℕ\nf w0 = zero\nf {n = m} (w1 d) = f d\n";
    let (src, a) = ask(text, Some("f d"));
    assert!(
        after(&src, &a).ends_with("f {n = m} (w1 d) = f {n = m} d\n"),
        "{:?}",
        a.fillings
    );
    let (src, a) = ask(&text.replace("= f d", "= f {n = _} d"), Some("_} d"));
    assert!(
        after(&src, &a).ends_with("f {n = m} (w1 d) = f {n = m} d\n"),
        "{:?}",
        a.fillings
    );
}

#[test]
fn declined_a_variables_name_is_a_pattern_variables_that_the_match_determines() {
    // (the `_` is `t`'s `x`; written there, `x` is `go`'s)
    let text = format!(
        "{K}abbrev t : (x : ℕ) → Eq x x → Eq x x → ℕ\nt x p = go x rfl\n  where\n  \
         go : (y : ℕ) → Eq x y → Eq x x → ℕ\n  go x rfl = λ (q : Eq («use» _ p) x). zero\n"
    );
    let (_, a) = ask(&text, Some("_ p) x"));
    assert_eq!(declined(&a).kind(), "name");
}

#[test]
fn a_variable_is_written_where_a_nearer_signature_has_an_unbound_implicit_argument_of_its_name() {
    // (`x` is `t`'s; `go` does not bind its own)
    let text = format!(
        "{K}abbrev t : (x : ℕ) → Eq x x → ℕ\nt x p = go rfl zero p\n  where\n  \
         go : {{x : ℕ}} → Eq («use» _ p) x → ℕ → Eq x x → ℕ\n  \
         go rfl z = λ (q : Eq («use» _ p) («use» x p)). zero\n"
    );
    let (src, a) = ask(&text, Some("_ p) («use»"));
    assert!(
        after(&src, &a).ends_with("go rfl z = λ (q : Eq («use» x p) («use» x p)). zero\n"),
        "{:?}",
        a.fillings
    );
}

#[test]
fn declined_an_unbound_implicit_argument_whatever_else_has_its_name() {
    // In each text the solution is a variable that the text at the blank cannot name, while the name
    // that it was bound with means something else there, or would if the clause bound it. (Whoever
    // builds the cure, not yet built, needs these: each got a wrong name printed by the
    // form that bound such arguments by an edit.)
    const W: &str = "data W : ℕ → Type 0 where\n  w0 : W zero\n  ";
    const F: &str = "abbrev f : {m : ℕ} → W m → ℕ\nf w0 = zero\n";
    const PR: &str = "abbrev pr : ((m : ℕ) × Eq m m) → ℕ\npr (a , b) = a\n\n";
    let texts = [
        // the file's `k` is named under a clause that does not bind its `k`
        (
            "abbrev pub f : {k : ℕ} → Eq k k → ℕ\nf p = go zero\n  where\n  \
             go : (let u : ℕ = k in let v : ℕ = «use» _ p in ℕ) → ℕ\n  go x = zero\n"
                .to_string(),
            "_ p in",
        ),
        // at the blank `x` is `go`'s
        (
            "abbrev pub t : {x : ℕ} → Eq x x → Eq x x → ℕ\nt p = go _ rfl\n  where\n  \
             go : (y : ℕ) → Eq («use» _ p) y → Eq y y → ℕ\n  \
             go x rfl = λ (q : Eq («use» _ p) x). zero\n"
                .to_string(),
            "_ p) x",
        ),
        // a matched constructor has a field of the name: implicit, explicit, between operands
        (
            format!("{W}w1 : {{m : ℕ}} → Eq m m → W m → W m\n\n{F}f (w1 p d) = f {{m = _}} d\n"),
            "_} d",
        ),
        (
            format!("{W}w1 : (m : ℕ) → Eq m m → W m → W m\n\n{F}f (w1 _ p d) = f {{m = _}} d\n"),
            "_} d",
        ),
        (
            format!(
                "infixr 20 ◌∷◌\n{W}◌∷◌ : {{m : ℕ}} → Eq m m → W m → W m\n\n{F}\
                 f (p ∷ d) = f {{m = _}} d\n"
            ),
            "_} d",
        ),
        // the signature has the name twice: plainly, and behind a parenthesis
        (
            "abbrev pub f : {x : ℕ} → (p : Eq x x) → (x : ℕ) → Eq x («use» _ p) → Eq x x → ℕ\n\
             f p _ rfl = λ (q : Eq («use» _ p) («use» _ p)). zero\n"
                .to_string(),
            "_ p) («use»",
        ),
        (
            "abbrev pub f : {x : ℕ} → (p : Eq x x) → ((x : ℕ) → Eq x («use» _ p) → Eq x x → ℕ)\n\
             f p _ rfl = λ (q : Eq («use» _ p) («use» _ p)). zero\n"
                .to_string(),
            "_ p) («use»",
        ),
        // antt calls a tuple pattern's unnamed component `r₀`
        (
            format!(
                "{PR}abbrev f : {{r₀ : ℕ}} → (r : (m : ℕ) × Eq m m) → Eq (pr r) r₀ → Eq r₀ r₀ → ℕ\n\
                 f (_ , p) rfl = λ (q : Eq («use» _ p) («use» _ p)). zero\n"
            ),
            "_ p) («use»",
        ),
    ];
    for (text, at) in texts {
        let (_, a) = ask(&format!("{K}{text}"), Some(at));
        let why = declined(&a).why();
        assert!(why.contains("the text here cannot name"), "{text}: {why}");
    }
}

#[test]
fn declined_a_variables_name_resolves_to_another_binder_than_the_elaborator_knew_it_by() {
    // (the `_` is the block's `x`; written there, `x` is the field)
    let text = format!(
        "{K}mod _ (x : ℕ) (p : Eq x x) where\n  pub data T : Type 0 where\n    \
         c : (x : T) → Eq («use» _ p) zero → T\n"
    );
    let (_, a) = ask(&text, Some("_ p) zero"));
    let why = declined(&a).why();
    assert!(why.contains("would mean something else"), "{why}");
}

#[test]
fn declined_within_no_rounds_nothing_is_settled() {
    let (_, a) = ask_with("abbrev t : ℕ\nt = idf zero\n", Some("idf"), 0);
    assert_eq!(declined(&a).kind(), "budget");
}

/// How often, while `run` ran on this thread, the names at a blank came from the names noted, and how often from going through every binder
/// in scope. Asserts that no answer of the first kind differed from `Cx::writable_in`'s (`Cx::writable_at_levels` compares them in a test
/// build).
fn ways_to_the_names(run: impl FnOnce(antt_terms::StackBudget) + Send + 'static) -> (u64, u64) {
    antt_terms::with_large_stack(move |stack| {
        crate::elab::WAYS_TO_THE_NAMES.set((0, 0, 0));
        run(stack);
        let (noted, through_every_binder, differing) = crate::elab::WAYS_TO_THE_NAMES.get();
        assert_eq!(
            differing, 0,
            "of {noted} answers from the names noted, those that differ from writable_in's"
        );
        (noted, through_every_binder)
    })
}

/// Asks for every blank of the file, with no elaboration of edited text (`rounds: 0`), for the counts that the elaboration leaves. The answer
/// is dropped.
fn fill(path: &std::path::Path, text: &str, stack: antt_terms::StackBudget) {
    answer(&Request {
        path,
        text,
        at: None,
        limits: antt_terms::store::Limits::on(stack),
        natives: Default::default(),
        cache: None,
        rounds: 0,
    });
}

/// Under 500 `let`s every blank's names come from the names noted, never from going through every binder in scope.
#[test]
fn a_blank_under_many_lets_looks_at_its_own_telescope_alone() {
    const N: u64 = 500;
    let lets: String = (1..=N)
        .map(|i| format!("  let x{i} = idf x{} in\n", i - 1))
        .collect();
    let text = format!("{PRE}f : ℕ → ℕ\nf x0 =\n{lets}  x{N}\n");
    let (noted, through_every_binder) =
        ways_to_the_names(move |stack| fill(super::scratch_path(), &text, stack));
    assert!(
        noted >= N && through_every_binder == 0,
        "{noted} from the names noted, {through_every_binder} by going through every binder in scope"
    );
}

/// Over `lib` and the accepted fixtures every answer from the names noted is `Cx::writable_in`'s, and more than 1,000 come from the names
/// noted.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn the_names_noted_are_those_of_the_binders_in_scope() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files: Vec<(bool, std::path::PathBuf)> = Vec::new();
    let mut dirs = vec![
        (true, root.join("lib/src")),
        (false, root.join("fixtures/surface/accept")),
    ];
    while let Some((of_lib, dir)) = dirs.pop() {
        for e in std::fs::read_dir(dir).expect("a directory") {
            let p = e.expect("an entry").path();
            if p.is_dir() {
                dirs.push((of_lib, p));
            } else if p.extension().is_some_and(|x| x == "antt") {
                files.push((of_lib, p));
            }
        }
    }
    files.sort();
    assert!(files.len() > 200, "{} files", files.len());
    let (noted, through_every_binder) = ways_to_the_names(move |stack| {
        for (of_lib, p) in &files {
            let text = std::fs::read_to_string(p).expect("readable");
            fill(
                if *of_lib { p } else { super::scratch_path() },
                &text,
                stack,
            );
        }
    });
    println!(
        "{noted} from the names noted, {through_every_binder} by going through every binder in scope"
    );
    assert!(noted > 1_000, "only {noted} came from the names noted");
}
