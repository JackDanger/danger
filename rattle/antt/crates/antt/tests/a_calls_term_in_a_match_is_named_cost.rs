// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The question whether a clause holds costs little where its right side holds a large term of a tactic's call.

use antt_elab::session::{DeclReport, Status, check_file};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data P : Type 0 where
  ok : P

both : P → P → P
both a b = a

under : (P → P) → P
under f = f ok

abbrev same : (i : 𝕀) → Type 0 [ i = 0 ↦ P | i = 1 ↦ P ]
same i = P

";

/// Each text declares `t`. `CALL x` is a call whose term applies a chain of lemmas to `x`.
const TEXTS: [&str; 14] = [
    "t : ℕ → P → P\nt zero p = CALL p\nt (suc n) p = p\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = CALL (t n p)\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = let h = t n p in CALL h\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = let h = both p (t n p) in CALL h\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = CALL (both (t n p) (t n ok))\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = let h = both p p in CALL h\n",
    "t : ℕ → P → P\nt = elim [ zero ↦ λ p. p | suc (n → h) ↦ λ p. CALL (h p) ]\n",
    "t : ℕ → P → P\nt n p = elim n [ suc zero ↦ CALL p | _ ↦ p ]\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = t n (CALL p)\n",
    // (in a check that waits for its type, and in a term that does)
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = (λ (A : Type 0) (x : A) (e : A → P). e x) _ (CALL p) (λ (x : P). x)\n",
    "data Q : P → Type 0 where\n  q : (p : P) → Q p\n\nabbrev F : ℕ → Type 0\nF zero = P\nF (suc _) = ℕ\n\nat : {n : ℕ} → F n → Id ℕ n zero → P\nat x e = ok\n\nt : ℕ → P → P\nt zero p = p\nt (suc n) p = at (both p (CALL p)) refl\n",
    // (a call with no task of its own)
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = CALL (elim n [ zero ↦ p | suc _ ↦ ok ])\n",
    "t : ℕ → P → P\nt n p = go n\n  where\n    go : ℕ → P\n    go zero = CALL p\n    go (suc m) = p\n",
    "mutual\n  t : ℕ → P → P\n  t zero p = p\n  t (suc n) p = CALL (u n p)\n\n  u : ℕ → P → P\n  u zero p = p\n  u (suc n) p = t n p\n",
];

/// Reads `of` from the report on `t`, with so many lemmas, each of which uses the one before twice.
fn read<T: Send + 'static>(text: &str, lemmas: usize, of: fn(&DeclReport) -> T) -> T {
    let lemma = |k: usize| {
        let before = k - 1;
        format!("let g{k} : P → P = λ x. under (λ y. both (g{before} x) (g{before} y)) in ")
    };
    let chain: String = (1..=lemmas).map(lemma).collect();
    let (before, after) = text.split_once("CALL ").unwrap_or((text, ""));
    let argument = match after.starts_with('(') {
        true => {
            let mut open = 0;
            let mut closes = |c| {
                open += i32::from(c == '(') - i32::from(c == ')');
                open == 0
            };
            after.find(&mut closes).expect("it is closed") + 1
        }
        false => 1,
    };
    let (x, after) = after.split_at(argument);
    let text = format!(
        "{HEAD}{before}rw same ((let g0 : P → P = λ x. both x x in {chain}g{lemmas}) {x}){after}"
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Admitted, "{text}{t:?}");
        of(t)
    })
}

/// Compared by their values, two copies of the term cost twice as much with each lemma.
#[test]
fn a_longer_chain_of_lemmas_costs_in_proportion() {
    for text in TEXTS {
        let steps = |lemmas| read(text, lemmas, |t| t.steps.kernel + t.steps.elaboration);
        let (short, long) = (steps(12), steps(24));
        assert!(long < 2 * short, "{short}, then {long}: {text}");
    }
}

#[test]
fn only_a_large_term_in_a_match_gets_a_name() {
    let named = |text, lemmas| read(text, lemmas, |t| t.auxiliary.len());
    let lemma = "t : ℕ → P → P\nt n p = CALL p\n";
    let flat = "t : ℕ → P → P\nt n p = elim n [ zero ↦ CALL p | suc _ ↦ p ]\n";
    assert_eq!(named(TEXTS[0], 12), named(TEXTS[0], 1) + 1);
    assert_eq!(named(lemma, 12), named(lemma, 1));
    assert_eq!(named(flat, 12), named(flat, 1));
}

/// The term is well typed only at the value of `m`, which rests on the recursive call. So it stays where it is.
#[test]
fn a_term_that_needs_the_value_of_a_let_gets_no_name() {
    let text = "abbrev S : ℕ → Type 0\nS zero = ℕ\nS (suc _) = P\n\nat : (m : ℕ) → S m → P\nat m x = ok\n\n\
        t : ℕ → P → ℕ × P\nt zero p = (zero, p)\nt (suc n) p = let m = suc (t n p).0 in (m, CALL (at m p))\n";
    let named = |lemmas| read(text, lemmas, |t| t.auxiliary.len());
    assert_eq!(named(8), named(1));
}

/// The name comes when the body has been read, so a check waits for its type as it does around a small term (s4 §4.5, condition 3).
#[test]
fn a_check_waits_as_it_does_around_a_small_term() {
    let text = "via : {A B : Type 0} → (A → B → P) → A → B → P\nvia f a b = f a b\n\nt : ℕ → P × P → P → P\nt zero u p = p\n\
        t (suc n) u p = via (λ r s. (let q : P = (let h : P = CALL p in r).0 in s).0) u u\n";
    read(text, 1, |_| ());
    read(text, 12, |_| ());
}

#[test]
fn the_name_stays_out_of_rws_words() {
    let names = |t: &DeclReport| t.auxiliary.iter().map(|it| it.name.to_string()).collect();
    let names: Vec<String> = read(TEXTS[0], 12, names);
    assert!(
        names.iter().any(|it| it.ends_with("t.@call-1")),
        "{names:?}"
    );
    let long = format!("{}p{}", "both p (".repeat(45), ")".repeat(45));
    let text = format!(
        "{HEAD}abbrev f : ℕ → P → P\nf zero p = rw same ({long})\nf (suc n) p = p\n\n\
        t : (p q : P) → Path P (under (λ _. p)) q → Path P (f zero p) p\nt p q e = rw e\n"
    );
    let said = antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&text, stack);
        let t = checked.decls.last().expect("t");
        format!("{:?}", t.errors)
    });
    assert!(
        said.contains("looked inside") && !said.contains("@call"),
        "{said}"
    );
}
