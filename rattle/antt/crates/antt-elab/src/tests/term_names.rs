// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a host asks of a term in its own text, with no session: the names that the term binds and mentions
//! ([`names_in_term`]), and its tokens ([`tokens_in_term`]). The plug-ins are the two guests of [`super::extent`].

use super::extent::{TEXTS, both};
use crate::plugin::{
    MentionKind, Refusal, TermNames, WithPlugins, names_in_term, syntax_of_the_header,
    term_as_read, tokens_in_term, use_tree_as_read, uses_in_term_with,
};
use crate::scope::{ResKind, Resolution};
use crate::session::entry::{BoundBy, Entry, GuestScope, ImportLine, PatternVariable};
use crate::session::{CheckOptions, MemoryModules, TEXT_MODULE, check_with};
use crate::span::Span;
use crate::token::{Guests, TokIx, TokKind, Trivium};
use antt_terms::StackBudget;
use std::collections::BTreeSet;

const HEADER: &str = "from Words.Nat use ℕ, zero, suc, ◌+◌\nfrom Words.Say use syntax ⟪◌⟫\n\n";

/// [`names_in_term`] of the stretch `at` of `src`, with the syntax of [`HEADER`] in force.
fn names_at(src: &str, at: Span) -> Result<TermNames, Refusal> {
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let guests = Guests::new(&guests, StackBudget::UNLIMITED);
    names_in_term(src, at, &syntax, guests)
}

/// `term` binds `bound`, each written `name|scope`, with a `?` in front if its `in_pattern` is set. It mentions `mentioned`, each
/// followed by `^` and the number of its binder among `bound`, if it has one, and by its kind, if that is not `Name`.
#[track_caller]
fn says(term: &str, bound: &[&str], mentioned: &str) {
    let found = names_at(term, Span::new(0, term.len()))
        .unwrap_or_else(|r| panic!("{term}: {}", r.message.finding()));
    let binds: Vec<String> = (found.bound.iter())
        .map(|b| {
            let mark = if b.in_pattern { "?" } else { "" };
            format!("{mark}{}|{}", b.name, b.scope.text(term))
        })
        .collect();
    let mentions: Vec<String> = (found.mentioned.iter())
        .map(|m| {
            let binder = m.binder.map_or(String::new(), |at| {
                let n = found.bound.iter().position(|b| b.at == at);
                format!("^{}", n.expect("a binder of the term"))
            });
            let kind = match m.kind {
                MentionKind::Name => "",
                MentionKind::Path { rooted: false } => ":path",
                MentionKind::Path { rooted: true } => ":rooted",
                MentionKind::Level => ":level",
            };
            format!("{}{binder}{kind}", m.name)
        })
        .collect();
    assert_eq!(
        (binds, mentions.join(" ")),
        (
            bound.iter().map(|b| b.to_string()).collect(),
            mentioned.to_string()
        ),
        "{term}"
    );
}

#[test]
fn the_leading_binders_are_those_of_the_arguments() {
    for (term, wanted) in [
        (
            "λ x _ {y} (u _ : A) (p, q). (λ ((r, s) : B) a_b. ((λ record { f = t } z. e)))",
            "x _ u _ _ _ a_b _ z",
        ),
        ("(λ x. e) a", ""),
        ("λ x. let y = x in λ z. e", "x"),
    ] {
        let found = names_at(term, Span::new(0, term.len())).expect(term);
        let text = |at: &Option<Span>| at.map_or("_", |at| at.text(term));
        let leading = Vec::from_iter(found.leading.iter().map(text));
        assert_eq!(leading.join(" "), wanted, "{term}");
        let is_bound = |at: &Span| found.bound.iter().any(|b| b.at == *at);
        assert!(found.leading.iter().flatten().all(is_bound), "{term}");
    }
}

#[test]
fn each_form_binds_as_far_as_it_reaches() {
    says(
        "λ x _ {y} {z = w} (u v : A x u) (p, (q, _)). e",
        &[
            "x| _ {y} {z = w} (u v : A x u) (p, (q, _)). e",
            "y| {z = w} (u v : A x u) (p, (q, _)). e",
            "w| (u v : A x u) (p, (q, _)). e",
            "u| (p, (q, _)). e",
            "v| (p, (q, _)). e",
            "p|. e",
            "q|. e",
        ],
        "A x^0 u e",
    );
    says(
        "(x : A) {y : B x} [ φ ] (_ : C) → D",
        &["x| {y : B x} [ φ ] (_ : C) → D", "y| [ φ ] (_ : C) → D"],
        "A B x^0 φ C D",
    );
    // a Σ binder's names reach to the end of its sequence, and no further
    says(
        "f ((x y : A) × B x) x",
        &["x| × B x", "y| × B x"],
        "f A B x^0 x",
    );
    says("(x : A) × B x → x", &["x| × B x"], "A B x^0 x");
    says("let x : T x = v x in b x", &["x| in b x"], "T x v x b x^0");
    says("let (a, b) = a in b", &["a| in b", "b| in b"], "a b^1");
    says(
        "(i : 𝕀) → A [ i = 0 ↦ a i ]",
        &["i| → A [ i = 0 ↦ a i ]"],
        "A i^0 a i^0",
    );
    says(
        "com r s (i. A i) i [ i = 0 ↦ j. u j | (∀ k. k = j) ∨ φ ∧ ψ ↦ _. j ]",
        &["i|. A i", "j|. u j", "k|. k = j"],
        "r s A i^0 i i u j^1 ∀ k^2 j ∨ φ ∧ ψ j",
    );
    says("coe r s (i. i) i", &["i|. i"], "r s i^0 i");
    says("hcom r s a [ φ ↦ j. j ]", &["j|. j"], "r s a φ j^0");
    // a formula by itself, a proof's type, a system that stands first
    says(
        "λ i. f (i = 0) [ ∀ j. j = i ] [ i = 1 ↦ i ]",
        &["i|. f (i = 0) [ ∀ j. j = i ] [ i = 1 ↦ i ]", "j|. j = i"],
        "f i^0 ∀ j^1 i^0 i^0 i^0",
    );
    says("[ φ ↦ a ]", &[], "φ a");
}

#[test]
fn a_list_mentions_its_two_names() {
    says("f [ a, b ]", &[], "f ◌∷◌ a b []");
    says(
        "λ []. elim x [ [ y ] ↦ [ y ] ]",
        &["[]|. elim x [ [ y ] ↦ [ y ] ]", "?y| ↦ [ y ]"],
        "x ◌∷◌ []^0 ◌∷◌ y^1 []^0",
    );
}

#[test]
fn a_do_block_binds_to_its_end_and_mentions_its_two_operators() {
    says(
        "do x ← f x ; g x ; let y = x ; (a, b) ← y ; h a",
        &[
            "x| ; g x ; let y = x ; (a, b) ← y ; h a",
            "y| ; (a, b) ← y ; h a",
            "a| ; h a",
            "b| ; h a",
        ],
        "◌>>=◌ f x ◌>>◌ g x^0 x^0 ◌>>=◌ y^1 h a^2",
    );
    says("k do\n  x ← m\n  x\n", &["x|\n  x"], "k ◌>>=◌ m x^0");
    says(
        "do (x : A x) ← x ; {y} ← y ; _ ← x ; let (a, b) : T a = a ; (do z ← b ; z) ; z",
        &[
            "x| ; {y} ← y ; _ ← x ; let (a, b) : T a = a ; (do z ← b ; z) ; z",
            "y| ; _ ← x ; let (a, b) : T a = a ; (do z ← b ; z) ; z",
            "a| ; (do z ← b ; z) ; z",
            "b| ; (do z ← b ; z) ; z",
            "z| ; z",
        ],
        "A x ◌>>=◌ x ◌>>=◌ y ◌>>=◌ x^0 T a a ◌>>◌ ◌>>=◌ b^3 z^4 z",
    );
    // the two mean what they mean where the block begins
    says(
        "λ ◌>>◌. do ◌>>=◌ ← m ; a ; x ← b ; c",
        &[
            "◌>>◌|. do ◌>>=◌ ← m ; a ; x ← b ; c",
            "◌>>=◌| ; a ; x ← b ; c",
            "x| ; c",
        ],
        "◌>>=◌ m ◌>>◌^0 a ◌>>=◌ b c",
    );
}

/// A nested action binds nothing that a text names. In a `do` block its `←` mentions `◌>>=◌`, which means what it means where the block begins. Outside one
/// `(← e)` is a tactic's list, and its `←` a word by itself, as before.
#[test]
fn a_nested_action_mentions_the_blocks_operator_and_binds_nothing() {
    says("do f (← a) (← g (← b))", &[], "f ◌>>=◌ a ◌>>=◌ g ◌>>=◌ b");
    says(
        "do x ← f (← x) ; g x (← x)",
        &["x| ; g x (← x)"],
        "◌>>=◌ f ◌>>=◌ x g x^0 ◌>>=◌ x^0",
    );
    says(
        "λ ◌>>=◌. do ◌>>=◌ ← m ; f (← a)",
        &["◌>>=◌|. do ◌>>=◌ ← m ; f (← a)", "◌>>=◌| ; f (← a)"],
        "◌>>=◌^0 m f ◌>>=◌^0 a",
    );
    says("rw (← e) t", &[], "rw ← e t");
}

#[test]
fn in_a_cases_left_side_a_name_binds_or_not_by_the_scope() {
    says(
        "elim n as P [ zero ↦ n | suc (m → h) ↦ h m | c {k} {j = suc i} (x, _) N.d ↦ k j i x ]",
        &[
            "?zero| ↦ n",
            "?suc| ↦ h m",
            "m| ↦ h m",
            "h| ↦ h m",
            "?c| ↦ k j i x",
            "k| ↦ k j i x",
            "?suc| ↦ k j i x",
            "?i| ↦ k j i x",
            "?x| ↦ k j i x",
        ],
        "n P n h^3 m^2 N.d:path k^5 j i^7 x^8",
    );
    says(
        "elim [ x ∷ xs ↦ xs ]",
        &["?x| ↦ xs", "?∷| ↦ xs", "?xs| ↦ xs"],
        "xs^2",
    );
}

#[test]
fn what_a_mention_is() {
    // each word of a sequence by itself, whatever operators and tactics there may be
    says(
        "λ ⟨◌⟩ a. ⟨ a ⟩ + ⟨◌⟩",
        &["⟨◌⟩| a. ⟨ a ⟩ + ⟨◌⟩", "a|. ⟨ a ⟩ + ⟨◌⟩"],
        "⟨ a^1 ⟩ + ⟨◌⟩^0",
    );
    says(
        "λ h. rw (← e, g) at h",
        &["h|. rw (← e, g) at h"],
        "rw ← e g at h^0",
    );
    says("λ at. rw e at h", &["at|. rw e at h"], "rw e at^0 h");
    // a dotted name whole, held to the binders by its first name
    says(
        "λ p A. p.fst A.b.c package.A.b q.0",
        &[
            "p| A. p.fst A.b.c package.A.b q.0",
            "A|. p.fst A.b.c package.A.b q.0",
        ],
        "p.fst^0:path A.b.c^1:path A.b:rooted q.0:path",
    );
    says("λ «in». «in» «λ».x", &["in|. «in» «λ».x"], "in^0 λ.x:path");
    says(
        "f {ℓ ⊔ (k + 1 + 1)} (Type ℓ) (Type _)",
        &[],
        "f ℓ:level k:level ℓ:level",
    );
    // after `unfold`, a definition
    says(
        "λ f. unfold f M.g in f",
        &["f|. unfold f M.g in f"],
        "f M.g:path f^0",
    );
    // the nearest binder; and of two in one telescope, which the scope checker refuses, the later
    says("λ x. (λ x. x) x", &["x|. (λ x. x) x", "x|. x"], "x^1 x^0");
    says("λ x x. x", &["x| x. x", "x|. x"], "x^1");
}

#[test]
fn what_is_left_out() {
    let term = "λ x. record { x = (r).x ; y = g {x = x} ?x _ {! x !} }";
    says(
        term,
        &[&format!("x|{}", &term["λ x".len()..])],
        "r g x^0 x^0",
    );
    // a string of this guest's may hold its closer, so the plug-in has been asked where the use ends
    let term = "λ x. f -- x\n  {- x -} \"x\" ⟪ x \"⟫ x\" ⟫ x";
    says(term, &[&format!("x|{}", &term["λ x".len()..])], "f x^0");
}

#[test]
fn a_long_telescope_costs_its_length() {
    let term = format!("{}→ A", "(x : A) (y : A) ".repeat(100_000));
    let watch = super::OnCpu::start();
    let found = names_at(&term, Span::new(0, term.len())).expect("parses");
    assert_eq!(
        (found.bound.len(), found.mentioned.len()),
        (200_000, 200_001)
    );
    // (with a walk over the binders in scope at each `A`, 20,000,000,000 comparisons)
    let took = watch.elapsed();
    assert!(
        took < std::time::Duration::from_secs(5),
        "[needs a calm machine] {took:?}"
    );
}

/// The definitions that the terms of [`the_walk_and_the_scope_checker_agree`] name.
const DEFINITIONS: &str = "\
f : ℕ → ℕ
f = λ n. n

B : ℕ → Type 0
B = λ n. ℕ

infixl 1 ◌>>=◌ ◌>>◌
◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ
m >>= k = k m

◌>>◌ : ℕ → ℕ → ℕ
m >> n = n

";

/// Terms that the scope checker accepts after [`HEADER`] and [`DEFINITIONS`], with a level parameter `ℓ`. (Few of them type-check: only their names matter.)
const TERMS: [&str; 33] = [
    "λ x. λ x. x",
    "λ x. f ((λ x. x) x) + x",
    "(x : ℕ) {y : B x} (z w : B (x + y)) → B (x + z)",
    "λ x. (x : B x) → B x",
    "λ x (y : B x) {z} {u = v} (a, (b, _)). x + y + z + v + a + b",
    "λ x. f ((x y : B x) × B (x + y)) + x",
    "(x : ℕ) × B x → ℕ",
    "λ x. let x : B x = f x in f x",
    "λ p. let (a, b) = p in a + b + p.fst + p.0",
    "λ n m. elim n as (λ n. B n) [ zero ↦ m | suc (suc (m → h)) ↦ h + m + n ]",
    "λ n. elim [ zero ↦ n | suc n ↦ elim n [ zero ↦ n | Words.Nat.suc {k} ↦ k + n ] ]",
    "λ x. do y ← f x ; f y ; let z = y ; (a, x) ← z ; a + x + y",
    "λ x. f do\n    x ← f x\n    f x\n    x",
    "λ x. do (x : B x) ← x ; {y} ← x ; _ ← y ; let (a, x) : B x = x ; (do x ← a ; x) ; x",
    "λ x. x + ⟪ x \"x ⟫\" ⟫ + x",
    "λ a i. hcom 0 i a [ i = 0 ↦ j. f j | (∀ k. k = i) ∨ (i = 1) ↦ i. f i ]",
    "λ a i. com i 1 (i. B i) a [ i = 0 ↦ _. i ] + coe 0 i (j. B j) i",
    "(i j : 𝕀) (φ : 𝔽) [ φ ] → ℕ [ i = 0 ↦ f i | φ ∧ (j = i) ↦ zero ]",
    "λ i. f (i = 0) [ ∀ j. j = i ] [ i = 1 ↦ i ]",
    "λ ⟨◌⟩ a. f ⟨◌⟩ + a",
    "λ h. rw (← h, f) (f h)",
    "λ h g. rw h at g",
    "λ x. Type (ℓ ⊔ (ℓ + 1)) → f {ℓ} x",
    "λ x. record { x = x.x ; f = f {x = x} ?x _ {! x !} }",
    "λ x y. f (record { y : B x ; x : B y ; 0 : B x ; z : B x }) + x + y",
    "λ x. λ record { x = y ; y = (x, z) }. let record { z = x ; 0 = _ } = x + y + z in x + y + z",
    "λ x. do record { x = y } ← f x ; let record { y = x } = y ; x + y",
    "λ x. λ (y, record { x = z ; y = record { z = x } }). x + y + z",
    "λ x y. λ ((x, z) : B x y) (record { y = w } : B x z). w + x + y + z",
    "λ x. do ((x, y) : B x) ← f x ; x + y",
    "λ «in». «in» + f «in»",
    "λ Words f. f (package.Words.Nat.suc Words) + Words.fst + f Words.Nat.zero",
    "λ x. V x x x x + vin x x x + vproj x x x + in_s x + out_s x",
];

/// Terms in which a name is read by a rule of its own, and not as the binders' scopes say.
const BY_RULES_OF_THEIR_OWN: [&str; 2] = [
    "λ f. unfold f in f zero",
    "λ ◌>>◌. do ◌>>=◌ ← zero ; zero ; x ← zero ; x",
];

/// The scope checker's table of what each name of `src` means.
fn resolutions(src: &str) -> Vec<Resolution> {
    let src = src.to_string();
    super::with_large_stack(move |stack| {
        let texts = TEXTS.map(|(name, text)| (name.to_string(), text.to_string()));
        let behind = super::plugin::behind(texts.into_iter().collect());
        let mut resolve = WithPlugins::new(behind, both()).expect("each root is a library");
        let opts = CheckOptions {
            record_info: true,
            ..CheckOptions::on(stack)
        };
        let checked = check_with(&src, TEXT_MODULE, &mut resolve, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let refused: Vec<String> = (checked.decls.iter().flat_map(|d| &d.errors))
            .filter(|e| e.kind == crate::elab::error::ElabErrorKind::Scope)
            .map(|e| e.message.finding())
            .collect();
        assert_eq!(refused, [""; 0], "the scope checker refuses these");
        checked.resolutions
    })
}

/// The terms stand in one file, so [`names_in_term`] and the scope checker read the same places. For each term its binders, its
/// mentions' binders and its free names are held against the scope checker's table. For [`TERMS`] the binders' scopes alone must also
/// give each mention's binder.
#[test]
fn the_walk_and_the_scope_checker_agree() {
    let mut src = format!("{HEADER}{DEFINITIONS}");
    let terms = (TERMS.iter().map(|t| (*t, true))).chain(BY_RULES_OF_THEIR_OWN.map(|t| (t, false)));
    let terms: Vec<(Span, bool)> = terms
        .enumerate()
        .map(|(k, (term, by_scopes))| {
            src += &format!("t{k} {{ℓ}} : ℕ\nt{k} = ");
            let from = src.len();
            src += term;
            src += "\n\n";
            (Span::new(from, from + term.len()), by_scopes)
        })
        .collect();
    let rows = resolutions(&src);
    let is_local = |r: &Resolution| matches!(r.kind, ResKind::Local(_));
    let own = rows
        .iter()
        .find(|r| is_local(r))
        .expect("a binder")
        .site
        .file;
    for (at, by_scopes) in terms {
        let term = at.text(&src);
        let found =
            names_at(&src, at).unwrap_or_else(|r| panic!("{term}: {}", r.message.finding()));
        let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
        let guests = Guests::new(&guests, StackBudget::UNLIMITED);
        let uses = uses_in_term_with(&src, at, &syntax, guests).expect("lexes");
        let rows: Vec<&Resolution> = (rows.iter())
            .filter(|r| at.covers(r.occurrence) && r.kind != ResKind::Hole)
            .filter(|r| !uses.iter().any(|u| u.whole.covers(r.occurrence)))
            .collect();
        let binds = |at: Span| {
            (rows.iter()).any(|r| is_local(r) && r.occurrence == at && r.site.span == at)
        };
        let leads_to_a_binder = |r: &Resolution| {
            r.site.file == own && r.site.span != r.occurrence && binds(r.site.span)
        };

        let mut theirs: Vec<Span> =
            (rows.iter().map(|r| r.occurrence).filter(|o| binds(*o))).collect();
        theirs.dedup();
        let ours: Vec<Span> = (found.bound.iter().map(|b| b.at).filter(|b| binds(*b))).collect();
        assert_eq!(ours, theirs, "{term}: the binders");
        for b in found.bound.iter().filter(|b| !binds(b.at)) {
            let row = rows.iter().find(|r| r.occurrence == b.at);
            assert!(
                b.in_pattern && row.is_some(),
                "{term}: `{}` does not bind",
                b.name
            );
        }

        let mut theirs: Vec<(u32, Span)> = (rows.iter().filter(|r| leads_to_a_binder(r)))
            .map(|r| (r.occurrence.start, r.site.span))
            .collect();
        theirs.dedup();
        let binder = |m: &crate::plugin::Mentioned| m.binder.filter(|b| binds(*b));
        // (the scope checker keeps no row for the `◌>>◌` of a `do` block, which no token stands for)
        let ours: Vec<(u32, Span)> = (found.mentioned.iter())
            .filter(|m| m.name != "◌>>◌" || m.at.text(&src) == "◌>>◌")
            .filter_map(|m| Some((m.at.start, binder(m)?)))
            .collect();
        assert_eq!(ours, theirs, "{term}: what is bound in the term");

        for r in rows
            .iter()
            .filter(|r| !binds(r.occurrence) && !leads_to_a_binder(r))
        {
            let free = (found.mentioned.iter())
                .any(|m| m.at.start == r.occurrence.start && binder(m).is_none());
            let in_a_pattern = found.bound.iter().any(|b| b.at == r.occurrence);
            assert!(
                free || in_a_pattern,
                "{term}: `{}` is given neither as free nor in a pattern",
                r.occurrence.text(&src)
            );
        }

        // (every free mention has a row in the scope checker's table, but for `◌>>◌` and the `←` in a tactic's list)
        for m in found.mentioned.iter().filter(|m| binder(m).is_none()) {
            let row = rows.iter().any(|r| r.occurrence.start == m.at.start);
            let has_none = ["◌>>◌", "←"].contains(&&*m.name);
            assert!(
                row || has_none,
                "{term}: the scope checker has no row for `{}`",
                m.name
            );
        }

        for m in found.mentioned.iter().filter(|_| by_scopes) {
            let mut around = (found.bound.iter())
                .filter(|b| binds(b.at) && b.name == m.head() && b.scope.covers(m.at));
            let rooted = m.kind == MentionKind::Path { rooted: true };
            let innermost = around.next_back().map(|b| b.at).filter(|_| !rooted);
            assert_eq!(binder(m), innermost, "{term}: `{}` by the scopes", m.name);
        }
    }
}

#[test]
fn a_term_that_does_not_parse_is_refused_in_the_parsers_words() {
    let src = "fn f()\n  requires { λ x. (x\n    + }\n";
    let at = Span::new(src.find('λ').unwrap(), src.rfind('}').unwrap());
    let refused = names_at(src, at).expect_err("a bracket is open");
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let place = crate::fmt::Place {
        column: 0,
        indent: 0,
    };
    let formatter =
        crate::fmt::format_term(src, at, &syntax, &guests, place, StackBudget::UNLIMITED);
    assert_eq!(Err(&refused), formatter.as_ref());
    assert!(at.covers(refused.at), "{refused:?}");
    // (the lexer's, and the guest's through it)
    let open = "f ⟪ \"";
    let refused = names_at(open, Span::new(0, open.len())).expect_err("a string is open");
    assert_eq!(refused.message.finding(), "this string is not closed");
    let outside = names_at(src, Span::new(0, src.len() + 1)).expect_err("no range");
    assert!(
        outside
            .message
            .finding()
            .contains("not a range of the text")
    );
}

#[test]
fn a_term_nested_deeper_than_the_stack_is_refused() {
    let refused = super::with_large_stack(|stack| {
        let term = format!("{}x{}", "(".repeat(4_000_000), ")".repeat(4_000_000));
        let guests = both();
        names_in_term(
            &term,
            Span::new(0, term.len()),
            &[],
            Guests::new(&guests, stack),
        )
    })
    .expect_err("too deep");
    assert!(
        refused.message.finding().starts_with("deep nesting"),
        "{refused:?}"
    );
}

#[test]
fn a_host_is_given_the_tokens_of_a_term() {
    let src = "fn f()\n  requires { -- a\n    «in» + M.x ⟪ a \"⟫\" ⟫ {- b -}\n    -- c\n  }\n";
    let at = Span::new(src.find('{').unwrap() + 1, src.rfind('}').unwrap());
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let guests = || Guests::new(&guests, StackBudget::UNLIMITED);
    let toks = tokens_in_term(src, at, &syntax, guests()).expect("lexes");
    let seen: Vec<(TokKind, &str, &str)> = (0..toks.len() as u32)
        .map(|t| {
            (
                toks.kind(TokIx(t)),
                toks.written(src, TokIx(t)),
                toks.text(src, TokIx(t)),
            )
        })
        .collect();
    use TokKind::{Eof, Name, QName, SyntaxBody, SyntaxClose, SyntaxOpen};
    assert_eq!(
        seen,
        [
            (Name, "«in»", "in"),
            (Name, "+", "+"),
            (QName, "M.x", "M.x"),
            (SyntaxOpen, "⟪", "⟪"),
            (SyntaxBody, " a \"⟫\" ", " a \"⟫\" "),
            (SyntaxClose, "⟫", "⟫"),
            (Eof, "", ""),
        ]
    );
    let comments = |trivia: &[Trivium]| -> Vec<&str> {
        (trivia.iter())
            .filter_map(|t| match t {
                Trivium::Comment(at) => Some(at.text(src)),
                Trivium::Blank(_) => None,
            })
            .collect()
    };
    assert_eq!(comments(toks.leading(TokIx(0))), ["-- a"]);
    assert_eq!(comments(toks.trailing(TokIx(5))), ["{- b -}"]);
    assert_eq!(comments(toks.leading(TokIx(6))), ["-- c"]);
    assert_eq!(toks.span(TokIx(6)), Span::at(at.end as usize));
    // the column is the host's, and line 0 is the one that `at` begins on
    assert_eq!((toks.toks[0].line, toks.toks[0].col), (1, 4));
    let outside = tokens_in_term(src, Span::new(0, src.len() + 1), &syntax, guests());
    assert!(outside.is_err_and(|r| r.message.finding().contains("not a range of the text")));
}

#[test]
fn a_host_is_given_a_term_as_it_is_read() {
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let guests = Guests::new(&guests, StackBudget::UNLIMITED);
    let read = |src: &str| term_as_read(src, Span::new(0, src.len()), &syntax, guests);
    use TokKind::{Name, Semi, SyntaxBody, SyntaxClose, SyntaxOpen, VClose, VOpen};
    let tokens = [
        (TokKind::Rw(crate::token::Rw::Do), "do"),
        (VOpen, ""),
        (Name, "x"),
        (Semi, ";"),
        (SyntaxOpen, "⟪"),
        (SyntaxBody, " a "),
        (SyntaxClose, "⟫"),
        (VClose, ""),
    ];
    for src in ["do x; ⟪ a ⟫", "do\n  x -- c\n  ⟪ a ⟫\n"] {
        let read = read(src).expect("parses");
        let seen: Vec<_> = read.iter().map(|it| (it.kind, &*it.text)).collect();
        assert_eq!(seen, tokens);
        assert_eq!(read[2].at.text(src), "x");
    }
    // what the formatter respells reads alike; an escape that it keeps does not
    let term = |src: &str| read(src).expect("parses");
    assert_eq!(term("f \"\\u{41}\" '"), term("f \"A\" «'»"));
    assert_ne!(term("package.a.x"), term("«package».a.x"));
    let tree = |src: &str| {
        use_tree_as_read(src, Span::new(0, src.len()), StackBudget::UNLIMITED).expect("a tree")
    };
    assert_eq!(tree("a.{b, c}"), tree("a.{\n  b, -- d\n  c,\n}"));
    assert_ne!(tree("a.{b}"), tree("package.a.{b}"));
    assert_ne!(tree("a.{}"), tree("package.a.{}"));
    assert_ne!(tree("a.*"), tree("a.«*»"));
    let refused = read("f\n  (x,)").expect_err("no term");
    assert_eq!(refused.at, Span::new(4, 5));
    // (behind a host's tab the first line's columns are not known, which matters only if the text goes on to another line)
    for (src, read) in [
        ("\tp = do a\n           b", false),
        ("\tp = do a; b\n", true),
    ] {
        let at = Span::new("\tp = ".len(), src.len());
        assert_eq!(
            term_as_read(src, at, &syntax, guests).is_ok(),
            read,
            "{src}"
        );
    }
    let outside = term_as_read("x", Span::new(0, 2), &syntax, guests);
    assert!(outside.is_err_and(|r| r.message.finding().contains("not a range of the text")));
}

/// Whether the declaration among `decls` that `at` stands in begins, after its marks, with the word `first`.
fn on_a_line_of(first: &str, decls: &[Span], at: Span, src: &str) -> bool {
    let marks = ["pub", "unfoldable"];
    (decls.iter().find(|d| d.covers(at))).is_some_and(|d| {
        let mut words = d.text(src).split_whitespace();
        words.find(|w| !marks.contains(w)) == Some(first)
    })
}

/// Whether that declaration is an import. A clause may begin with the name `from` too.
fn on_an_import_line(decls: &[Span], at: Span, src: &str) -> bool {
    let uses = |d: &Span| d.covers(at) && d.text(src).split_whitespace().any(|w| w == "use");
    on_a_line_of("use", decls, at, src)
        || (on_a_line_of("from", decls, at, src) && decls.iter().any(uses))
}

/// [`names_in_file`] and the scope checker read the accepted fixtures and antt's own library alike. Of each file: what binds is what the
/// scope checker's table has a binding row for; each mention's binder is the site of its row, where that lies in the file; what is
/// free has its site elsewhere; and the scopes alone give each mention's binder.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn the_walk_of_a_file_and_the_scope_checker_agree() {
    use crate::plugin::{BoundKind, names_in_file};
    super::with_large_stack(|stack| {
        let (mut read, mut wrong) = (0, Vec::new());
        // the files that are passed over: those that cannot be driven through an entry, and those that use a plug-in's syntax
        let (mut not_driven, mut with_syntax) = (0, 0);
        for path in super::print::files(&["fixtures/surface/accept", "lib/src"]) {
            let src = std::fs::read_to_string(&path).expect("read");
            let Some(driven) = super::entry::printed(&path, &src, stack, None, false) else {
                not_driven += 1;
                continue;
            };
            let none = crate::plugin::Plugins::default();
            let Ok(found) = names_in_file(&src, Guests::new(&none, stack)) else {
                with_syntax += 1;
                continue;
            };
            read += 1;
            let file = path
                .file_name()
                .expect("a file")
                .to_string_lossy()
                .into_owned();
            let mut say = |what: String| wrong.push(format!("{file}: {what}"));
            // (a projection's row comes from the elaborator; a hole binds nothing; a part is written otherwise than its operator's name)
            let rows: Vec<&Resolution> = (driven.resolved.iter())
                .filter(|r| !matches!(r.kind, ResKind::Hole | ResKind::Module | ResKind::Tactic))
                .collect();
            // (a name on a `use` line can stand at the very place at which its own file declares it)
            let own = rows
                .iter()
                .filter(|r| !on_an_import_line(&found.decls, r.occurrence, &src))
                .find(|r| r.site.span == r.occurrence)
                .map(|r| r.site.file);
            let binding =
                |r: &&&Resolution| Some(r.site.file) == own && r.site.span == r.occurrence;
            let mut theirs: Vec<Span> = rows.iter().filter(binding).map(|r| r.occurrence).collect();
            theirs.sort_by_key(|at| at.start);
            theirs.dedup();
            // (To the scope checker a name that an `open` line brings is another name for the field, and its rows lead there. Here the line
            // binds it.)
            let opened = |at: Span| {
                (found.names.bound.iter()).any(|b| b.at == at && b.kind == BoundKind::Opened)
            };
            let binds = |at: Span| {
                theirs.binary_search_by_key(&at.start, |b| b.start).is_ok() || opened(at)
            };
            // What a mention means in the file. A name in a pattern that turns out to be a constructor's binds nothing: a mention that has
            // it for its binder means what the name means outside, which the scopes tell ([`crate::plugin::Bound::in_pattern`]).
            let by_the_scopes = |m: &crate::plugin::Mentioned| {
                let level = m.kind == MentionKind::Level;
                let around = (found.names.bound.iter()).filter(|b| {
                    binds(b.at)
                        && b.name == m.head()
                        && b.scope.covers(m.at)
                        && (b.kind == BoundKind::Level) == level
                });
                // (variables first, a field among them; then, of scopes that lie in one another, the innermost begins last)
                let a_field = |b: &crate::plugin::Bound| {
                    (driven.resolved.iter())
                        .any(|r| r.occurrence == b.at && r.kind == ResKind::Field)
                };
                around
                    .max_by_key(|b| (b.kind == BoundKind::Variable || a_field(b), b.scope.start))
                    .map(|b| b.at)
            };
            let means = |m: &crate::plugin::Mentioned| match m.binder {
                Some(b) if !binds(b) => by_the_scopes(m),
                binder => binder,
            };
            for b in &found.names.bound {
                if !binds(b.at) && !b.in_pattern {
                    say(format!("`{}` at {} does not bind", b.name, b.at.start));
                }
            }
            (held_against_the_table(&found.names, &driven).into_iter()).for_each(&mut say);
            for at in &theirs {
                if !found.names.bound.iter().any(|b| b.at == *at) {
                    say(format!("`{}` at {} binds", at.text(&src), at.start));
                }
            }
            for r in rows
                .iter()
                .filter(|r| !binding(r) && r.kind != ResKind::OperatorPart)
            {
                let site = (Some(r.site.file) == own).then_some(r.site.span);
                // (a `use` line binds and mentions nothing; the `◌>>◌` of a `do` block stands where its statement begins)
                if on_an_import_line(&found.decls, r.occurrence, &src) {
                    continue;
                }
                let ours = (found.names.mentioned.iter())
                    .filter(|m| m.name != "◌>>◌" || m.at.text(&src) == "◌>>◌")
                    .find(|m| m.at.start == r.occurrence.start);
                let in_a_pattern = found.names.bound.iter().any(|b| b.at == r.occurrence);
                match ours {
                    Some(m) if means(m) == site => {}
                    // (what the `*` of a record's `open` line brings is bound nowhere in the text)
                    Some(m) if r.kind == ResKind::Field && means(m).is_none_or(opened) => {}
                    // (a path's row leads to what the whole path means, and its binder here is that of its first name)
                    Some(m) if matches!(m.kind, MentionKind::Path { .. }) && means(m).is_some() => {
                    }
                    // (a field's own name in the list of an `open` line is a label)
                    None if r.kind == ResKind::Field
                        && on_a_line_of("open", &found.decls, r.occurrence, &src) => {}
                    // (also in a `where` block, whose lines are not listed)
                    None if r.kind == ResKind::Field
                        && src[r.occurrence.end as usize..].starts_with(" as ") => {}
                    // (constructors that share a name have a row each)
                    Some(m)
                        if r.kind == ResKind::Con
                            && rows.iter().any(|o| {
                                o.occurrence == r.occurrence
                                    && (Some(o.site.file) == own).then_some(o.site.span) == means(m)
                            }) => {}
                    // (in a data type's own fields and indices the scope checker means an outer block's constructors, so the walk's has no row)
                    Some(m)
                        if r.kind == ResKind::Con
                            && on_a_line_of("data", &found.decls, r.occurrence, &src)
                            && rows.iter().filter(binding).any(|o| {
                                o.kind == ResKind::Con && Some(o.occurrence) == means(m)
                            }) => {}
                    None if in_a_pattern => {}
                    Some(m) => say(format!(
                        "`{}` at {}: {:?}, and the scope checker says {site:?} ({:?})",
                        m.name, m.at.start, m.binder, r.kind
                    )),
                    None => say(format!(
                        "`{}` at {} is not mentioned ({:?})",
                        r.occurrence.text(&src),
                        r.occurrence.start,
                        r.kind
                    )),
                }
            }
            for m in &found.names.mentioned {
                let rooted = m.kind == MentionKind::Path { rooted: true };
                let by_rules_of_its_own = rooted || m.name == "◌>>=◌" || m.name == "◌>>◌";
                if !by_rules_of_its_own && means(m) != by_the_scopes(m) {
                    say(format!(
                        "`{}` at {}: {:?}, and by the scopes {:?}",
                        m.name,
                        m.at.start,
                        m.binder,
                        by_the_scopes(m)
                    ));
                }
            }
            let mut upto = 0;
            for at in &found.decls {
                if at.start < upto {
                    say(format!(
                        "the declaration at {} begins before the last one ended",
                        at.start
                    ));
                }
                upto = at.end;
            }
        }
        assert_eq!(
            (not_driven, with_syntax),
            (0, 0),
            "every file is held against the table"
        );
        assert!(read > 600, "{read}");
        // (one of each kind of complaint in each file)
        let mut shown: Vec<&String> = Vec::new();
        for w in &wrong {
            let kind = |w: &str| {
                let file = w.split(':').next().unwrap_or_default().to_string();
                (
                    file,
                    w.rsplit(['(', ',']).next().unwrap_or_default().len(),
                    w.contains("scopes"),
                )
            };
            if !shown.iter().any(|s| kind(s) == kind(w)) {
                shown.push(w);
            }
        }
        shown.truncate(45);
        assert!(wrong.is_empty(), "{} of them:\n{shown:#?}", wrong.len());
    });
}

/// Where [`crate::session::entry::Built::pattern_variables`] parts from the scope checker's table: each name that it lists has a binding row, and of the names that
/// stand where a constructor's could ([`crate::plugin::Bound::in_pattern`]) it lists exactly those that have one.
fn held_against_the_table(may: &TermNames, driven: &super::entry::Driven) -> Vec<String> {
    let binding = (driven.resolved.iter())
        .filter(|r| matches!(r.kind, ResKind::Local(_)) && r.occurrence == r.site.span);
    let binds: BTreeSet<Span> = binding.map(|r| r.occurrence).collect();
    let listed = |by: &dyn Fn(BoundBy) -> bool| -> BTreeSet<Span> {
        (driven.bound.iter().filter(|v| by(v.by)).map(|v| v.at)).collect()
    };
    let matched = (may.bound.iter().filter(|b| b.in_pattern).map(|b| b.at))
        .filter(|at| binds.contains(at))
        .collect();
    let (all, ours) = (listed(&|_| true), listed(&|by| by == BoundBy::Match));
    (all.difference(&binds)
        .chain(ours.symmetric_difference(&matched)))
    .map(|at| format!("the pattern's name at {} (listed)", at.start))
    .collect()
}

/// `name:kind` of each, one after another.
fn kinds(bound: &[PatternVariable]) -> String {
    let each = bound.iter().map(|v| format!("{}:{:?}", v.name, v.by));
    each.collect::<Vec<_>>().join(" ")
}

#[test]
fn what_the_patterns_of_a_group_bind() {
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata V : Type 0 where\n  nil : V\n  cons : {n : ℕ} → ℕ → V → V\n\n\
               pattern abbrev one : ℕ\none = suc zero\n\nuno : ℕ\nuno = one\n\nrecord P : Type 0 where\n  a : ℕ\n  b : ℕ × ℕ\n\n\
               infixl 1 ◌>>=◌\n◌>>=◌ : ℕ × ℕ → (ℕ × ℕ → ℕ) → ℕ\nm >>= k = k m\n\n\
               f : {i j : ℕ} → ⦃c : ℕ⦄ → ℕ → ℕ × P → ℕ\n\
               f {i} {j = k} ⦃c⦄ one (zero, record { a = x; b = (_, y) }) = g x\n  where\n    g : ℕ → ℕ\n    g (suc uno) = uno\n    g «in» = «in»\n\
               f _ w = zero\n\n\
               len : V → ℕ\nlen = λ v. elim v [ nil ↦ zero | cons {n} _ (t → h) ↦ elim t [ nil ↦ h | cons {n = l} s (_ → _) ↦ s ] ]\n\n\
               t : ℕ × ℕ × ℕ → P → ℕ × ℕ → {e : ℕ} → ℕ\n\
               t = λ (p, _, q) record { a = r; b = (s, u) } ((v, w) : ℕ × ℕ) {e}. let (x, (y, _)) : ℕ × (ℕ × ℕ) = (p, (q, r)) in let record { a = z; .. } : P = record { a = s; b = (u, v) } in let o = z in do (c, d) ← (x, y); {! elim c [ zero ↦ d | h ↦ h ] !}\n\n\
               mod _ (A : elim zero as (λ _. Type 0) [ zero ↦ ℕ | suc p ↦ ℕ ]) where\n  mutual\n    ev : ℕ → ℕ\n    ev zero = zero\n    ev (suc e) = od e\n\n    od : ℕ → ℕ\n    od zero = zero\n    od (suc o) = ev o\n";
    super::with_large_stack(|stack| {
        let path = std::path::Path::new("Main.antt");
        let driven = super::entry::printed(path, src, stack, None, false).expect("it is driven");
        assert_eq!(driven.errors, []);
        assert_eq!(
            kinds(&driven.bound),
            "m:Match k:Match i:Pun k:Match c:Pun x:Match y:Match uno:Match in:Match w:Match n:Pun t:Field h:Hypothesis l:Match s:Match \
             p:Lambda q:Lambda r:Lambda s:Lambda u:Lambda v:Lambda w:Lambda x:Let y:Let z:Let c:Lambda d:Lambda h:Match p:Match e:Match o:Match"
        );
        let none = crate::plugin::Plugins::default();
        let may = crate::plugin::names_in_file(src, Guests::new(&none, stack)).expect("it parses");
        assert_eq!(held_against_the_table(&may.names, &driven), [""; 0]);
        // (with generated binders in the place of the written ones the kinds are the same, but that a label is no longer its variable's name)
        let twin = super::entry::printed(path, src, stack, None, true).expect("it is driven");
        let kind = |v: &PatternVariable| match v.by {
            BoundBy::Pun => (v.at, BoundBy::Match),
            by => (v.at, by),
        };
        assert_eq!(
            Vec::from_iter(twin.bound.iter().map(kind)),
            Vec::from_iter(driven.bound.iter().map(kind))
        );
    });
}

/// A host is told before it submits the group: a constructor's name that it has not lent binds. What it had antt read and then dropped is not listed.
#[test]
fn a_host_is_told_what_a_term_binds_in_its_scope() {
    let bound = |lent: &'static [&'static str]| {
        super::with_large_stack(move |stack| {
            let src =
                "elim [ so gone ↦ gone ] ; O → O ; elim [ so C::a ↦ so b | so b ↦ so b | x ↦ x ]";
            let text = "pub data C : Type 0 where\n  C::a b : C\n\npub data O : Type 0 where\n  so : C → O\n\npub d : C\nd = b\n";
            let files = [("L".to_string(), text.to_string())].into_iter().collect();
            let lines = [ImportLine::new("L", Span::default())];
            let opts = CheckOptions::on(stack);
            let mut entry =
                Entry::open("Mine", &lines, &mut MemoryModules(files), opts).expect("it opens");
            let mut names = crate::names::NameTable::unbranded(src);
            let uses = super::leaves(lent);
            let scope = GuestScope {
                uses,
                ..GuestScope::default()
            };
            let (mut g, mut from) = (entry.builder().group(&[], &[]), 0);
            let [_dropped, ty, body] = [0, 1, 2].map(|k| {
                let at = Span::new(from, from + src.split(';').nth(k).expect("three").len());
                from = at.end as usize + 1;
                (entry.term(&mut names, &mut g, at, &scope)).expect("it is read")
            });
            let f = names.given(&super::nm("f"), "host", Span::at(0));
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), Span::at(0));
            let built = g.function(f.expect("a name"), ty).expect("it closes");
            let bound = built.pattern_variables(&names);
            assert!(bound.iter().all(|v| v.at.text(src) == v.name));
            kinds(&bound)
        })
    };
    assert_eq!(bound(&["L.{O, so, C::a, b}"]), "x:Match");
    assert_eq!(bound(&["L.{O, so, b}"]), "C::a:Match x:Match");
    assert_eq!(bound(&["L.{O, so, C::a, d as b}"]), "b:Match x:Match");
}

/// What [`names_in_file`] says of a small file, which need not scope: where each declaration stands, of what kind each binder is, and how far
/// each reaches.
#[test]
fn the_names_of_a_file() {
    use crate::plugin::{BoundKind, names_in_file};
    let src = "from lib.M use x\n\nmod _ {ℓ} (A : Type ℓ) where\n  open r use f as g\n\n  pub id : A → A\n  id a = helper a x\n    where\n      helper : A → A\n      helper b = g b\n\nagain : A\nagain = id g ℓ\n\nmutual\n  even : N\n  even = odd\n\n  odd : N\n  odd = even\n";
    let none = crate::plugin::Plugins::default();
    let found = names_in_file(src, Guests::new(&none, StackBudget::UNLIMITED)).expect("it parses");
    let decls: Vec<&str> = found.decls.iter().map(|d| d.text(src)).collect();
    assert_eq!(
        decls,
        [
            "from lib.M use x",
            "mod _ {ℓ} (A : Type ℓ) where",
            "open r use f as g",
            "pub id : A → A",
            "id a = helper a x\n    where\n      helper : A → A\n      helper b = g b",
            "again : A",
            "again = id g ℓ",
            "even : N",
            "even = odd",
            "odd : N",
            "odd = even",
        ]
    );
    use BoundKind::{Declared, Level, Opened, Variable};
    let bound: Vec<(&str, BoundKind)> = (found.names.bound.iter())
        .map(|b| (b.name.as_str(), b.kind))
        .collect();
    assert_eq!(
        bound,
        [
            ("ℓ", Level),
            ("A", Variable),
            ("g", Opened),
            ("id", Declared),
            ("a", Variable),
            ("helper", Declared),
            ("b", Variable),
            ("again", Declared),
            ("even", Declared),
            ("odd", Declared),
        ]
    );
    // each mention, with the line on which its binder stands: none, if it is free in the file
    let line = |at: Span| 1 + src[..at.start as usize].matches('\n').count();
    let mentioned: Vec<(&str, usize, Option<usize>)> = (found.names.mentioned.iter())
        .map(|m| (m.name.as_str(), line(m.at), m.binder.map(line)))
        .collect();
    assert_eq!(
        mentioned,
        [
            ("ℓ", 3, Some(3)),
            ("r", 4, None),
            ("A", 6, Some(3)),
            ("A", 6, Some(3)),
            ("id", 7, Some(6)),
            // (a `where` block's function reaches the clause's right side, above it)
            ("helper", 7, Some(9)),
            ("a", 7, Some(7)),
            ("x", 7, None),
            ("A", 9, Some(3)),
            ("A", 9, Some(3)),
            ("helper", 10, Some(9)),
            ("g", 10, Some(4)),
            ("b", 10, Some(10)),
            // (past the block: what it declared is there, and what its header bound and its `open` line brought is not)
            ("A", 12, None),
            ("again", 13, Some(12)),
            ("id", 13, Some(6)),
            ("g", 13, None),
            ("ℓ", 13, None),
            // (the members of a `mutual` block reach one another)
            ("N", 16, None),
            ("even", 17, Some(16)),
            ("odd", 17, Some(19)),
            ("N", 19, None),
            ("odd", 20, Some(19)),
            ("even", 20, Some(16)),
        ]
    );
    // what is in scope at a place is what has the place in its scope
    let at = src.find("g b").expect("there");
    let around: Vec<&str> = (found.names.bound.iter())
        .filter(|b| b.scope.covers(Span::new(at, at + 1)))
        .map(|b| b.name.as_str())
        .collect();
    assert_eq!(around, ["ℓ", "A", "g", "id", "a", "helper", "b"]);
}

/// Each mention of `src` with the line on which it stands and that of its binder, if the file binds it.
fn mentions_by_line(src: &str) -> Vec<(String, usize, Option<usize>)> {
    let none = crate::plugin::Plugins::default();
    let found = crate::plugin::names_in_file(src, Guests::new(&none, StackBudget::UNLIMITED));
    let line = |at: Span| 1 + src[..at.start as usize].matches('\n').count();
    (found.expect("it parses").names.mentioned.iter())
        .map(|m| (m.name.clone(), line(m.at), m.binder.map(line)))
        .collect()
}

/// What the accepted texts show rarely or never, by the scope checker's rules as they are read (`Scoper::block_decls`, `mutual`, `where_block`,
/// `data`, `record_decl`, `named_spelled`).
#[test]
fn the_names_of_a_file_where_few_texts_go() {
    let binder = |src: &str, name: &str, line: usize| {
        let all = mentions_by_line(src);
        let found = all.iter().find(|m| m.0 == name && m.1 == line);
        found
            .unwrap_or_else(|| panic!("no `{name}` on line {line}: {all:?}"))
            .2
    };
    // a fixity line among a definition's lines does not end it: the level parameter reaches the clause, whose head is no variable
    let src = "◌+◌ {ℓ} : T ℓ\ninfixl 6 ◌+◌\na + b = Type ℓ\n";
    assert_eq!((binder(src, "ℓ", 3), binder(src, "+", 3)), (Some(1), None));
    // the constructors of a `mutual` block's data type reach the whole block
    let src = "mutual\n  f : B\n  f = b\n\n  data B : Type 0 where\n    b : B\n";
    assert_eq!(
        (binder(src, "b", 3), binder(src, "B", 2)),
        (Some(6), Some(5))
    );
    // an empty block ends where it begins
    let src = "x : T\nx = x\n\nmod _ where\n";
    assert_eq!(binder(src, "x", 2), Some(1));
    let none = crate::plugin::Plugins::default();
    let found = crate::plugin::names_in_file(src, Guests::new(&none, StackBudget::UNLIMITED));
    let found = found.expect("it parses");
    assert!(
        found
            .names
            .bound
            .iter()
            .all(|b| b.scope.start <= b.scope.end)
    );
    // a function of a `where` block does not reach the one before it
    let src =
        "h : N\nh = z\n\nf : N\nf = g h\n  where\n    g : N\n    g = h\n    h : N\n    h = g\n";
    assert_eq!(
        (
            binder(src, "h", 5),
            binder(src, "h", 8),
            binder(src, "g", 10)
        ),
        (Some(9), Some(1), Some(7))
    );
    // a variable hides a declared name that comes later: here a parameter, a constructor
    let src = "data D (x : N) : Type 0 where\n  x : D z\n  y : P x → D z\n";
    assert_eq!(binder(src, "x", 3), Some(1));
    // a field reaches the fields after it; the record's own name does not
    let src = "f : N\nR : N\n\nrecord R : Type 0 where\n  f : R\n  g : P f\n\nlast : R\n";
    assert_eq!(
        (
            binder(src, "R", 5),
            binder(src, "f", 6),
            binder(src, "R", 8)
        ),
        (Some(2), Some(5), Some(4))
    );
    // a path after `package.` means nothing of the file's
    let src = "lib : N\nlib = unfold package.lib.f in x\n";
    assert_eq!(binder(src, "lib.f", 2), None);
}

/// What Rattle wants the call for: the binders that a use of a plug-in's syntax in a file stands under are those whose scopes hold the use.
#[test]
fn the_binders_that_a_use_of_syntax_in_a_file_stands_under() {
    let src = format!(
        "{HEADER}\nmod _ {{ℓ}} (A : Type ℓ) where\n  open r use f as g\n\n  one : A → A\n  one a = λ b. ⟪ first ⟫\n\n  two : A\n  two = ⟪ second ⟫\n\nthree : N\nthree = ⟪ third ⟫\n"
    );
    let guests = both();
    let guests = Guests::new(&guests, StackBudget::UNLIMITED);
    let found = crate::plugin::names_in_file(&src, guests).expect("it parses");
    let uses = crate::plugin::uses_in_file_with(&src, guests).expect("it lexes");
    let under: Vec<Vec<&str>> = (uses.iter())
        .map(|u| {
            let around = found.names.bound.iter().filter(|b| b.scope.covers(u.whole));
            around.map(|b| b.name.as_str()).collect()
        })
        .collect();
    assert_eq!(
        under,
        [
            vec!["ℓ", "A", "g", "one", "a", "b"],
            vec!["ℓ", "A", "g", "one", "two"],
            vec!["one", "two", "three"],
        ]
    );
    // (and nothing that stands in a use is given)
    assert!(
        !found
            .names
            .mentioned
            .iter()
            .any(|m| ["first", "second", "third"].contains(&&*m.name))
    );
}
