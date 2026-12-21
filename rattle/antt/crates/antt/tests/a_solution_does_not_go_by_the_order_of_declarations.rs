// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a blank is solved to does not turn on the order of definitions that do not rest on each other.

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

data Box (A : Type 0) (n : A) : Type 0 where
  box : Box A n

data BoxT (A : Type 0) : Type 0 where
  box_t : BoxT A

";

/// Each definition's name, the one that it names, and its text.
const DEFINITIONS: &[(&str, &str, &str)] = &[
    (
        "g",
        "",
        "abbrev g : ℕ → ℕ → ℕ\ng a zero = a\ng a (suc k) = k\n",
    ),
    ("g2", "g", "abbrev g2 : ℕ → ℕ → ℕ\ng2 a q = g a q\n"),
    ("h", "", "abbrev h : ℕ → ℕ\nh zero = zero\nh (suc k) = k\n"),
    ("idf", "", "abbrev idf : ℕ → ℕ\nidf x = x\n"),
    ("k", "", "abbrev k : ℕ → ℕ\nk x = x\n"),
    ("two", "", "abbrev two : ℕ → ℕ → ℕ × ℕ\ntwo a b = (a, b)\n"),
    (
        "mk",
        "g",
        "abbrev mk : ℕ → ℕ → ℕ × ℕ\nmk a q = (g a q, a)\n",
    ),
    (
        "gr",
        "",
        "abbrev gr : ℕ → ℕ → ℕ × ℕ\ngr a zero = (a, a)\ngr a (suc k) = (k, a)\n",
    ),
    ("idr", "", "abbrev idr : ℕ × ℕ → ℕ × ℕ\nidr x = x\n"),
    (
        "Fam",
        "",
        "abbrev Fam : ℕ → ℕ → Type 0\nFam a zero = Box ℕ a\nFam a (suc k) = ℕ\n",
    ),
    ("IdT", "", "abbrev IdT : Type 0 → Type 0\nIdT A = A\n"),
];

/// What is tried, the definitions that are put in every order, and the text below them.
const SHAPES: &[(&str, &[&str], &str)] = &[
    ("a wrapper", &["g", "idf"], "\
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (idf m) → P m → ℕ
via P m x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (g a q) → P (g b q) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("the two meet at one head on the way", &["g", "idf", "k"], "\
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (k (idf m)) → P m → ℕ
via P m x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (idf (g a q)) → P (idf (g b q)) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("eliminators pile up on the other side", &["g", "g2", "h", "idf"], "\
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (idf m) → P m → ℕ
via P m x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (h (h (g2 a q))) → P (h (h (g2 b q))) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("two fields of one call", &["g", "two", "k"], "\
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (k ((two m zero).0)) → P m → ℕ
via P m x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ ((two zero (g a q)).1) → P ((two zero (g b q)).1) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("both unfold, and the other side is stuck", &["g", "h", "k"], "\
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (k (h (suc m))) → P m → ℕ
via P m x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (h (g a q)) → P (h (g b q)) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("at a record type", &["g", "mk", "idr"], "\
via : (P : ℕ × ℕ → Type 0) (m : ℕ × ℕ) → Box (ℕ × ℕ) (idr m) → P m → ℕ
via P m x p = zero

w : (P : ℕ × ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box (ℕ × ℕ) (mk a q) → P (mk b q) → ℕ
w P a b q e x p = via P _ x (rw e p)
"),
    ("types", &["IdT", "Fam"], "\
via : (P : Type 0 → Type 0) (M : Type 0) → BoxT (IdT M) → P M → ℕ
via P M x p = zero

w : (P : Type 0 → Type 0) (a b q : ℕ) → a ≡ b → BoxT (Fam a q) → P (Fam b q) → ℕ
w P a b q e x p = via P _ x (rw e p)

via2 : (P : Type 0 → Type 0) (M : Type 0) → IdT M → P M → ℕ
via2 P M x p = zero

w2 : (P : Type 0 → Type 0) (a b q : ℕ) → a ≡ b → Fam a q → P (Fam b q) → ℕ
w2 P a b q e x p = via2 P _ x (rw e p)
"),
    ("both come to blanks", &["g", "idf", "k"], "\
via : (P : ℕ → Type 0) (m n : ℕ) → idf m ≡ k n → Box ℕ n → P m → ℕ
via P m n r x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (g a q) → P (g b q) → ℕ
w P a b q e x p = via P _ _ refl x (rw e p)

via2 : (P : ℕ → Type 0) (m n : ℕ) → idf m ≡ k n → Box ℕ m → P n → ℕ
via2 P m n r x p = m

w2 : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (g a q) → P (g b q) → ℕ
w2 P a b q e x p = via2 P _ _ refl x (rw e p)
"),
    ("the other side is stuck on a blank", &["idf", "h"], "\
via : (P : ℕ → Type 0) (m n : ℕ) → idf m ≡ h n → Box ℕ n → P m → ℕ
via P m n r x p = m

w : (P : ℕ → Type 0) (a b : ℕ) → a ≡ b → Box ℕ a → P (h b) → ℕ
w P a b e x p = via P _ _ refl x (rw e p)
"),
    ("a blank of a cubical subtype", &["g", "mk", "idr"], "\
via : (i : 𝕀) (P : ℕ × ℕ → Type 0) (m : (ℕ × ℕ) [ i = 0 ∧ i = 1 ↦ (zero, zero) ]) → Box (ℕ × ℕ) (idr m) → P m → ℕ
via i P m x p = zero

w : (i : 𝕀) (P : ℕ × ℕ → Type 0) (a q : ℕ) → Box (ℕ × ℕ) (mk a q) → P (mk a q) → ℕ
w i P a q x p = via i P _ x p
"),
    ("under a face", &["g", "idf", "k"], "\
via : (P : ℕ → Type 0) (m : ℕ) (c : ℕ) → ((i : 𝕀) → ℕ [ i = 0 ↦ k (idf m) | i = 1 ↦ c ]) → P m → ℕ
via P m c x p = m

w : (P : ℕ → Type 0) (a b q c : ℕ) → a ≡ b → g a q ≡ c → P (g b q) → ℕ
w P a b q c e x p = via P _ c x (rw e p)

w2 : (P : ℕ → Type 0) (a b q c : ℕ) → a ≡ b → g a q ≡ c → P (g b q) → ℕ
w2 P a b q c e x p = via P _ c (λ i. x i) (rw e p)
"),
    ("blanks in the fields of a record", &["gr", "two"], "\
via : (P : ℕ → Type 0) (m n : ℕ) → Box (ℕ × ℕ) (two m n) → P m → ℕ
via P m n x p = m

w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box (ℕ × ℕ) (gr a q) → P (gr b q).0 → ℕ
w P a b q e x p = via P _ _ x (rw e p)
"),
    ("the two meet at one head, at a record type", &["g", "two", "idr"], "\
via : (m n : ℕ) → Box (ℕ × ℕ) (idr (two m n)) → ℕ
via m n x = m

w : (a q : ℕ) → Box (ℕ × ℕ) (two (g a q) a) → ℕ
w a q x = via _ _ x
"),
    ("both records hold blanks", &["g", "mk", "two"], "\
via : (m n k q : ℕ) → two m n ≡ mk k q → Box ℕ k → ℕ
via m n k q e x = m

w : (a q : ℕ) → Box ℕ a → ℕ
w a q x = via _ _ _ q refl x
"),
];

/// In these the order picks between spellings that convert.
const CONVERTIBLE_ALONE: &[&str] = &[
    "the two meet at one head on the way",
    "two fields of one call",
    "at a record type",
    "both come to blanks",
    "a blank of a cubical subtype",
    "the two meet at one head, at a record type",
    "both records hold blanks",
];

fn orders(names: &[&'static str]) -> Vec<Vec<&'static str>> {
    if names.is_empty() {
        return vec![vec![]];
    }
    let others = |k| [&names[..k], &names[k + 1..]].concat();
    (0..names.len())
        .flat_map(|k| orders(&others(k)).into_iter().map(move |rest| (k, rest)))
        .map(|(k, rest)| [vec![names[k]], rest].concat())
        .collect()
}

#[test]
fn every_order_gives_one_term() {
    let definition = |name: &str| DEFINITIONS.iter().find(|d| d.0 == name).expect("listed");
    for (what, names, below) in SHAPES {
        let mut terms = std::collections::BTreeSet::new();
        for order in orders(names) {
            let place = |name: &str| order.iter().position(|n| *n == name);
            if order.iter().any(|n| place(definition(n).1) > place(n)) {
                continue;
            }
            let above: Vec<&str> = order.iter().map(|n| definition(n).2).collect();
            let text = format!("{PRELUDE}{}\n{below}", above.join("\n"));
            terms.insert(antt_terms::with_large_stack(move |stack| {
                let checked = antt_elab::session::check_file(&text, stack);
                let views = antt_elab::report::kernel_views(&checked);
                for d in &checked.decls {
                    assert_eq!(
                        d.status,
                        antt_elab::session::Status::Admitted,
                        "{text}{d:?}"
                    );
                }
                let of_w = (views.into_iter().flatten()).filter(|v| v.name.contains(".w"));
                let bodies = of_w.flat_map(|v| v.auxiliaries).map(|it| it.2);
                bodies.collect::<Option<Vec<_>>>().expect("bodies")
            }));
        }
        assert!(terms.iter().all(|it| !it.is_empty()), "{what}");
        assert!(
            terms.len() == 1 || CONVERTIBLE_ALONE.contains(what),
            "{what}"
        );
    }
}
