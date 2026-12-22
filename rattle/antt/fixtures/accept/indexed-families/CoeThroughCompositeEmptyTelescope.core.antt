-- expect: accept
-- nf: throughComposite
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Rule 1 of docs/kernel/kan-data.md "Coercion" (coe through a formal composite, componentwise;
-- Cavallo–Harper Lemma 6.7) at a sort whose index telescope is EMPTY but whose declaration is
-- indexed elsewhere (the Tree of Tree | Forest): Tree is not plain, so hcom there is the value
-- fhcom and coe pushes through it; the component is a neutral tree, and total-space coercion of a
-- neutral at a sort with no indices is the very stuck head a coe written on that neutral leaves
-- (fcoe at an empty telescope steps away and there is no index for a tcoe to carry — CH's
-- coe ↦ fcoe (tcoe –) collapses to one former there). So the two orders below, coe of the
-- composite and the composite of the coe, have ONE normal form and `same` holds by reflexivity;
-- with two spellings of that stuck head (a `tcoe … ⟨⟩ t` inside, a `coe … t` outside) they would
-- be CH-equal terms the kernel could not identify, and the inner one would print in a form the
-- checker refuses as input. `tubes1`/`tubes2` are the same pair with live tubes under a dimension λ
-- (the tube's tcoe runs under its clause and binder).
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Tree (A : Type 0) : Type 0 | Forest : ℕ → Type 0 where
  node  : A → (n : ℕ) → Forest A n → Tree A
  fnil  : Forest A zero
  fcons : (n : ℕ) → Tree A → Forest A n → Forest A (suc n)

throughComposite : (L : Path (Type 0) ℕ ℕ) → Tree (L @ 0) → Tree (L @ 1)
throughComposite = λ L t. coe 0 1 (i. Tree (L @ i)) (hcom 0 1 (Tree (L @ 0)) [] t)

compositeOfCoe : (L : Path (Type 0) ℕ ℕ) → Tree (L @ 0) → Tree (L @ 1)
compositeOfCoe = λ L t. hcom 0 1 (Tree (L @ 1)) [] (coe 0 1 (i. Tree (L @ i)) t)

same : (L : Path (Type 0) ℕ ℕ) (t : Tree (L @ 0)) → Path (Tree (L @ 1)) (throughComposite L t) (compositeOfCoe L t)
same = λ L t. ⟨_⟩ (throughComposite L t)

tubes1 : (L : Path (Type 0) ℕ ℕ) (u : 𝕀 → Tree (L @ 0)) (x : 𝕀) → Tree (L @ 1)
tubes1 = λ L u (x : 𝕀). coe 0 1 (i. Tree (L @ i)) (hcom 0 1 (Tree (L @ 0)) [x = 0 ↦ j. u j | x = 1 ↦ j. u 0] (u 0))

tubes2 : (L : Path (Type 0) ℕ ℕ) (u : 𝕀 → Tree (L @ 0)) (x : 𝕀) → Tree (L @ 1)
tubes2 = λ L u (x : 𝕀). hcom 0 1 (Tree (L @ 1)) [x = 0 ↦ j. coe 0 1 (i. Tree (L @ i)) (u j) | x = 1 ↦ j. coe 0 1 (i. Tree (L @ i)) (u 0)] (coe 0 1 (i. Tree (L @ i)) (u 0))

sameTubes : (L : Path (Type 0) ℕ ℕ) (u : 𝕀 → Tree (L @ 0)) (x : 𝕀) → Path (Tree (L @ 1)) (tubes1 L u x) (tubes2 L u x)
sameTubes = λ L u (x : 𝕀). ⟨_⟩ (tubes1 L u x)
