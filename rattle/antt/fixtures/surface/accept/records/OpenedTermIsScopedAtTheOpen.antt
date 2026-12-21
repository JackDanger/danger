-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §2.2 "record" (open): the names in the value that an `open` opens are resolved once, where
-- the `open` stands. Whatever is bound later under one of those spellings, between the `open` and a use, does not capture
-- them: a clause's variable, a pattern's, a λ's, a `let`'s, a `where` function's, or an `open` in a later block that hides a
-- name of the prelude. Each `chk` would fail if the value were read at the use: reject/records/OpenedTermIsNotReadAgainAtAUse is one of them so stated.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)

abbrev fst' : ℕ → ℕ → ℕ
fst' a b = a

abbrev snd' : ℕ → ℕ → ℕ
snd' a b = b

record Ops (A : Type 0) : Type 0 where
  op : A → A → A

abbrev mk : {A : Type 0} → (A → A → A) → Ops A
mk f = record { op = f }

mod _ (m : ℕ → ℕ → ℕ) where
  open mk m use op as ◌⋆◌

  infixl 70 ◌⋆◌
  abbrev clause : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
  clause m a b = a ⋆ b

  abbrev with' : (ℕ → ℕ → ℕ) → ((ℕ → ℕ → ℕ) → ℕ) → ℕ
  with' f k = k f

  abbrev lam : ℕ → ℕ → ℕ
  lam a b = with' snd' (λ m. a ⋆ b)

  abbrev lets : ℕ → ℕ → ℕ
  lets a b = let m = snd' in a ⋆ b

  abbrev pattern : ℕ → ℕ → ℕ
  pattern zero b = zero ⋆ b
  pattern (suc m) b = suc m ⋆ b

  abbrev helper : ℕ → ℕ → ℕ
  helper a b = go a
    where
      go : ℕ → ℕ
      go m = m ⋆ b

abbrev chk-clause : Path ℕ (clause fst' snd' zero (suc zero)) zero
chk-clause = λ _. zero

abbrev chk-lam : Path ℕ (lam fst' zero (suc zero)) zero
chk-lam = λ _. zero

abbrev chk-lets : Path ℕ (lets fst' zero (suc zero)) zero
chk-lets = λ _. zero

abbrev chk-pattern : Path ℕ (pattern snd' (suc zero) zero) zero
chk-pattern = λ _. zero

abbrev chk-helper : Path ℕ (helper snd' (suc zero) zero) zero
chk-helper = λ _. zero

record Box1 : Type 1 where
  ty : Type 0

abbrev mkB : Type 0 → Box1
mkB T = record { ty = T }

record Names : Type 1 where
  nm : Type 0

abbrev names : Names
names = record { nm = ℕ }

open mkB Unit use ty as T1

-- T1 is the prelude's Unit still; the bare word is ℕ in the block
mod _ (n : ℕ) where
  open names use nm as Unit

  abbrev after : T1
  after = tt

  abbrev now : Unit
  now = n
