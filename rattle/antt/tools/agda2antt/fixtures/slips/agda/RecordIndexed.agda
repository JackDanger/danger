-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --no-projection-like #-}
-- (the option: without it the converter's summary counted calls of this module whose leading
-- argument Agda leaves out, which is another fixture's matter: Dropped)
--
-- A data family indexed by a RECORD (with η) that has a parameter, whose constructors' indices
-- are applications of DEFINED functions that build the record. For such a clause Agda 2.8.0
-- stores the dotted index '.(wS n a)' not as a dot pattern but as the record's constructor
-- pattern with a dot for each field (for a record without parameters it kept the dot pattern). Such a record pattern binds nothing; it is printed as '_', and antt instantiates the
-- position with the constructor's own index. (Guards against the
-- converter giving up the clause: "a clause whose patterns have no antt spelling".)
module RecordIndexed where

open import Base

record W (n : ℕ) : Set where
  constructor mkW
  field
    val : ℕ
    ok  : val ≡ val

w0 : (n : ℕ) → W n
w0 n = mkW zero refl

wS : (n : ℕ) → W n → W (suc n)
wS n w = mkW (suc (W.val w)) refl

data V : ∀ {n} → W n → W n → Set where
  v-bot : ∀ {n} {x : W n} → V (w0 n) x
  v-suc : ∀ {n} {a b : W n} → V a b → V (wS n a) (wS n b)

fold : ∀ {n} (m a : W n) → V m a → ℕ
fold .(w0 _) a v-bot = W.val a
fold .(wS n a) .(wS n b) (v-suc {n} {a} {b} h) = suc (fold a b h)

fold-is : fold (wS zero (w0 zero)) (wS zero (w0 zero)) (v-suc {zero} {w0 zero} {w0 zero} v-bot) ≡ suc zero
fold-is = refl

-- the same with nothing written at the index positions
fold′ : ∀ {n} (m a : W n) → V m a → ℕ
fold′ _ a v-bot = W.val a
fold′ _ _ (v-suc h) = suc (fold′ _ _ h)

fold′-is : fold′ (wS zero (w0 zero)) (wS zero (w0 zero)) (v-suc {zero} {w0 zero} {w0 zero} v-bot) ≡ suc zero
fold′-is = refl
