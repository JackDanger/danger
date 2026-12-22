-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An index telescope of THREE entries in which the third depends on the second (and both on the
-- first). Where the kernel derives the formation type, the motive's type and the eliminator's type
-- it places each entry's type by a map of the entries before it (docs/kernel/eliminators.md). With
-- two entries a map that sends every earlier entry to the first one's place cannot be told from the
-- right one. The eliminator's whole type is written out here and must be the derived one, and ι
-- must hold. (No other fixture has a third index that mentions the second.)
data Sing (A : Type 0) : A → Type 0 where
  sing : (a : A) → Sing A a

data Sing2 (A : Type 0) : (a : A) → Sing A a → Type 0 where
  sing2 : (a : A) (s : Sing A a) → Sing2 A a s

data W3 (A : Type 0) : (a : A) (s : Sing A a) → Sing2 A a s → Type 0 where
  w3 : (a : A) (s : Sing A a) (t : Sing2 A a s) → W3 A a s t
  n3 : (a : A) (s : Sing A a) (t : Sing2 A a s) → W3 A a s t → W3 A a s t

elimW3 : (A : Type 0) (P : (a : A) (s : Sing A a) (t : Sing2 A a s) → W3 A a s t → Type 0)
         (m : (a : A) (s : Sing A a) (t : Sing2 A a s) → P a s t (w3 a s t))
         (n : (a : A) (s : Sing A a) (t : Sing2 A a s) (x : W3 A a s t) → P a s t x → P a s t (n3 a s t x))
         (a : A) (s : Sing A a) (t : Sing2 A a s) (x : W3 A a s t) → P a s t x
elimW3 = λ A. elim W3 {0} A

iota-n3 : (A : Type 0) (P : (a : A) (s : Sing A a) (t : Sing2 A a s) → W3 A a s t → Type 0)
          (m : (a : A) (s : Sing A a) (t : Sing2 A a s) → P a s t (w3 a s t))
          (n : (a : A) (s : Sing A a) (t : Sing2 A a s) (x : W3 A a s t) → P a s t x → P a s t (n3 a s t x))
          (a : A) (s : Sing A a) (t : Sing2 A a s) (x : W3 A a s t)
          → Path (P a s t (n3 a s t x)) (elim W3 {0} A P m n a s t (n3 a s t x)) (n a s t x (elim W3 {0} A P m n a s t x))
iota-n3 = λ A P m n a s t x. ⟨_⟩ n a s t x (elim W3 {0} A P m n a s t x)
