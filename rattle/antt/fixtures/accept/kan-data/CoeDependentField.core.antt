-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- coe at a Σ-like data type with a DEPENDENT second field, along a line moving both parameters.
-- docs/kernel/kan-data.md "Coercion": field k is coerced along its declared type instantiated at the
-- line AND at the fillers of the earlier fields, so the result is
-- pair (coe 0 1 (z. A z) a) (coe 0 1 (z. B z (coe 0 z (z. A z) a)) b). The structural record former
-- coerces its telescope by the same rule (docs/kernel/cubical.md, records), and `agree` pins that the
-- two results have convertible second components (which already requires convertible first ones).
data Sg (A : Type 0) (B : A → Type 0) : Type 0 where
  pair : (a : A) → B a → Sg A B

coeSg : (A : 𝕀 → Type 0) (B : (i : 𝕀) → A i → Type 0) (a : A 0) (b : B 0 a) → Sg (A 1) (B 1)
coeSg = λ A B a b. coe 0 1 (z. Sg (A z) (B z)) (pair a b)

coeRec : (A : 𝕀 → Type 0) (B : (i : 𝕀) → A i → Type 0) (a : A 0) (b : B 0 a) → {fst : A 1; snd : B 1 fst}
coeRec = λ A B a b. coe 0 1 (z. {fst : A z; snd : B z fst}) (record {fst = a; snd = b})

-- the two must agree field-wise, definitionally
snd1 : (A : 𝕀 → Type 0) (B : (i : 𝕀) → A i → Type 0) (a : A 0) (b : B 0 a) → B 1 (coe 0 1 (z. A z) a)
snd1 = λ A B a b. elim Sg {0} (A 1) (B 1) (λ s. B 1 (elim Sg {0} (A 1) (B 1) (λ _. A 1) (λ x y. x) s)) (λ x y. y) (coeSg A B a b)

snd2 : (A : 𝕀 → Type 0) (B : (i : 𝕀) → A i → Type 0) (a : A 0) (b : B 0 a) → B 1 (coe 0 1 (z. A z) a)
snd2 = λ A B a b. (coeRec A B a b).snd

Eq : (T : Type 0) → T → T → Type 1
Eq = λ T x y. (Q : T → Type 0) → Q x → Q y

agree : (A : 𝕀 → Type 0) (B : (i : 𝕀) → A i → Type 0) (a : A 0) (b : B 0 a) → Eq (B 1 (coe 0 1 (z. A z) a)) (snd1 A B a b) (snd2 A B a b)
agree = λ A B a b Q q. q
