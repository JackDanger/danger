-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Made by tests/with_elab/made.rs from the elaborator's terms. Do not edit.

-- First, what native code is bound to, and what that mentions. That native code computes as these items do is trusted.

"Prim.Native.Char.IsLt" : "Prim.Native.Nat.Ordering" → Type 0
"Prim.Native.Char.IsLt" = let "IsLt.@elim" : "Prim.Native.Nat.Ordering" → Type 0 = elim "Prim.Native.Nat.Ordering" {1}
  (λ x. Type 0) ("Prim.Unit" {0}) "Prim.⊥" "Prim.⊥" in
  λ x. "IsLt.@elim" x

"Prim.Native.Char.both_lt" : "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering" → Type 0
"Prim.Native.Char.both_lt" = let "both_lt.@elim" : "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering" → Type 0 =
  elim "Prim.Native.Nat.Ordering" {1} (λ x. "Prim.Native.Nat.Ordering" → Type 0) (λ o. "Prim.Native.Char.IsLt" o)
  (λ o. "Prim.⊥") (λ o. "Prim.⊥") in
  λ x o. "both_lt.@elim" x o

"Prim.Native.Char.lt-or_both_lt" : "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering"
  → Type 0
"Prim.Native.Char.lt-or_both_lt" = let "lt-or_both_lt.@elim" : "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering"
  → "Prim.Native.Nat.Ordering" → Type 0 = elim "Prim.Native.Nat.Ordering" {1}
  (λ x. "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering" → Type 0) (λ x x'. "Prim.Unit" {0})
  (λ o p. "Prim.Native.Char.both_lt" o p) (λ o p. "Prim.Native.Char.both_lt" o p) in
  λ x o p. "lt-or_both_lt.@elim" x o p

"Prim.Native.Char.IsScalar" : "Prim.Native.Nat.ℕ" → Type 0
"Prim.Native.Char.IsScalar" = λ n. "Prim.Native.Char.lt-or_both_lt" ("Prim.Native.Nat.compare" n (\nat 55296))
  ("Prim.Native.Nat.compare" (\nat 57343) n) ("Prim.Native.Nat.compare" n (\nat 1114112))

data "Prim.Native.Char.Char" : Type 0 where
  "Prim.Native.Char.char" : (n : "Prim.Native.Nat.ℕ") → "Prim.Native.Char.IsScalar" n → "Prim.Native.Char.Char"

"Prim.Native.Char.code" : "Prim.Native.Char.Char" → "Prim.Native.Nat.ℕ"
"Prim.Native.Char.code" = let "code.@elim" : "Prim.Native.Char.Char" → "Prim.Native.Nat.ℕ" = elim
  "Prim.Native.Char.Char" {0} (λ x. "Prim.Native.Nat.ℕ") (λ n x. n) in
  λ x. "code.@elim" x

"Prim.Native.Char.nul" : "Prim.Native.Char.Char"
"Prim.Native.Char.nul" = "Prim.Native.Char.char" (\nat 0) ("Prim.tt" {0})

"Prim.Native.Char.width₃" : "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.ℕ"
"Prim.Native.Char.width₃" = let "width₃.@elim" : "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.ℕ" = elim
  "Prim.Native.Nat.Ordering" {0} (λ x. "Prim.Native.Nat.ℕ") (\nat 3) (\nat 4) (\nat 4) in
  λ x. "width₃.@elim" x

"Prim.Native.Char.width₂" : "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.ℕ"
"Prim.Native.Char.width₂" = let "width₂.@elim" : "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering" →
  "Prim.Native.Nat.ℕ" = elim "Prim.Native.Nat.Ordering" {0} (λ x. "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.ℕ")
  (λ x. \nat 2) (λ o. "Prim.Native.Char.width₃" o) (λ o. "Prim.Native.Char.width₃" o) in
  λ x o. "width₂.@elim" x o

"Prim.Native.Char.width" : "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering" →
  "Prim.Native.Nat.ℕ"
"Prim.Native.Char.width" = let "width.@elim" : "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering" →
  "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.ℕ" = elim "Prim.Native.Nat.Ordering" {0}
  (λ x. "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.Ordering" → "Prim.Native.Nat.ℕ") (λ x x'. \nat 1)
  (λ o p. "Prim.Native.Char.width₂" o p) (λ o p. "Prim.Native.Char.width₂" o p) in
  λ x o p. "width.@elim" x o p

symbol "Prim.Native.Char.@{len_utf8}" ≤ ⊤

"Prim.Native.Char.len_utf8.@unfolding" : "Prim.Native.Char.Char" → "Prim.Native.Nat.ℕ"
"Prim.Native.Char.len_utf8.@unfolding" = λ c. "Prim.Native.Char.width"
  ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 128))
  ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 2048))
  ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 65536))

sealed "Prim.Native.Char.len_utf8" : Sub ("Prim.Native.Char.Char" → "Prim.Native.Nat.ℕ")
  [Υ "Prim.Native.Char.@{len_utf8}" ↦ "Prim.Native.Char.len_utf8.@unfolding"]

-- The rest. Native code is bound to none of it.

"Prim.Native.Char.Char.ap_char" : (n : "Prim.Native.Nat.ℕ") → (x : "Prim.Native.Char.IsScalar" n) →
  (n' : "Prim.Native.Nat.ℕ") → (x' : "Prim.Native.Char.IsScalar" n') → (e : "Prim.Id" {0} "Prim.Native.Nat.ℕ" n n') →
  "Prim.Id" {0} ("Prim.Native.Char.IsScalar" n) x
  ("Prim.tr" {0, 0} "Prim.Native.Nat.ℕ" n (λ y. "Prim.Native.Char.IsScalar" y) n' e x') → "Prim.Id" {0}
  "Prim.Native.Char.Char" ("Prim.Native.Char.char" n x) ("Prim.Native.Char.char" n' x')
"Prim.Native.Char.Char.ap_char" = λ n x n' x' e e'. let Y : Type 0 = "Prim.Native.Char.Char" in
  let lhs : Y = "Prim.Native.Char.char" n x in
  "Prim.J" {0, 0} "Prim.Native.Nat.ℕ" n
  (λ b p. (x'' : "Prim.Native.Char.IsScalar" b) → "Prim.Id" {0} ("Prim.Native.Char.IsScalar" n) x
    ("Prim.tr" {0, 0} "Prim.Native.Nat.ℕ" n (λ y. "Prim.Native.Char.IsScalar" y) b p x'') → "Prim.Id" {0} Y lhs
    ("Prim.Native.Char.char" b x''))
  (λ x'' e''. "Prim.J" {0, 0} ("Prim.Native.Char.IsScalar" n) x
    (λ b p. "Prim.Id" {0} Y lhs ("Prim.Native.Char.char" n b)) "Prim.refl" x'' e'') n' e x' e'

"Prim.Native.Char.Char.NoConfusion" {κ} : Type κ → (s : "Prim.Native.Char.Char") → (t : "Prim.Native.Char.Char") →
  "Prim.Id" {0} "Prim.Native.Char.Char" s t → Type κ
"Prim.Native.Char.Char.NoConfusion" = λ R. let x : "Prim.Native.Char.Char" → Type (κ + 1) = λ s.
  (n : "Prim.Native.Nat.ℕ") → (x : "Prim.Native.Char.IsScalar" n) → "Prim.Id" {0} "Prim.Native.Char.Char" s
  ("Prim.Native.Char.char" n x) → Type κ in
  let x' : (s : "Prim.Native.Char.Char") → x s → (t : "Prim.Native.Char.Char") → "Prim.Id" {0} "Prim.Native.Char.Char"
  s t → Type κ = λ s w. elim "Prim.Native.Char.Char" {κ + 1} (λ t. "Prim.Id" {0} "Prim.Native.Char.Char" s t → Type κ)
  (λ n x' e. w n x' e) in
  let x'' : (s : "Prim.Native.Char.Char") → (t : "Prim.Native.Char.Char") → "Prim.Id" {0} "Prim.Native.Char.Char" s t →
  Type κ = elim "Prim.Native.Char.Char" {κ + 1}
  (λ s. (t : "Prim.Native.Char.Char") → "Prim.Id" {0} "Prim.Native.Char.Char" s t → Type κ)
  (λ n x'' t e. x' ("Prim.Native.Char.char" n x'')
    (λ n' x3 e'.
      ((e'' : "Prim.Id" {0} "Prim.Native.Nat.ℕ" n n') →
        (e3 : "Prim.Id" {0} ("Prim.Native.Char.IsScalar" n) x''
          ("Prim.tr" {0, 0} "Prim.Native.Nat.ℕ" n (λ y. "Prim.Native.Char.IsScalar" y) n' e'' x3)) → "Prim.Id" {0}
        ("Prim.Id" {0} "Prim.Native.Char.Char" ("Prim.Native.Char.char" n x'') ("Prim.Native.Char.char" n' x3)) e'
        ("Prim.Native.Char.Char.ap_char" n x'' n' x3 e'' e3) → R) → R) t e) in
  λ s t e. x'' s t e

"Prim.Native.Char.Char.diag" {κ} : (R : Type κ) → (s : "Prim.Native.Char.Char") → "Prim.Native.Char.Char.NoConfusion"
  {κ} R s s "Prim.refl"
"Prim.Native.Char.Char.diag" = λ R s. elim "Prim.Native.Char.Char" {κ}
  (λ s'. "Prim.Native.Char.Char.NoConfusion" {κ} R s' s' "Prim.refl") (λ n x k. k "Prim.refl" "Prim.refl" "Prim.refl")
  s

"Prim.Native.Char.Char.no_confusion" {κ} : (R : Type κ) → (s : "Prim.Native.Char.Char") → (t : "Prim.Native.Char.Char")
  → (e : "Prim.Id" {0} "Prim.Native.Char.Char" s t) → "Prim.Native.Char.Char.NoConfusion" {κ} R s t e
"Prim.Native.Char.Char.no_confusion" = λ R s t e. "Prim.J" {0, κ} "Prim.Native.Char.Char" s
  (λ t' e'. "Prim.Native.Char.Char.NoConfusion" {κ} R s t' e') ("Prim.Native.Char.Char.diag" {κ} R s) t e

"Prim.Native.Char.Char.set_by_fields" : "Prim.IsSet" {0} ((x : "Prim.Native.Nat.ℕ") × "Prim.Native.Char.IsScalar" x) →
  "Prim.IsSet" {0} "Prim.Native.Char.Char"
"Prim.Native.Char.Char.set_by_fields" = λ s. let x : Type 0 = (x : "Prim.Native.Nat.ℕ") × "Prim.Native.Char.IsScalar" x
  in
  let x' : x → Type 0 = λ e. "Prim.Unit" {0} in
  let x'' : Type 0 = (x'' : x) × x' x'' in
  let x3 : "Prim.Native.Char.Char" → x'' = elim "Prim.Native.Char.Char" {0} (λ x3. x'')
  (λ n x3. record {0 = record {0 = n; 1 = x3}; 1 = record {}}) in
  let x4 : x'' → "Prim.Native.Char.Char" = λ a. "Prim.Native.Char.char" a.0.0 a.0.1 in
  let x5 : (x5 : "Prim.Native.Char.Char") → "Prim.Derive.Alone" {0} x'' (x3 x5) → "Prim.Derive.Alone" {0}
  "Prim.Native.Char.Char" x5 = "Prim.Derive.alone_retract" {0} "Prim.Native.Char.Char" x'' x3 x4
  (elim "Prim.Native.Char.Char" {0} (λ x5. Path "Prim.Native.Char.Char" (x4 (x3 x5)) x5)
    (λ n x5. ⟨i⟩ "Prim.Native.Char.char" n x5)) in
  elim "Prim.Native.Char.Char" {0} (λ x6. "Prim.Derive.Alone" {0} "Prim.Native.Char.Char" x6)
  (λ n x6. x5 ("Prim.Native.Char.char" n x6)
    ("Prim.Derive.alone_pair" {0, 0} x x' s record {0 = n; 1 = x6} record {} (λ x7 x8 x9. ⟨i i'⟩ record {})))

"Prim.Native.Char.Char.discrete_by_fields" : "Prim.Discrete" {0}
  ((x : "Prim.Native.Nat.ℕ") × "Prim.Native.Char.IsScalar" x) → "Prim.Discrete" {0} "Prim.Native.Char.Char"
"Prim.Native.Char.Char.discrete_by_fields" = λ s. let x : Type 0 = (x : "Prim.Native.Nat.ℕ") ×
  "Prim.Native.Char.IsScalar" x in
  let x' : x → Type 0 = λ e. "Prim.Unit" {0} in
  let x'' : Type 0 = (x'' : x) × x' x'' in
  let x3 : "Prim.Native.Char.Char" → x'' = elim "Prim.Native.Char.Char" {0} (λ x3. x'')
  (λ n x3. record {0 = record {0 = n; 1 = x3}; 1 = record {}}) in
  let x4 : x'' → "Prim.Native.Char.Char" = λ a. "Prim.Native.Char.char" a.0.0 a.0.1 in
  let x5 : (x5 : "Prim.Native.Char.Char") → "Prim.Derive.Decides" {0} x'' (x3 x5) → "Prim.Derive.Decides" {0}
  "Prim.Native.Char.Char" x5 = "Prim.Derive.decides_retract" {0} "Prim.Native.Char.Char" x'' x3 x4
  (elim "Prim.Native.Char.Char" {0} (λ x5. Path "Prim.Native.Char.Char" (x4 (x3 x5)) x5)
    (λ n x5. ⟨i⟩ "Prim.Native.Char.char" n x5)) in
  elim "Prim.Native.Char.Char" {0} (λ x6. "Prim.Derive.Decides" {0} "Prim.Native.Char.Char" x6)
  (λ n x6. x5 ("Prim.Native.Char.char" n x6)
    ("Prim.Derive.decides_pair" {0, 0} x (x' record {0 = n; 1 = x6}) s record {0 = n; 1 = x6} record {}
      (λ x7. let x8 : Type 0 = Path (x' record {0 = n; 1 = x6}) record {} x7 in
        "Prim.Derive.decided" {0} x8 (⟨i⟩ record {}))))

"Prim.Native.Char.Char.Below" {κ} : ("Prim.Native.Char.Char" → Type κ) → "Prim.Native.Char.Char" → Type κ
"Prim.Native.Char.Char.Below" = λ P. elim "Prim.Native.Char.Char" {κ + 1} (λ x. Type κ) (λ n x. "Prim.Unit" {κ})

"Prim.Native.Char.Char.below" {κ} : (P : "Prim.Native.Char.Char" → Type κ) →
  ((x : "Prim.Native.Char.Char") → "Prim.Native.Char.Char.Below" {κ} P x → P x) → (x : "Prim.Native.Char.Char") →
  "Prim.Native.Char.Char.Below" {κ} P x
"Prim.Native.Char.Char.below" = λ P F. elim "Prim.Native.Char.Char" {κ} (λ x. "Prim.Native.Char.Char.Below" {κ} P x)
  (λ n x. record {})

"Prim.Native.Char.Char.rec_below" {κ} : (P : "Prim.Native.Char.Char" → Type κ) →
  ((x : "Prim.Native.Char.Char") → "Prim.Native.Char.Char.Below" {κ} P x → P x) → (x : "Prim.Native.Char.Char") → P x
"Prim.Native.Char.Char.rec_below" = λ P F x. F x ("Prim.Native.Char.Char.below" {κ} P F x)

"Prim.Native.Char.len_utf8_def.@unfolding" : [Υ "Prim.Native.Char.@{len_utf8}"] → (c : "Prim.Native.Char.Char") → Path
  "Prim.Native.Nat.ℕ" ("Prim.Native.Char.len_utf8" c)
  ("Prim.Native.Char.width" ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 128))
    ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 2048))
    ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 65536)))
"Prim.Native.Char.len_utf8_def.@unfolding" = λ [Υ "Prim.Native.Char.@{len_utf8}"]. λ c. ⟨x⟩ "Prim.Native.Char.width"
  ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 128))
  ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 2048))
  ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 65536))

sealed "Prim.Native.Char.len_utf8_def" : Sub
  ((c : "Prim.Native.Char.Char") → Path "Prim.Native.Nat.ℕ" ("Prim.Native.Char.len_utf8" c)
    ("Prim.Native.Char.width" ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 128))
      ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 2048))
      ("Prim.Native.Nat.compare" ("Prim.Native.Char.code" c) (\nat 65536))))
  [Υ "Prim.Native.Char.@{len_utf8}" ↦ "Prim.Native.Char.len_utf8_def.@unfolding" *]
