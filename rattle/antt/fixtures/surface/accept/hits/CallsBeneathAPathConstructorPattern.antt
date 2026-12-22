-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (`fb`'s clauses at `north` and `south` match the last argument as those under `merid` do, so
-- that each face holds by computation: matches §14.5. Where the words below tell how such a match is compiled, they tell of the compiler
-- before that.)
-- The hypotheses of splits beneath a path-constructor pattern (matches §14).
-- A structural call there is written with every other pattern as it stands in the
-- clause, under `merid c j` exactly as under `north` (`r4`; `r5` with a later argument the split
-- re-binds; `fd` with one whose type depends on the point; `uwa` inside a constructor), and through
-- an infinitary field too (`fi`). `fb`:
-- an earlier argument split beneath `merid`, a nested `loop` pattern, recursion on a later
-- argument — the inner cube's faces name the earlier split's hypothesis.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]

abbrev r4 : Susp ℕ → ℕ → ℕ
r4 north zero = zero
r4 north (suc n) = suc (r4 north n)
r4 south zero = zero
r4 south (suc n) = suc (r4 south n)
r4 (merid c j) zero = zero
r4 (merid c j) (suc n) = suc (r4 (merid c j) n)

abbrev r5 : Susp ℕ → ℕ → ℕ → ℕ
r5 north zero w = w
r5 north (suc n) w = suc (r5 north n w)
r5 south zero w = w
r5 south (suc n) w = suc (r5 south n w)
r5 (merid c j) zero w = w
r5 (merid c j) (suc n) w = suc (r5 (merid c j) n w)

abbrev codeN : Susp ℕ → Type 0
codeN north = Bool
codeN south = Bool
codeN (merid y k) = Bool
abbrev fd : (s : Susp ℕ) → ℕ → codeN s → ℕ
fd north zero e = zero
fd north (suc n) e = suc (fd north n e)
fd south zero e = zero
fd south (suc n) e = suc (fd south n e)
fd (merid a j) zero e = zero
fd (merid a j) (suc n) e = suc (fd (merid a j) n e)

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data Wrap : Type 0 where
  w : S¹ → ℕ → Wrap
abbrev uwa : Wrap → ℕ → ℕ
uwa (w base zero) acc = acc
uwa (w base (suc n)) acc = uwa (w base n) (suc acc)
uwa (w (loop i) zero) acc = acc
uwa (w (loop i) (suc n)) acc = uwa (w (loop i) n) (suc acc)

data WB : Type 0 where
  sup : Bool → (ℕ → WB) → WB
abbrev fi : S¹ × WB → S¹
fi (base , sup true x1) = fi (base , x1 zero)
fi (base , sup false x1) = base
fi (loop i0 , sup true x1) = fi (loop i0 , x1 zero)
fi (loop i0 , sup false x1) = loop i0

data J : Type 0 where
  ja jb : J
  jp : (i : 𝕀) → J [ i = 0 ↦ ja | i = 1 ↦ jb ]
abbrev gNJ : ℕ → J
gNJ zero = ja
gNJ (suc n) = gNJ n
abbrev fb : ℕ → Susp S¹ → ℕ → J
fb nv0 north zero = ja
fb nv0 north (suc n) = fb nv0 north n
fb nv0 south zero = ja
fb nv0 south (suc n) = fb nv0 south n
fb zero (merid base i4) zero = ja
fb (suc zero) (merid base i4) zero = ja
fb (suc (suc nv7)) (merid base i4) zero = ja
fb zero (merid base i4) (suc nv8) = fb zero (merid base i4) nv8
fb (suc nv9) (merid base i4) (suc nv8) = fb (suc nv9) (merid base i4) nv8
fb zero (merid (loop i5) i4) zero = ja
fb (suc zero) (merid (loop i5) i4) zero = ja
fb (suc (suc nv11)) (merid (loop i5) i4) zero = ja
fb zero (merid (loop i5) i4) (suc nv12) = fb zero (merid (loop i5) i4) nv12
fb (suc nv13) (merid (loop i5) i4) (suc nv12) = fb (suc nv13) (merid (loop i5) i4) nv12

abbrev probe : (j : 𝕀) → ℕ × ℕ × J
probe j = (r4 (merid (r5 (merid zero j) (suc zero) (suc zero)) j) (fd (merid zero j) (uwa (w (loop j) (suc zero)) (uwa (w (loop j) (suc zero)) zero)) true) , fd (merid zero j) (suc zero) true , fb (suc zero) (merid (loop j) j) (suc zero))
