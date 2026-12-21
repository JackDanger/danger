-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (A later argument is matched in a path constructor's clause as in its neighbors': matches
-- §14.5. So `nn` splits `y` at the poles too, and `hw`'s clauses at `w base s2` are written as those at `w (loop i) s2` are. Where the
-- words below tell how such a match is compiled, they tell of an earlier compiler.)
-- Later arguments beneath several cubes (matches §14 "free members are re-bound at
-- the first node beneath"). `n2`: two higher-inductive arguments — the first `loop`'s cube owes
-- the second circle and `y`, both free, both re-bound before its dimension at the split on the
-- second; that split's own `loop` cube then owes `y` alone, re-bound in turn. `nn`, `fc`: the
-- later argument split beneath a cube NESTED in the path constructor's field (`merid (loop k) j`,
-- `merid (merid x0 i2) i6`) beside a case that nests none (`merid base j`, `merid north i6`) —
-- the argument is re-bound before `merid`'s dimension at the field's split, so both cases treat it
-- alike (a rule that re-bound it only at its own split, where the nested case
-- could not, had the inner cube's faces compare the two shapes: 318 wrong rejects). `hw`: a
-- member that must STAY inside — the ℕ split's hypothesis beneath `loop`'s cube, whose type's
-- faces are the `base` case naming the sibling field `s2` free; dragged into `s2`'s split (its
-- value varies with `s2`) it is owed by `merid`'s cube and, at the split on `merid`'s field
-- beneath, counts as mentioning `s2` — now `merid b j` — through those faces, which the type
-- oracle sees only as opaque variables: both halves keep it inside (matches §14's
-- partition sentence). `t2`: a
-- 2-dimensional constructor whose faces name the 1-dimensional constructors' methods, themselves
-- commuted cubes — the inner system's faces must agree where `surf`'s overlap (`i = 0 ∧ j = 0`
-- …), which the kernel checks on the commuted type's formation. `tp`: an owed TUPLE taken apart
-- is commuted the same way, its components then owed by nothing. `iv`: an interval-typed owed
-- member before the split variable is free and commuted with it (the wrapper re-binds it by `λ`
-- at `𝕀`). Not in a `mutual` function block: there no compiled case becomes a definition, the
-- commuted type's faces would carry whole cases into every motive beneath (×17 / ×143 / ×1,550
-- kernel steps at one / two / three further higher-inductive arguments), so a
-- member's owed splits stay inside the cube as before, verdicts included (matches §14's residual list).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data T² : Type 0 where
  pt : T²
  lp lq : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  surf : (i j : 𝕀) → T² [ i = 0 ↦ lp j | i = 1 ↦ lp j | j = 0 ↦ lq i | j = 1 ↦ lq i ]

abbrev n2 : S¹ → S¹ → Bool → Bool
n2 base base true = true
n2 base base false = false
n2 base (loop j) true = true
n2 base (loop j) false = false
n2 (loop i) base true = true
n2 (loop i) base false = false
n2 (loop i) (loop j) true = true
n2 (loop i) (loop j) false = false

abbrev t2 : T² → Bool → Bool
t2 pt true = true
t2 pt false = false
t2 (lp i) true = true
t2 (lp i) false = false
t2 (lq i) true = true
t2 (lq i) false = false
t2 (surf i j) true = true
t2 (surf i j) false = false

abbrev tp : S¹ → Bool × Bool → Bool
tp base (true , b) = b
tp base (false , b) = b
tp (loop i) (true , b) = b
tp (loop i) (false , b) = b

abbrev iv : S¹ → (k : 𝕀) → Bool → Bool
iv base k true = true
iv base k false = false
iv (loop i) k true = true
iv (loop i) k false = false

abbrev nn : Susp S¹ → Bool → Bool
nn north true = true
nn north false = false
nn south true = true
nn south false = false
nn (merid base j) true = true
nn (merid base j) false = false
nn (merid (loop k) j) true = true
nn (merid (loop k) j) false = false

data One : Type 0 where
  u1 : One
abbrev fc : Susp (Susp ℕ) → One → Bool
fc north u1 = true
fc south u1 = true
fc (merid north i6) u1 = true
fc (merid south i6) u1 = true
fc (merid (merid zero i2) i6) u1 = true
fc (merid (merid (suc x0) i2) i6) u1 = fc (merid (merid x0 i2) i6) u1

data J : Type 0 where
  ja jb : J
  jp : (i : 𝕀) → J [ i = 0 ↦ ja | i = 1 ↦ jb ]
data W : Type 0 where
  w : S¹ → Susp Bool → W
abbrev g : Susp Bool → ℕ → J
g north n = ja
g south n = jb
g (merid b j) n = jp j
abbrev hw : W → ℕ → J
hw (w base s2) zero = g s2 zero
hw (w base north) (suc n) = hw (w base north) n
hw (w base south) (suc n) = hw (w base south) n
hw (w base (merid true j)) (suc n) = hw (w base (merid true j)) n
hw (w base (merid false j)) (suc n) = hw (w base (merid false j)) n
hw (w (loop i) s2) zero = g s2 zero
hw (w (loop i) north) (suc n) = hw (w (loop i) north) n
hw (w (loop i) south) (suc n) = hw (w (loop i) south) n
hw (w (loop i) (merid true j)) (suc n) = hw (w (loop i) (merid true j)) n
hw (w (loop i) (merid false j)) (suc n) = hw (w (loop i) (merid false j)) n

abbrev probe : (i j : 𝕀) → Bool × J
probe i j = (n2 (loop i) (loop j) (t2 (surf i j) (tp (loop i) (iv (loop j) i (fc (merid (merid (suc zero) i) j) u1) , nn (merid (loop i) j) false))) , hw (w (loop i) (merid true j)) (suc (suc zero)))
