-- expect: accept
-- nf: test
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A `mutual` function block over higher inductive sorts whose members are written in the
-- OPPOSITE order to their sorts' declaration (`fb` on `ChainH` before `fa` on `NodeH`).
-- `fb`'s eliminator needs the `lf`/`np` cases, which `fa` provides later: they stand in it
-- as metavariables that only `fa`'s lowering may solve (matches §11,
-- `Origin::SiblingMethod`). `lk`'s faces name `cc (np k j)` and `cc (lf k)`, so `fb`'s `lk` case
-- is compared with those not-yet-produced cases: the comparison waits, and is decided when
-- `fa`'s cases arrive. `test` adds one value per case.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)
data C : Type 0 where
  pt : ℕ → C
  node : C → C
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]
mutual
  data NodeH : Type 0 where
    lf : ℕ → NodeH
    np : (k : ℕ) (i : 𝕀) → NodeH [ i = 0 ↦ lf k | i = 1 ↦ lf k ]
  data ChainH : Type 0 where
    cc : NodeH → ChainH
    lk : (k : ℕ) (i j : 𝕀) → ChainH [ i = 0 ↦ cc (np k j) | i = 1 ↦ cc (np k j) | j = 0 ↦ cc (lf k) | j = 1 ↦ cc (lf k) ]
abbrev mutual
  fb : ChainH → C → ℕ
  fb (cc x) y = fa x y
  fb (lk k i j) (pt n) = add k n
  fb (lk k i j) (node c) = fb (lk k i j) c
  fb (lk k i j) (seg n j') = add k n
  fa : NodeH → C → ℕ
  fa (lf k) (pt n) = add k n
  fa (lf k) (node c) = fa (lf k) c
  fa (lf k) (seg n j) = add k n
  fa (np k i) (pt n) = add k n
  fa (np k i) (node c) = fa (np k i) c
  fa (np k i) (seg n j) = add k n
abbrev test : ℕ
test = add (fb (cc (lf (suc zero))) (node (pt (suc zero)))) (add (fb (lk (suc zero) 0 1) (pt zero)) (fa (np zero 1) (seg (suc (suc zero)) 0)))
