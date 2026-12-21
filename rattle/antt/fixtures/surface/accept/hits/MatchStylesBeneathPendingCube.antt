-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Beneath a pending cube a split by PATTERNS is built commuted (the eliminator outside the
-- dimensions) and an `elim` EXPRESSION in a clause body is a local eliminator inside them
-- (matches §14.4). Of the four ways to match
-- `pt`'s / `seg`'s field beneath `loop`, three agree at `seg`'s faces and are pinned here:
-- patterns at both (`w2`), an `elim` at both (`we`, and `ue` with a later argument typed over
-- the matched value), and an `elim` at the point clauses with patterns at the path clause (`wa`:
-- the path side's tree split hands the point side's eliminator a constructor at each face). The
-- fourth — patterns at `pt`, an `elim` at `seg` — is the known limitation (two stuck terms that
-- agree pointwise, not judgmentally) and is refused with a note; and on the other axis `seg`'s
-- clause under `loop i` meets `seg`'s clause under `base` at `loop`'s faces, so an `elim` at
-- `w (loop i) (seg n j)` cannot meet a pattern split at `w base (seg …)` either (that split is
-- beneath `seg`'s own cube, hence commuted) — here every function matches `n` alike under both.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data C : Type 0 where
  pt : ℕ → C
  node : C → C
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]

abbrev w2 : S¹ → C → ℕ
w2 base (pt zero) = zero
w2 base (pt (suc m)) = suc m
w2 base (node c) = w2 base c
w2 base (seg zero j) = zero
w2 base (seg (suc m) j) = suc m
w2 (loop i) (pt zero) = zero
w2 (loop i) (pt (suc m)) = suc m
w2 (loop i) (node c) = w2 (loop i) c
w2 (loop i) (seg zero j) = zero
w2 (loop i) (seg (suc m) j) = suc m

abbrev we : S¹ → C → ℕ
we base (pt n) = elim n [ zero ↦ zero | suc m ↦ suc m ]
we base (node c) = we base c
we base (seg n j) = elim n [ zero ↦ zero | suc m ↦ suc m ]
we (loop i) (pt n) = elim n [ zero ↦ zero | suc m ↦ suc m ]
we (loop i) (node c) = we (loop i) c
we (loop i) (seg n j) = elim n [ zero ↦ zero | suc m ↦ suc m ]

data Q : C → Type 0 where
  q0 : (c : C) → Q c
abbrev ue : S¹ → (c : C) → Q c → ℕ
ue base (pt n) q = elim n [ zero ↦ zero | suc m ↦ m ]
ue base (node c) q = zero
ue base (seg n j) q = elim n [ zero ↦ zero | suc m ↦ m ]
ue (loop i) (pt n) q = elim n [ zero ↦ zero | suc m ↦ m ]
ue (loop i) (node c) q = zero
ue (loop i) (seg n j) q = elim n [ zero ↦ zero | suc m ↦ m ]

abbrev wa : S¹ → C → ℕ
wa base (pt n) = elim n [ zero ↦ zero | suc m ↦ suc m ]
wa base (node c) = wa base c
wa base (seg zero j) = zero
wa base (seg (suc m) j) = suc m
wa (loop i) (pt n) = elim n [ zero ↦ zero | suc m ↦ suc m ]
wa (loop i) (node c) = wa (loop i) c
wa (loop i) (seg zero j) = zero
wa (loop i) (seg (suc m) j) = suc m

abbrev two : ℕ
two = suc (suc zero)
abbrev probe : (i j : 𝕀) → ℕ × ℕ × ℕ × ℕ
probe i j = (w2 (loop i) (seg two j) , we (loop i) (seg two j) , ue (loop i) (seg two j) (q0 (seg two j)) , wa (loop i) (seg two j))
