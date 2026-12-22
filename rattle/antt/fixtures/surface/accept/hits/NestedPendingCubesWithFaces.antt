-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Four nested path-constructor patterns with faces and a recursed ℕ field beneath them: every
-- `loop` case's cube stays pending while the next field is split at its type (no variable it
-- owes is split), so each such split's motive is read back from a goal whose faces are the
-- VALUES of the sibling `base` cases. When those values stood in the goal as the cases' whole
-- compiled terms, each motive carried their copies, whose own motives carried copies of theirs:
-- the term grew ×13–18 per nested cube and this function took 37 M elaboration steps — rejected
-- at the default step limit — where three fields took 1.3 M and one took 4.7 k. Under
-- matches §14 each such `base` case is an
-- auxiliary definition over the entries it uses, the faces name it by reference, the kernel
-- checks it once, and the function is admitted well inside the limit with the value below.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data W : Type 0 where
  w : S¹ → S¹ → S¹ → S¹ → ℕ → W
abbrev fg : W → ℕ → ℕ
fg (w base base base base zero) acc = acc
fg (w base base base base (suc m)) acc = fg (w base base base base m) (suc acc)
fg (w base base base (loop l) zero) acc = acc
fg (w base base base (loop l) (suc m)) acc = fg (w base base base (loop l) m) (suc acc)
fg (w base base (loop k) base zero) acc = acc
fg (w base base (loop k) base (suc m)) acc = fg (w base base (loop k) base m) (suc acc)
fg (w base base (loop k) (loop l) zero) acc = acc
fg (w base base (loop k) (loop l) (suc m)) acc = fg (w base base (loop k) (loop l) m) (suc acc)
fg (w base (loop j) base base zero) acc = acc
fg (w base (loop j) base base (suc m)) acc = fg (w base (loop j) base base m) (suc acc)
fg (w base (loop j) base (loop l) zero) acc = acc
fg (w base (loop j) base (loop l) (suc m)) acc = fg (w base (loop j) base (loop l) m) (suc acc)
fg (w base (loop j) (loop k) base zero) acc = acc
fg (w base (loop j) (loop k) base (suc m)) acc = fg (w base (loop j) (loop k) base m) (suc acc)
fg (w base (loop j) (loop k) (loop l) zero) acc = acc
fg (w base (loop j) (loop k) (loop l) (suc m)) acc = fg (w base (loop j) (loop k) (loop l) m) (suc acc)
fg (w (loop i) base base base zero) acc = acc
fg (w (loop i) base base base (suc m)) acc = fg (w (loop i) base base base m) (suc acc)
fg (w (loop i) base base (loop l) zero) acc = acc
fg (w (loop i) base base (loop l) (suc m)) acc = fg (w (loop i) base base (loop l) m) (suc acc)
fg (w (loop i) base (loop k) base zero) acc = acc
fg (w (loop i) base (loop k) base (suc m)) acc = fg (w (loop i) base (loop k) base m) (suc acc)
fg (w (loop i) base (loop k) (loop l) zero) acc = acc
fg (w (loop i) base (loop k) (loop l) (suc m)) acc = fg (w (loop i) base (loop k) (loop l) m) (suc acc)
fg (w (loop i) (loop j) base base zero) acc = acc
fg (w (loop i) (loop j) base base (suc m)) acc = fg (w (loop i) (loop j) base base m) (suc acc)
fg (w (loop i) (loop j) base (loop l) zero) acc = acc
fg (w (loop i) (loop j) base (loop l) (suc m)) acc = fg (w (loop i) (loop j) base (loop l) m) (suc acc)
fg (w (loop i) (loop j) (loop k) base zero) acc = acc
fg (w (loop i) (loop j) (loop k) base (suc m)) acc = fg (w (loop i) (loop j) (loop k) base m) (suc acc)
fg (w (loop i) (loop j) (loop k) (loop l) zero) acc = acc
fg (w (loop i) (loop j) (loop k) (loop l) (suc m)) acc = fg (w (loop i) (loop j) (loop k) (loop l) m) (suc acc)
abbrev probe : (i j k l : 𝕀) → ℕ
probe i j k l = fg (w (loop i) (loop j) (loop k) (loop l) (suc (suc (suc zero)))) (suc (suc zero))
