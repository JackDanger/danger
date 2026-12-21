-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The call varies a field in each of its first two arguments, and each argument's comparison with its pattern must wait for a blank of its own, `m` and `n`. Each comparison has a
-- run of its own, for which the member read off that argument waits. The call's own term waits for both, one stand-in inside the other. The call's type
-- mentions both members, as in accept/clauses/ACallsTypeThatMentionsAMemberReadOffDoesNotWaitForItself.antt.
-- The same text with `n` decided so that the second argument's comparison fails: reject/clauses/MembersReadOffTwoArgumentsWaitEachForItsOwnTwin.antt.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev F : ℕ → Type 0
F zero = ℕ → ℕ
F (suc n) = ℕ

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev «use» : (n : ℕ) → F n → ℕ
«use» zero g = g zero
«use» (suc n) y = dbl y

abbrev sel : ℕ → ℕ → ℕ
sel zero a = suc a
sel (suc m) a = zero

abbrev pty : (m a : ℕ) → ℕ → F (sel m a)
pty zero a y = y
pty (suc m) a y = λ k. k

data P : Type 0 where
  mk : (a : ℕ) → F a → P

abbrev useP : P → ℕ
useP (mk a y) = «use» a y

abbrev add : ℕ → ℕ → ℕ
add zero b = b
add (suc a) b = suc (add a b)

abbrev vapp : {n k : ℕ} → Vec ℕ n → Vec ℕ k → Vec ℕ (add n k)
vapp nil w = w
vapp (cons x xs) w = cons x (vapp xs w)

abbrev gv2 : (p : P) → (q : P) → ℕ → Vec ℕ (useP p) → Vec ℕ (useP q) → Vec ℕ (add (useP p) (useP q))
gv2 (mk zero g) q k v w = vapp v w
gv2 (mk (suc a) y) (mk zero h) k v w = vapp v w
gv2 (mk (suc a) y) (mk (suc b) z) zero v w = vapp v w
gv2 (mk (suc a) y) (mk (suc b) z) (suc k) v w = let m : ℕ = _ in let n : ℕ = _ in let r : Vec ℕ (add (useP (mk (suc a) y)) (useP (mk (suc b) z))) = gv2 (mk (sel m a) (pty m a y)) (mk (sel n b) (pty n b z)) k v w in let e1 : Eq ℕ m zero = rfl in let e2 : Eq ℕ n zero = rfl in r
