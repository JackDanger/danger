-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- 50 proofs that each force `fib 20` twice (= 6765, via two differently-spelled 20s): with a per-task
-- memo every proof's check recomputes both; a session-wide memo computed them once.
-- Eliminator-only evaluation benchmark ("the first real exercise of
-- eliminator-only evaluation performance"). Not a fixture: nothing here has a pinned verdict;
-- bench/README.md says how to run it and what was measured.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data PUnit {ℓ} : Type ℓ where
  tt : PUnit

Below {ℓ} : (P : ℕ → Type ℓ) → ℕ → Type ℓ
Below = λ P n. elim ℕ {ℓ + 1} (λ _. Type ℓ) (PUnit {ℓ}) (λ k B. {fst : P k; snd : B}) n

below {ℓ} : (P : ℕ → Type ℓ) → ((n : ℕ) → Below {ℓ} P n → P n) → (n : ℕ) → Below {ℓ} P n
below = λ P F n. elim ℕ {ℓ} (λ n. Below {ℓ} P n) tt (λ k b. record {fst = F k b; snd = b}) n

rec {ℓ} : (P : ℕ → Type ℓ) → ((n : ℕ) → Below {ℓ} P n → P n) → (n : ℕ) → P n
rec = λ P F n. F n (below {ℓ} P F n)

add : ℕ → ℕ → ℕ
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k ih. suc ih) m

double : ℕ → ℕ
double = rec {0} (λ _. ℕ) (λ n. elim ℕ {0} (λ n. Below {0} (λ _. ℕ) n → ℕ) (λ _. zero) (λ k _ b. suc (suc b.fst)) n)

doubleE : ℕ → ℕ
doubleE = λ n. elim ℕ {0} (λ _. ℕ) zero (λ k ih. suc (suc ih)) n

fib : ℕ → ℕ
fib = rec {0} (λ _. ℕ) (λ n. elim ℕ {0} (λ n. Below {0} (λ _. ℕ) n → ℕ) (λ _. zero) (λ k _. elim ℕ {0} (λ k. Below {0} (λ _. ℕ) (suc k) → ℕ) (λ _. suc zero) (λ j _ b. add b.snd.fst b.fst) k) n)

EqN : ℕ → ℕ → Type 1
EqN = λ m n. (P : ℕ → Type 0) → P m → P n

five : ℕ
five = suc (suc (suc (suc (suc zero))))

ten : ℕ
ten = add five five

twenty : ℕ
twenty = add ten ten

twenty2 : ℕ
twenty2 = add five (add ten five)

big : ℕ
big = fib twenty

big2 : ℕ
big2 = fib twenty2

q0 : EqN big big2
q0 = λ P p. p

q1 : EqN big big2
q1 = λ P p. p

q2 : EqN big big2
q2 = λ P p. p

q3 : EqN big big2
q3 = λ P p. p

q4 : EqN big big2
q4 = λ P p. p

q5 : EqN big big2
q5 = λ P p. p

q6 : EqN big big2
q6 = λ P p. p

q7 : EqN big big2
q7 = λ P p. p

q8 : EqN big big2
q8 = λ P p. p

q9 : EqN big big2
q9 = λ P p. p

q10 : EqN big big2
q10 = λ P p. p

q11 : EqN big big2
q11 = λ P p. p

q12 : EqN big big2
q12 = λ P p. p

q13 : EqN big big2
q13 = λ P p. p

q14 : EqN big big2
q14 = λ P p. p

q15 : EqN big big2
q15 = λ P p. p

q16 : EqN big big2
q16 = λ P p. p

q17 : EqN big big2
q17 = λ P p. p

q18 : EqN big big2
q18 = λ P p. p

q19 : EqN big big2
q19 = λ P p. p

q20 : EqN big big2
q20 = λ P p. p

q21 : EqN big big2
q21 = λ P p. p

q22 : EqN big big2
q22 = λ P p. p

q23 : EqN big big2
q23 = λ P p. p

q24 : EqN big big2
q24 = λ P p. p

q25 : EqN big big2
q25 = λ P p. p

q26 : EqN big big2
q26 = λ P p. p

q27 : EqN big big2
q27 = λ P p. p

q28 : EqN big big2
q28 = λ P p. p

q29 : EqN big big2
q29 = λ P p. p

q30 : EqN big big2
q30 = λ P p. p

q31 : EqN big big2
q31 = λ P p. p

q32 : EqN big big2
q32 = λ P p. p

q33 : EqN big big2
q33 = λ P p. p

q34 : EqN big big2
q34 = λ P p. p

q35 : EqN big big2
q35 = λ P p. p

q36 : EqN big big2
q36 = λ P p. p

q37 : EqN big big2
q37 = λ P p. p

q38 : EqN big big2
q38 = λ P p. p

q39 : EqN big big2
q39 = λ P p. p

q40 : EqN big big2
q40 = λ P p. p

q41 : EqN big big2
q41 = λ P p. p

q42 : EqN big big2
q42 = λ P p. p

q43 : EqN big big2
q43 = λ P p. p

q44 : EqN big big2
q44 = λ P p. p

q45 : EqN big big2
q45 = λ P p. p

q46 : EqN big big2
q46 = λ P p. p

q47 : EqN big big2
q47 = λ P p. p

q48 : EqN big big2
q48 = λ P p. p

q49 : EqN big big2
q49 = λ P p. p
