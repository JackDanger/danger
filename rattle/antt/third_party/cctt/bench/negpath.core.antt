-- Modified by Anthropic, 2026-12-13

-- cctt's negPath benchmark (tests/bench/negPath.cctt), transcribed: transport along the path
-- `ua notEquiv` composed with itself n times IN THE UNIVERSE — so the line is n V types and n
-- formal composite types, and the transport is `coe` through composites (the hand-written
-- rule) and through V (the spliced prelude term). Not a fixture: bench/README.md says how to run
-- it and what was measured. The contractibility half of the equivalence is left abstract (a
-- postulated IsEquivNot): forward transport never inspects it, as in cctt.

data Bool : Type 0 where
  true  : Bool
  false : Bool

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

not : Bool → Bool
not = λ b. elim Bool {0} (λ _. Bool) false true b

IsEquivNot : Type 0
IsEquivNot = (b : Bool) → IsContr {0} (Fiber {0} Bool Bool not b)

uaNot : IsEquivNot → Path (Type 0) Bool Bool
uaNot = λ c. ⟨x⟩ V x Bool Bool (record { 0 = not; 1 = c })

-- path composition in the universe: a formal composite type
transU : (A B C : Type 0) → Path (Type 0) A B → Path (Type 0) B C → Path (Type 0) A C
transU = λ A B C p q. ⟨i⟩ hcom 0 1 (Type 0) [i = 0 ↦ j. A | i = 1 ↦ j. q @ j] (p @ i)

-- negPath composed n times onto refl, by the eliminator on n: refl, refl ∙ uaNot, (refl ∙ uaNot) ∙ uaNot, …
-- (n V types and n formal composites on the line)
powPath : IsEquivNot → ℕ → Path (Type 0) Bool Bool
powPath = λ c n. elim ℕ {1} (λ _. Path (Type 0) Bool Bool) (⟨i⟩ Bool)
  (λ m p. transU Bool Bool Bool p (uaNot c)) n

transportPow : IsEquivNot → ℕ → Bool → Bool
transportPow = λ c n b. coe 0 1 (i. powPath c n @ i) b

double : ℕ → ℕ
double = λ n. elim ℕ {0} (λ _. ℕ) zero (λ k ih. suc (suc ih)) n

n1 : ℕ
n1 = suc zero
n4 : ℕ
n4 = double (double n1)
n1k : ℕ
n1k = double (double (double (double (double (double (double (double n4)))))))
n8k : ℕ
n8k = double (double (double n1k))
n131k : ℕ
n131k = double (double (double (double n8k)))
n262k : ℕ
n262k = double n131k
n1m : ℕ
n1m = double (double n262k)

-- the measured terms: not applied n times to true (false at n1, true at every even n after)
t1 : IsEquivNot → Bool
t1 = λ c. transportPow c n1 true
t4 : IsEquivNot → Bool
t4 = λ c. transportPow c n4 true
t1k : IsEquivNot → Bool
t1k = λ c. transportPow c n1k true
t8k : IsEquivNot → Bool
t8k = λ c. transportPow c n8k true
t131k : IsEquivNot → Bool
t131k = λ c. transportPow c n131k true
t262k : IsEquivNot → Bool
t262k = λ c. transportPow c n262k true
t1m : IsEquivNot → Bool
t1m = λ c. transportPow c n1m true
