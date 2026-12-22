-- expect: accept
-- nf: notTwice
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Transport along univalence computes (docs/kernel/universe.md "Coercion at V", the redtt form
-- of App. B's rule): coe 0⇝1 (x. V x A B e) a ≡ coe 0⇝1 (_. B) (e.0 a), and coe at a closed data
-- sort is the identity (docs/kernel/kan-data.md), so transporting a closed boolean along
-- `ua notEquiv` applies `not`. The contractibility half of the equivalence is a parameter: the
-- forward rule never inspects it (backward, coe 1⇝0 goes through the center of contraction and
-- would). `notTwice` transports there and back again and is pinned as the normal form `true`
-- under the abstract proof.

data Bool : Type 0 where
  true  : Bool
  false : Bool

not : Bool → Bool
not = λ b. elim Bool {0} (λ _. Bool) false true b

IsEquivNot : Type 0
IsEquivNot = (b : Bool) → IsContr {0} (Fiber {0} Bool Bool not b)

notEquiv : IsEquivNot → Equiv {0} Bool Bool
notEquiv = λ c. record { 0 = not; 1 = c }

uaNot : IsEquivNot → Path (Type 0) Bool Bool
uaNot = λ c. ⟨x⟩ V x Bool Bool (notEquiv c)

transport : (A B : Type 0) → Path (Type 0) A B → A → B
transport = λ A B p a. coe 0 1 (x. p @ x) a

notByTransport : IsEquivNot → Bool → Bool
notByTransport = λ c. transport Bool Bool (uaNot c)

onTrue : (c : IsEquivNot) → Path Bool (notByTransport c true) false
onTrue = λ c. ⟨_⟩ false

onFalse : (c : IsEquivNot) → Path Bool (notByTransport c false) true
onFalse = λ c. ⟨_⟩ true

notTwice : IsEquivNot → Bool
notTwice = λ c. notByTransport c (notByTransport c true)

-- to the middle of the line the transported value is a vin over the starting point
toTheMiddle : (c : IsEquivNot) (j : 𝕀) → V j Bool Bool (notEquiv c)
toTheMiddle = λ c (j : 𝕀). coe 0 j (x. uaNot c @ x) true

middleIsVin : (c : IsEquivNot) (j : 𝕀)
            → Path (V j Bool Bool (notEquiv c)) (toTheMiddle c j) (vin j Bool Bool (notEquiv c) true (coe 0 j (z. Bool) false))
middleIsVin = λ c (j : 𝕀). ⟨_⟩ toTheMiddle c j
