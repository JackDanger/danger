-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- theory/HU2CoeAtAComposite with the face written 0 = x: the line's variable occurs in it all the same, so ∀x drops it.

row {α} : (r r' j k : 𝕀) → (φ : 𝔽) → (b : (x z : 𝕀) → [z = j ∨ (φ ∨ x = 0)] → Type α)
  → (m : hcom j k (Type α) [φ ∨ r = 0 ↦ z. b r z *] (b r j *))
  → Sub (hcom j k (Type α) [φ ∨ r' = 0 ↦ z. b r' z *] (b r' j *))
      [⊤ ↦ coe r r' (x. hcom j k (Type α) [φ ∨ 0 = x ↦ z. b x z *] (b x j *)) m]
row = λ (r r' j k : 𝕀) (φ : 𝔽) b m.
  in_s (let N : (w z : 𝕀) → [φ] → b w z *
             = λ (w z : 𝕀). λ [φ]. coe k z (z'. b w z' *) (coe r w (x. b x k *) m) in
       let O : (z : 𝕀) → b r j *
             = λ (z : 𝕀). hcom k z (b r j *)
                 [φ ∨ r = 0 ↦ v. coe v j (z'. b r z' *) (coe k v (z'. b r z' *) m)]
                 (cap j k (b r j *) [φ ∨ r = 0 ↦ z'. b r z' *] m) in
       let P : b r' j *
             = hcom r r' (b r' j *)
                 [ φ     ↦ x. coe x r' (x'. b x' j *) (N x j *)
                 | j = k ↦ x. coe x r' (x'. b x' j *) (coe r x (x'. b x' j *) m) ]
                 (coe r r' (x'. b x' j *) (O j)) in
       let Q : (z : 𝕀) → [φ ∨ r' = 0] → b r' z *
             = λ (z : 𝕀). λ [φ ∨ r' = 0]. hcom j z (b r' z *)
                 [ φ      ↦ v. coe v z (z'. b r' z' *) (N r' v *)
                 | r = r' ↦ v. coe v z (z'. b r' z' *) (coe k v (z'. b r' z' *) m) ]
                 (coe j z (z'. b r' z' *) P) in
       let H : b r' j *
             = hcom j k (b r' j *)
                 [ φ ∨ r' = 0 ↦ v. coe v j (z'. b r' z' *) (Q v *)
                 | r = r'     ↦ v. O v ]
                 P in
       box j k (b r' j *) [φ ∨ r' = 0 ↦ (z. b r' z *) (Q k *)] H)
