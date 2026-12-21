-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An argument that is an APPLICATION of a definition makes the spine look ahead too, when that
-- application will itself look ahead and the type it meets is not yet determined
-- (docs/elaborator/s4 §4.5).
-- In `bind xs nilP (λ n. mapL (λ m. (n , m)) ys) ⇐ List (ℕ × ℕ)` the λ's body is an application. It
-- synthesizes, so by itself it asks for nothing; but it is checked against `List ?B` by a spine of its
-- own, which looks ahead to THAT type for its λ's tuple, and with `?B` still open the tuple would be refused
-- (`ExpectedRecord`). What determines `?B` is the outer application's expected type.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

abbrev mapL : {A B : Type 0} → (A → B) → List A → List B
mapL f [] = []
mapL f (x ∷ xs) = f x ∷ mapL f xs

-- a witness whose type mentions the result's parameter and nothing else, as `∥∥₁-prop`'s does
data Empty? (A : Type 0) : Type 0 where
  any : Empty? A

abbrev nilP : {B : Type 0} → Empty? (List B)
nilP = any

-- the result type `P` is first met through the witness: `P := List ?B`
abbrev bind : {A P : Type 0} → List A → Empty? P → (A → P) → P → P
bind [] w f d = d
bind (x ∷ xs) w f d = f x

-- the λ leads to an application whose own λ leads to a tuple
abbrev pairs : List ℕ → List ℕ → List (ℕ × ℕ)
pairs xs ys = bind xs nilP (λ n. mapL (λ m. (n, m)) ys) []

-- the application stands as the argument itself, and two deep
abbrev twice : {P : Type 0} → Empty? P → P → P
twice w p = p

abbrev deep : List ℕ → List (ℕ × ℕ)
deep ys = twice nilP (twice nilP (mapL (λ m. (m, m)) ys))

-- through an operator
infixr 4 ◌<$>◌
abbrev ◌<$>◌ : {A B : Type 0} → (A → B) → List A → List B
f <$> xs = mapL f xs

abbrev op : List ℕ → List (ℕ × ℕ)
op ys = twice nilP ((λ m. (m, zero)) <$> ys)

-- an expected type that has to be unfolded
abbrev Rel : ℕ → Type 0
Rel a = List (ℕ × ℕ)

abbrev unfolded : (a : ℕ) → List ℕ → List ℕ → Rel a
unfolded a xs ys = bind xs nilP (λ n. mapL (λ m. (n, m)) ys) []

-- nothing is asked where every argument synthesizes: this elaborates as it did
abbrev plain : List ℕ → List ℕ
plain ys = twice nilP (mapL suc ys)

-- a `let` that is the argument itself leads to the application
abbrev viaLet : List ℕ → List (ℕ × ℕ)
viaLet ys = twice nilP (let z = zero in mapL (λ m. (m, z)) ys)

-- An application asks EARLIER in the spine than the λ that needs the type: its walk stops at the
-- over-applied position, where `?T` is not yet a function type, and must not bar the walk that the
-- last λ asks for once `wit2` has made it one.
data Tag (A : Type 0) (n : ℕ) : Type 0 where
  tag : A → Tag A n

abbrev mapT : {A B : Type 0} {n : ℕ} → (A → B) → Tag A n → Tag B n
mapT f (tag a) = tag (f a)

abbrev app : {n : ℕ} {T : Type 0} → Tag (ℕ × ℕ) n → Empty? T → T → T
app t w d = d

abbrev wit2 : {B : Type 0} → Empty? ((ℕ → B) → List B)
wit2 = any

abbrev dflt : {B : Type 0} → (ℕ → B) → List B
dflt f = []

abbrev notBarred : Tag ℕ zero → List (ℕ × ℕ)
notBarred ys = app (mapT (λ m. (m, m)) ys) wit2 dflt (λ x. (x, x))

-- the same with two applications that would ask before it
abbrev app2 : {n m : ℕ} {T : Type 0} → Tag (ℕ × ℕ) n → Tag (ℕ × ℕ) m → Empty? T → T → T
app2 s t w d = d

abbrev notBarredByTwo : Tag ℕ zero → List (ℕ × ℕ)
notBarredByTwo ys = app2 (mapT (λ m. (m, m)) ys) (mapT (λ m. (m, m)) ys) wit2 dflt (λ x. (x, x))

-- after such a stop no application may ask, and the reading goes on behind it: here the tuple's first
-- component is an application that would have asked, and its second a λ that needs the walk
data Idx (n : ℕ) : Type 0 where
  idx : Idx n

abbrev g : {n : ℕ} {B C : Type 0} → Tag (ℕ × ℕ) n → (x : ℕ) → Idx x → (List C × (ℕ → B)) → List B
g t x i p = []

abbrev behindAnAsker : Tag ℕ zero → List ℕ → List (ℕ × ℕ)
behindAnAsker ys zs = g (mapT (λ m. (m, m)) ys) zero idx (mapL (λ m. m ∷ []) zs, λ x. (x, x))

-- two walks pass the omitted `{W}`: they share one metavariable
data Tg (P B : Type 0) : Type 0 where
  tg0 : Tg P B

abbrev tg : {X : Type 0} → Tg (ℕ → List X) X
tg = tg0

abbrev witZ : {Z : Type 0} → Empty? (List (ℕ × Z))
witZ = any

abbrev hW : {Q P B : Type 0} → Empty? Q → Q → Tg P B → (ℕ → B) → {W : Type 0} → W → P → P
hW w q t f x d = d

abbrev twoWalks : List ℕ → List (ℕ × ℕ)
twoWalks ys = hW witZ (mapL (λ m. (m, zero)) ys) tg (λ n. (n, n)) zero (λ k. []) zero
