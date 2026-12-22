-- expect: accept
-- nf: total
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An application checked against a type LOOKS AHEAD to it when an argument that can only be
-- checked is about to meet a type not yet determined (docs/elaborator/s4 §4.5): in
-- `mapL (λ n. (n , n)) xs ⇐ List (ℕ × ℕ)` the λ's body is a tuple — only ever checked, never
-- inferred (§4.6) — and its domain `?A → ?B` is still open, so `mapL`'s result type meets the
-- expected `List (ℕ × ℕ)` first, settling `B`, and the tuple meets `ℕ × ℕ` instead of `?B`.
-- The equation is the one the mode switch states after the arguments; stating it at that moment
-- solves nothing that would not be solved then (metavariables are solved when forced, §5.3) and
-- happens where the argument, read structurally, would otherwise be refused — never for an
-- argument that synthesizes, so those elaborate exactly as without it. The walk starts at the argument that needs it, so arguments
-- before it — an explicit type parameter, a named implicit, an argument a later type depends on —
-- have been elaborated by then (`e1`, `t3`, `t22` below); where the REST of the type depends on
-- an argument not yet elaborated (`dep`) nothing is compared early.
pub data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  []  : List A
  ◌∷◌ : A → List A → List A

abbrev mapL : {A B : Type 0} → (A → B) → List A → List B
mapL f []       = []
mapL f (x ∷ xs) = f x ∷ mapL f xs

abbrev sumPairs : List (ℕ × ℕ) → ℕ
sumPairs []       = zero
sumPairs (p ∷ ps) = p.0 + p.1 + sumPairs ps

-- the λ's tuple body is checked against ℕ × ℕ: B came from the signature's result type
abbrev diag : List ℕ → List (ℕ × ℕ)
diag xs = mapL (λ n. (n , n)) xs

-- the same through an operator application and under a binder of the expected type
infixr 4 ◌<$>◌
abbrev ◌<$>◌ : {A B : Type 0} → (A → B) → List A → List B
f <$> xs = mapL f xs

abbrev diag2 : List ℕ → List (ℕ × (ℕ × ℕ))
diag2 xs = (λ n. (n , (n , suc n))) <$> xs

-- a record literal as the argument, its record type known only from the result
pub record Pt : Type 0 where
  pub px : ℕ
  pub py : ℕ

abbrev single : {A : Type 0} → A → List A
single a = a ∷ []

abbrev origin : List Pt
origin = single (record { px = zero ; py = suc zero })

-- the walk starts where it is needed: an explicit type parameter first, a named implicit
-- first, and a dependency on an EARLIER argument only are all past by then
abbrev mapE : (A : Type 0) {B : Type 0} → (A → B) → List A → List B
mapE A f xs = mapL f xs

abbrev e1 : List (ℕ × ℕ)
e1 = mapE ℕ (λ n. (n , n)) (zero ∷ [])

abbrev k3 : {A B : Type 0} → A → (ℕ → B) → A × B
k3 a f = (a , f zero)

abbrev t3 : ℕ × (ℕ × ℕ)
t3 = k3 {A = ℕ} zero (λ n. (n , suc n))

abbrev PathN : ℕ → ℕ → Type 0
PathN x y = (i : 𝕀) → ℕ [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev dp : {A : Type 0} → (n : ℕ) → PathN n n → (ℕ → A) → A
dp n p f = f n

abbrev t22 : ℕ × ℕ
t22 = dp zero (λ _. zero) (λ n. (n , n))

-- a first look (the tuple's λ component at `?A`) that STOPS — the rest of the type depends on
-- `n`, not yet elaborated — so the tuple is checked as before (`idN` settles `A`, then the λ is
-- fine); the later λ looks again from its own position, past `n`, and settles `B`
abbrev Q : ℕ → Type 0
Q zero    = ℕ
Q (suc _) = ℕ × ℕ

abbrev h5 : {A B : Type 0} → A × A → (n : ℕ) → Q n → (ℕ → B) → A × B
h5 p n q f = (p.0 , f n)

abbrev idN : ℕ → ℕ
idN n = n

abbrev p5 : (ℕ → ℕ) × (ℕ × ℕ)
p5 = h5 (idN , (λ n. suc n)) zero (suc zero) (λ m. (m , m))

-- a λ at an extension type whose family is the open implicit: under its dimension, the tuple
-- meets `?A`
abbrev PathT : (A : Type 0) → A → A → Type 0
PathT A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev idP : {A : Type 0} {x y : A} → PathT A x y → PathT A x y
idP p = p

abbrev p15 : (i : 𝕀) → (ℕ × ℕ) [ i = 0 ↦ (zero , zero) | i = 1 ↦ (zero , zero) ]
p15 = idP (λ i. (zero , zero))

-- a tuple-PATTERN binder needs its domain determined where it is taken apart: `ap`'s `A`
-- comes from the expected type
abbrev ap2 : {A B : Type 0} → (A → B) → (A → B)
ap2 f = f

abbrev swap : ℕ × ℕ → ℕ × ℕ
swap = ap2 (λ (a , b). (b , a))

-- a λ against the bare implicit itself (`id`'s `A`): the result type is that implicit
abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev t5 : ℕ → ℕ × ℕ
t5 = idf (λ n. (n , n))

-- a bare constructor, or a section of one, as the function argument: it η-expands against
-- `?A → ?B` and must then build a `?B` — a type it cannot name — so it needs the look-ahead as
-- the λ-wrapped form does
data Or (A B : Type 0) : Type 0 where
  inl : A → Or A B
  inr : B → Or A B

abbrev m1 : List (Or (ℕ × ℕ) ℕ)
m1 = mapL inl (diag (zero ∷ []))

abbrev m2 : List (List (ℕ × ℕ))
m2 = mapL (◌∷ []) (diag (zero ∷ []))

-- a λ as a constructor's FIELD at the type's open parameter
data Boxed (A : Type 0) : Type 0 where
  bx : A → Boxed A

abbrev unbox : {A : Type 0} → Boxed A → A
unbox (bx a) = a

abbrev k1 : ℕ → ℕ
k1 = unbox (bx (λ n. suc n))

-- an implicit given BY NAME after the argument that looks ahead: the walk makes its
-- metavariable as if it were omitted and the written argument is unified with it, so naming
-- an implicit never loses what omitting it had (`n1`/`n2` are the same program)
abbrev k6 : {A : Type 0} → (ℕ → A) → {B : Type 0} → B → A × B
k6 f b = (f zero , b)

abbrev n1 : (ℕ × ℕ) × ℕ
n1 = k6 (λ n. (n , n)) zero

abbrev n2 : (ℕ × ℕ) × ℕ
n2 = k6 (λ n. (n , n)) {B = ℕ} (suc zero)

-- a constructor of a parametrized type inside the λ, its type's parameter settled elsewhere to a
-- still-open one (`tprop` fixes `∥∥₁_rec`'s `P ≔ ∥ ?A ∥₁`): the tuple field would meet `?A` —
-- the shape `∥∥₁_rec ∥∥₁-prop (λ …. ∣ … ∣₁) e`
abbrev tprop : {A : Type 0} → IsProp ∥ A ∥₁
tprop = squash₁

abbrev t6 : ∥ ℕ ∥₁ → ∥ (ℕ × ℕ) ∥₁
t6 e = ∥∥₁_rec tprop (λ n. ∣ (n , n) ∣₁) e

-- a `[φ] →` in the argument's type is NOT entered by the structural look (the rules enter it only
-- inside a branch of φ): this program must be accepted,
-- and in particular the codomain `Q u`, a split on `i = 0`, is never instantiated outside
-- that branch (doing so makes the kernel panic)
abbrev Qn : ℕ → Type 0
Qn zero    = ℕ
Qn (suc _) = ℕ

abbrev gφ : (i : 𝕀) (u : [ i = 0 ] → ℕ) → ([ i = 0 ] → Qn u → ℕ) → ℕ
gφ i u h = zero

abbrev tφ : (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]
tφ = λ i. gφ i ([ i = 0 ↦ suc zero ]) (λ q. q)

-- a dependent result type: nothing is compared early (the argument decides the type), and the
-- application checks as it always did
abbrev P : ℕ → Type 0
P zero    = ℕ
P (suc _) = List ℕ

abbrev dep : (b : ℕ) → P b
dep zero    = suc zero
dep (suc _) = []

abbrev useDep : ℕ
useDep = dep zero + zero

abbrev inner : ℕ × (ℕ × ℕ) → ℕ × ℕ
inner t = t.1

abbrev total : ℕ
total = sumPairs (diag (suc zero ∷ suc (suc zero) ∷ [])) + sumPairs (mapL inner (diag2 (zero ∷ []))) + sumPairs (mapL (λ (q : Pt). (q.px , q.py)) origin) + useDep + sumPairs e1 + t3.1.1 + t22.0 + (t5 (suc zero)).0 + k1 zero + n2.1 + p5.0 p5.1.0 + (p15 0).0 + (swap (zero , suc zero)).0
