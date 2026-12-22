-- Modified by Anthropic, 2026-12-13

Nat : Type 3
Nat = (N : Type 2) → (N → N) → N → N
add : Nat → Nat → Nat
add = λ a b N s z. a N s (b N s z)
mul : Nat → Nat → Nat
mul = λ a b N s z. a N (b N s) z
Eq {α} : (A : Type α) → A → A → Type (α + 1)
Eq = λ A x y. (P : A → Type α) → P x → P y
refl {α} : (A : Type α) → (x : A) → Eq {α} A x x
refl = λ A x P px. px
n2 : Nat
n2 = λ N s z. s (s z)
n5 : Nat
n5 = λ N s z. s (s (s (s (s z))))
n10 : Nat
n10 = mul n2 n5
n10b : Nat
n10b = mul n5 n2
n100 : Nat
n100 = mul n10 n10
n100b : Nat
n100b = mul n10b n10b
n10k : Nat
n10k = mul n100 n100
n10kb : Nat
n10kb = mul n100b n100b
n1M : Nat
n1M = mul n10k n100
n1Mb : Nat
n1Mb = mul n10kb n100b
n10M : Nat
n10M = mul n1M n10
n10Mb : Nat
n10Mb = mul n1Mb n10b
n5M : Nat
n5M = mul n1M n5
n10Ma : Nat
n10Ma = add n5M n5M
