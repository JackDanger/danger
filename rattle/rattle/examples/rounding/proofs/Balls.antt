-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Arithmetic on reals that are known to within an error, with 256 places after the point.

from Prim.Native.Nat use max, suc, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌≤◌
from Rattle.core.specs.Numbers.Elementary use signed
from RattleFloats.Proofs.Real use rat-mul, rat-sub, rat_mono, rat_reflects, total
use RattleFloats.Solve.Rat as S
from RattleFloats.Solve.Real use alike, atom, follows, lin, of_≡, to_≡, ◌&◌
from native.Nat use div-add-mod, mod-lt
from reals.Dedekind use ℝ
from reals.Dedekind.Real use ℝ_archimedean, ℝ_complete, ℝ_field
from reals.Field.CompleteField use
    In, neg, rat, whole, 𝟘, 𝟙, ◌*◌ as ◌*ℝ◌, ◌+◌ as ◌+ℝ◌, ◌-◌ as ◌-ℝ◌, ◌≤±◌, ◌≤◌ as ◌≤ℝ◌
from reals.Field.Size use
    whole-add, whole-mul, whole-pos, whole-suc, whole_mono, whole_nonneg, ≤±-mul, ≤±_cancel
from reals.Rational.Dec use T
use reals.Rational.Rat as Q
from reals.Rational.Rat use nat, whole_part, ℚ, ◌*◌ as ◌*ℚ◌, ◌-◌ as ◌-ℚ◌
from reals.Rational.RatLaws use <-whole_part, leb→≤, nat_reflects, whole_part-≤, ≤→leb
from reals.Solver.Linear use ◌▸◌
from std.Bool use Bool, cond, false, true
from std.Logic use inl, inr, ◌⊎◌
from std.Path use ap, refl, subst, sym, ◌∙◌, ◌≡◌

abbrev pub unit : ℕ
unit = 0x10000000000000000000000000000000000000000000000000000000000000000

pub record Ball : Type 0 where
  pub plus : ℕ
  pub minus : ℕ
  pub error : ℕ

abbrev pub ball : (plus minus error : ℕ) → Ball
ball p m e = record { plus = p; minus = m; error = e }

abbrev pub center : Ball → ℝ
center b = whole b.plus -ℝ whole b.minus

abbrev pub Holds : Ball → ℝ → Type 0
Holds b x = whole unit *ℝ x -ℝ center b ≤± whole b.error

abbrev pub size : Ball → ℕ
size b = b.plus + b.minus + b.error

-- It is 0 unless the ball is above 0.
abbrev pub lowest : Ball → ℕ
lowest b = b.plus - (b.minus + b.error)

abbrev pub exact : ℕ → Ball
exact n = ball n 0 0

abbrev pub opposite : Ball → Ball
opposite b = ball b.minus b.plus b.error

abbrev pub with_sign : (is_negative : Bool) → Ball → Ball
with_sign s b = cond s (opposite b) b

-- How far the ball is from 0.
abbrev pub clearance : Ball → ℕ
clearance b = max (lowest b) (lowest (opposite b))

unfoldable pub add : Ball → Ball → Ball
add a b =
    let plus = a.plus + b.plus in
    let minus = a.minus + b.minus in ball (plus - minus) (minus - plus) (a.error + b.error)

unfoldable pub over : Ball → ℕ → Ball
over b n = ball (b.plus / n) (b.minus / n) (b.error / n + 2)

unfoldable pub mul : Ball → Ball → Ball
mul a b =
    over
      (ball (a.plus * b.plus + a.minus * b.minus) (a.plus * b.minus + a.minus * b.plus)
        (size a * b.error + (b.plus + b.minus) * a.error))
      unit

abbrev of_size : ℚ → Ball
of_size q = ball (whole_part (nat unit *ℚ q)) 0 1

unfoldable pub of_rat : ℚ → Ball
of_rat q = cond (Q.leb Q.𝟘 q) (of_size q) (opposite (of_size (Q.neg q)))

-- ---- Naturals as reals

pub real-add : (m n : ℕ) → whole {R = ℝ} (m + n) ≡ whole m +ℝ whole n
real-add m n = whole-add m n

pub real-mul : (m n : ℕ) → whole {R = ℝ} (m * n) ≡ whole m *ℝ whole n
real-mul m n = whole-mul m n

pub ruleset embedding = (real-add, real-mul)

pub lifted : (m n : ℕ) → m ≤ n → whole {R = ℝ} m ≤ℝ whole n
lifted = whole_mono ℝ

pub lifted_≡ : (m n : ℕ) → m ≡ n → (whole {R = ℝ} m ≤ℝ whole n) × (whole {R = ℝ} n ≤ℝ whole m)
lifted_≡ m n e = (lifted m n (omega only e), lifted n m (omega only e))

pub counts : (n : ℕ) → 𝟘 {R = ℝ} ≤ℝ whole n
counts = whole_nonneg ℝ

pub lowered : (m n : ℕ) → whole {R = ℝ} m ≤ℝ whole n → m ≤ n
lowered m n h = nat_reflects m n (rat_reflects _ _ h)

pub floored : (m n : ℕ) → 0 < n → In {R = ℝ} 𝟘 (whole n) (whole m -ℝ whole n *ℝ whole (m / n))
floored m n positive =
    (lifted_≡ _ _ (div-add-mod m n)
      & counts (m % n)
      & lifted (m % n) n (omega only (mod-lt m positive)))
    ▸ simp embedding λ h. lin h (reify atom) unfold follows in tt

pub canceled : (n : ℕ) (x y : ℝ) → 0 < n → x *ℝ whole n ≤± y *ℝ whole n → x ≤± y
canceled n x y positive = ≤±_cancel (whole n) x y (whole-pos ℝ n positive)

pub rat-neg : (q : ℚ) → rat {R = ℝ} (Q.neg q) ≡ neg (rat q)
rat-neg q =
    let same : Q.neg q ≡ Q.𝟘 -ℚ q = S.ring (reify S.atom) unfold alike in tt in
    to_≡ (lin (of_≡ (ap rat same ∙ rat-sub Q.𝟘 q)) (reify atom) unfold follows in tt)

-- ---- Each operation holds its result

pub within_size : {b : Ball} {x : ℝ} → Holds b x → whole unit *ℝ x ≤± whole (size b)
within_size {b} h =
    simp embedding (lin (h & counts b.plus & counts b.minus) (reify atom) unfold follows in tt)

pub above_lowest :
    {b : Ball} {x : ℝ} → Holds b x → 0 < lowest b → whole (lowest b) ≤ℝ whole unit *ℝ x
above_lowest {b} h positive =
    lifted (lowest b + b.minus + b.error) b.plus (omega only positive)
    ▸ simp embedding λ it. lin (h & it) (reify atom) unfold follows in tt

pub holds_one : Holds (exact unit) 𝟙
holds_one = lin tt (reify atom) unfold follows in tt

pub holds_zero : Holds (exact 0) 𝟘
holds_zero = lin tt (reify atom) unfold follows in tt

pub holds_opposite : {b : Ball} {x : ℝ} → Holds b x → Holds (opposite b) (neg x)
holds_opposite h = lin h (reify atom) unfold follows in tt

pub holds_signed : {b : Ball} {x : ℝ} (s : Bool) → Holds b x → Holds (with_sign s b) (signed s x)
holds_signed false h = h
holds_signed true h = lin h (reify atom) unfold follows in tt

pub over_near : (b : Ball) (n : ℕ) (x : ℝ)
    → 0 < n
    → x -ℝ center b ≤± whole b.error
    → x -ℝ whole n *ℝ center (over b n) ≤± whole n *ℝ whole (over b n).error
unfolding over
over_near b n x positive h =
    let it : x -ℝ whole n *ℝ (whole (b.plus / n) -ℝ whole (b.minus / n))
        ≤± whole n *ℝ whole (b.error / n + 2) =
      simp embedding (
        lin
          (h & floored b.plus n positive & floored b.minus n positive & floored b.error n positive)
          (reify atom) unfold follows in tt) in
    it

divided_within : (b : Ball) (n : ℕ) (x : ℝ)
    → 0 < n
    → whole n *ℝ x -ℝ center b ≤± whole b.error
    → x -ℝ center (over b n) ≤± whole (over b n).error
divided_within b n x positive h =
    canceled n _ _ positive (lin (over_near b n _ positive h) (reify atom) unfold follows in tt)

pub holds_over : {b : Ball} (n : ℕ) (x : ℝ) → 0 < n → Holds b (whole n *ℝ x) → Holds (over b n) x
holds_over {b} n x positive h =
    divided_within b n _ positive (lin h (reify atom) unfold follows in tt)

pub holds_add : {a b : Ball} {x y : ℝ} → Holds a x → Holds b y → Holds (add a b) (x +ℝ y)
unfolding add
holds_add {a} {b} {x} {y} h k =
    net (a.plus + b.plus) (a.minus + b.minus) (a.error + b.error)
      (simp embedding (lin (h & k) (reify atom) unfold follows in tt))
  where
    net : (p m e : ℕ)
        → whole unit *ℝ (x +ℝ y) -ℝ (whole p -ℝ whole m) ≤± whole e
        → whole unit *ℝ (x +ℝ y) -ℝ (whole (p - m) -ℝ whole (m - p)) ≤± whole e
    net p m e near =
        lifted_≡ (p - m + m) (m - p + p) omega
        ▸ simp embedding λ it. lin (near & it) (reify atom) unfold follows in tt

pub holds_mul : {a b : Ball} {x y : ℝ} → Holds a x → Holds b y → Holds (mul a b) (x *ℝ y)
unfolding mul
holds_mul {a} {b} {x} {y} h k = divided_within _ unit _ omega product
  where
    product :
        whole unit *ℝ (whole unit *ℝ (x *ℝ y))
          -ℝ (whole (a.plus * b.plus + a.minus * b.minus)
              -ℝ whole (a.plus * b.minus + a.minus * b.plus))
        ≤± whole ((a.plus + a.minus + a.error) * b.error + (b.plus + b.minus) * a.error)
    product =
        let first : whole unit *ℝ x ≤± whole a.plus +ℝ whole a.minus +ℝ whole a.error =
          lin (h & counts a.plus & counts a.minus) (reify atom) unfold follows in tt in
        let second : center b ≤± whole b.plus +ℝ whole b.minus =
          lin (counts b.plus & counts b.minus) (reify atom) unfold follows in tt in
        simp embedding
          (lin (≤±-mul _ _ _ _ first k & ≤±-mul _ _ _ _ second h) (reify atom) unfold follows in tt)

pub of_leb : {p q : ℚ} → Q.leb p q ≡ true → rat {R = ℝ} p ≤ℝ rat q
of_leb {p} {q} e = rat_mono p q (leb→≤ p q (subst T (sym e) tt))

pub of_not_leb : {p q : ℚ} → Q.leb p q ≡ false → ¬ (rat {R = ℝ} p ≤ℝ rat q)
of_not_leb {p} {q} e h = subst T e (≤→leb p q (rat_reflects p q h))

pub cases : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
cases true = inl refl
cases false = inr refl

holds_size : (q : ℚ) → 𝟘 ≤ℝ rat {R = ℝ} q → Holds (of_size q) (rat q)
holds_size q h =
    let p = nat unit *ℚ q in
    let is = of_≡ (rat-mul (nat unit) q) in
    let below : rat {R = ℝ} p ≤ℝ whole (suc (whole_part p)) =
      total _ _ λ it. <-whole_part p (rat_reflects _ _ it) in
    let above =
      rat_mono _ _
        (whole_part-≤ p (rat_reflects _ _ (lin (h & is) (reify atom) unfold follows in tt))) in
    lin (below & above & is & of_≡ (whole-suc (whole_part p))) (reify atom) unfold follows in tt

pub holds_rat : (q : ℚ) → Holds (of_rat q) (rat q)
unfolding of_rat
holds_rat q = go (Q.leb Q.𝟘 q) refl
  where
    go : (b : Bool)
        → Q.leb Q.𝟘 q ≡ b
        → Holds (cond b (of_size q) (opposite (of_size (Q.neg q)))) (rat q)
    go true e = holds_size q (of_leb e)
    go false e =
        let is = of_≡ (rat-neg q) in
        lin
          (is
            & holds_size (Q.neg q)
                (lin (is & total _ _ (of_not_leb e)) (reify atom) unfold follows in tt))
          (reify atom) unfold follows in tt
