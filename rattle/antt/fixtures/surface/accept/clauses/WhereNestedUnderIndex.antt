-- expect: accept
-- nf: results
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `where` blocks NESTED under a `where`-bound function that takes an argument, beneath a clause
-- whose pattern refines an index (of `Vec`, of `Even`/`Odd`, of the prelude's `Id` at `refl`, of an
-- infinitary `W n`). The inner function is lifted at the outer one's leaf (docs/elaborator/s4
-- §4.12), a context holding the clause's DETERMINED index as a definition (matches §7) followed by the
-- outer function's own argument — a `let`-bound entry before a λ-bound one. The lifted
-- definition binds its whole telescope first and the definitions after it (elab/meta.rs
-- `close_body_over`), which is the shape every consumer of a solution expects. Guards against a
-- `let` at its context position between the λs, where the declaration's zonk died with
-- "?N's solution has fewer λs than its arity" — a panic that lost the whole file (T3, PV3,
-- PV8 and P6 below; T21, last, guards against a refusal with an
-- internal error, the same misplaced `let` making an unused hypothesis count as relied on,
-- matches §13). `results` pins the values, by hand.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

data Bool : Type 0 where
  true false : Bool

data List : Type 0 where
  nil : List
  cons : ℕ → List → List

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

-- T3: the inner function by clauses; PV3: by an `elim` λ
abbrev tag : {n : ℕ} → Vec Bool n → ℕ
tag vnil = zero
tag (vcons x xs) = zeros x + ones x + tag xs
  where
    zeros : Bool → ℕ
    zeros v = zs v
      where
        zs : Bool → ℕ
        zs true = zero
        zs false = suc zero
    ones : Bool → ℕ
    ones b = os b
      where
        os : Bool → ℕ
        os = elim [ true ↦ suc zero | false ↦ zero ]

-- PV8: a match on `refl` is refinement enough
abbrev onRefl : (a b : ℕ) → Id ℕ a b → ℕ
onRefl a b refl = h a
  where
    h : ℕ → ℕ
    h k = g k
      where
        g : ℕ → ℕ
        g zero = zero
        g (suc m) = m

-- P6: under a nested pattern over a mutual indexed signature, outside any function block
mutual
  data Even : ℕ → Type 0 where
    ezero : Even zero
    esuc : {n : ℕ} → Odd n → Even (suc n)
  data Odd : ℕ → Type 0 where
    osuc : {n : ℕ} → Even n → Odd (suc n)

abbrev halfish : {n : ℕ} → Even n → ℕ
halfish ezero = zero
halfish (esuc (osuc e)) = suc (count e)
  where
    count : {m : ℕ} → Even m → ℕ
    count x = cs (suc (suc zero))
      where
        cs : ℕ → ℕ
        cs zero = zero
        cs (suc k) = suc (cs k)

-- an infinitary constructor of an indexed family, a nested pattern on its
-- other field, and a clause-defined inner function used on the infinitary field's value — the
-- infinitary field's hypothesis stands only in the lifted function's spine (matches §9.7)
data W : ℕ → Type 0 where
  stop : W zero
  sup : {n : ℕ} → (ℕ → W n) → W n → W (suc n)

abbrev height : {n : ℕ} → W n → ℕ
height stop = zero
height (sup g stop) = pick (g zero)
  where
    pick : {m : ℕ} → W m → ℕ
    pick stop = suc zero
    pick (sup _ _) = zero
height (sup g (sup g2 w)) = suc (suc zero)

-- tag [true,false] = (0+1+ (1+0+0)) = 2;  onRefl 3 3 refl = g 3 = 2;  halfish 4 = suc (cs 2) = 3;
-- height (sup _ stop) = 1;  height (sup _ (sup _ stop)) = 2
abbrev results : List
results =
  cons (tag (vcons true (vcons false vnil)))
  (cons (onRefl (suc (suc (suc zero))) (suc (suc (suc zero))) refl)
  (cons (halfish (esuc (osuc (esuc (osuc ezero)))))
  (cons (height (sup (λ _. stop) stop))
  (cons (height (sup (λ _. sup (λ _. stop) stop) (sup (λ _. stop) stop)))
  nil))))
