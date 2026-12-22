-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What each change to a list does to the table that it needs.

from Prim.Native.Nat use max, suc, zero, ℕ, ◌<◌, ◌≤◌
from Rattle.borrowck.types use solution-Origin as Origin
from Rattle.derivation.specs.Handles.Tables use
    change_needs, most, origin_needs, owner_needs, path_needs, slot_needs, state_needs
from Rattle.derivation.types use
    changes-Entry as Entry, context-Slot as Slot, context-State as State,
    lifetime-Lifetime as Lifetime, path-Path as Path
from RattleLemmas.Lists use remove, select
from RattleLemmas.Proofs.Quantifiers use All-head, All-tail
from RattleLemmas.Quantifiers use All
from RattleLists.Elements use or_is
from native.List use get_elem?, get_elem? as slice_get, get_or, length, set
from std.Bool use Bool, false, true
from std.List use List, [], ◌++◌, ◌∷◌
from std.Option use some as Some
from std.Path use refl, ◌≡◌

mod _ {Item : Type 0} (needs : Item → ℕ) where
  unfolding most

  pub most-nil : most needs [] ≡ 0
  most-nil = refl

  pub most-get :
      (xs : List Item) (i : ℕ) (d : Item) → i < length xs → needs (get_or xs i d) ≤ most needs xs
  most-get [] i d h = omega
  most-get (x ∷ xs) zero d h = omega
  most-get (x ∷ xs) (suc i) d h = omega (most-get xs i d omega)

  pub most-at :
      (xs : List Item) (i : ℕ) (x : Item) → get_elem? xs i ≡ Some x → needs x ≤ most needs xs
  most-at [] _ _ is = absurd (cc only is)
  most-at (y ∷ _) zero x is = let same : y ≡ x = cc only is in rw (← same) omega
  most-at (_ ∷ xs) (suc i) x is = omega (most-at xs i x is)

  pub most_le : (n : ℕ) (xs : List Item) → All (λ x. needs x ≤ n) xs → most needs xs ≤ n
  most_le n [] h = omega
  most_le n (x ∷ xs) h =
      omega (All-head (λ y. needs y ≤ n) x xs h, most_le n xs (All-tail (λ y. needs y ≤ n) x xs h))

  pub most-push :
      (xs : List Item) (y : Item) → most needs (xs ++ y ∷ []) ≡ max (most needs xs) (needs y)
  most-push [] y = omega
  most-push (x ∷ xs) y = omega (most-push xs y)

  pub most-set :
      (xs : List Item) (i : ℕ) (y : Item) → most needs (set xs i y) ≤ max (most needs xs) (needs y)
  most-set [] i y = omega
  most-set (x ∷ xs) zero y = omega
  most-set (x ∷ xs) (suc i) y = omega (most-set xs i y)

  pub most-remove : (xs : List Item) (i : ℕ) → most needs (remove xs i) ≤ most needs xs
  most-remove [] zero = omega
  most-remove [] (suc i) = omega
  most-remove (x ∷ xs) zero = omega
  most-remove (x ∷ xs) (suc i) = omega (most-remove xs i)

  pub most-retain :
      (kept : List Bool) (xs : List Item) → most needs (select kept xs) ≤ most needs xs
  most-retain [] xs = omega
  most-retain (_ ∷ kept) [] = omega
  most-retain (true ∷ kept) (x ∷ xs) = omega (most-retain kept xs)
  most-retain (false ∷ kept) (x ∷ xs) = omega (most-retain kept xs)

-- `grind` can't guess `needs`, so each type has its own `most-get`.

pub path-get : (xs : List Path) (i : ℕ) (d : Path)
    → i < length xs
    → (get_or xs i d ≡ get_or xs i d) × (path_needs (get_or xs i d) ≤ most path_needs xs)
path-get xs i d h = (refl, most-get path_needs xs i d h)

pub state-get : (xs : List (Path × State)) (i : ℕ) (d : Path × State)
    → i < length xs
    → (get_or xs i d ≡ get_or xs i d) × (state_needs (get_or xs i d) ≤ most state_needs xs)
state-get xs i d h = (refl, most-get state_needs xs i d h)

pub origin-get : (xs : List (Origin × Lifetime)) (i : ℕ) (d : Origin × Lifetime)
    → i < length xs
    → (get_or xs i d ≡ get_or xs i d) × (origin_needs (get_or xs i d) ≤ most origin_needs xs)
origin-get xs i d h = (refl, most-get origin_needs xs i d h)

pub slot-get : (xs : List Slot) (i : ℕ) (d : Slot)
    → i < length xs
    → (get_or xs i d ≡ get_or xs i d) × (slot_needs (get_or xs i d) ≤ most slot_needs xs)
slot-get xs i d h = (refl, most-get slot_needs xs i d h)

pub owner-get : (xs : List Slot) (i : ℕ) (d : Slot)
    → i < length xs
    → (get_or xs i d ≡ get_or xs i d) × (owner_needs (get_or xs i d) ≤ most owner_needs xs)
owner-get xs i d h = (refl, most-get owner_needs xs i d h)

pub change-get : (xs : List Entry) (i : ℕ) (d : Entry)
    → i < length xs
    → (get_or xs i d ≡ get_or xs i d) × (change_needs (get_or xs i d) ≤ most change_needs xs)
change-get xs i d h = (refl, most-get change_needs xs i d h)

-- An `IdVec` is read by `slice_get`, and `All` speaks of `get_or`.
pub read : {Item : Type 0} (xs : List Item) (i : ℕ) (x : Item)
    → slice_get xs i ≡ Some x
    → get_or xs i x ≡ x
read xs i x h = or_is xs i x {a = x} h

pub ruleset needs_rules = (read, most-nil, most-push, most-set, most-remove, most-retain, path-get,
    state-get, origin-get, slot-get, owner-get, change-get)
