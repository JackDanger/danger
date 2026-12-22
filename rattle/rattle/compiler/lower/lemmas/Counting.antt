-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What a visited entry is, and how many arguments a list of them adds.

from Prim.Native.Nat use suc, zero, ℕ, ◌+◌, ◌<◌
from Rattle.lower.specs.Internal.Erasures.Erasable use
    IsSound, IsTerm, NamesTerm, terms_in, terms_of
from Rattle.lower.specs.Internal.Erasures.Erasing use HasEntry, HasTerm
from Rattle.lower.specs.Internal.Ready use HasVisited, KnowsEntry, KnowsTerm
from Rattle.lower.types use erasure-Erased as Erased, erasure-Erasure as Erasure
from Rattle.types.specs.Lemmas.Closure.Closed use All-found
from Rattle.types.types use table-Ty as Ty
from RattleLemmas.Proofs.Lists.Parts use take_next-get_or
from RattleLemmas.Proofs.Quantifiers use All-head, All-tail
from RattleLemmas.Quantifiers use All, Any
from RattleLists.Elements use is_below
from native.List use get_elem?, get_or, length, take
from native.Nat use add-zero, add_assoc, zero-add
from std.List use List, [], ◌++◌, ◌∷◌
from std.Option use Option, some as Some
from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌

mod _ (it : Erasure) where
  abbrev pub IsMarked : Ty → Type 0
  IsMarked ty = HasEntry it ty λ erased. erased ≡ Erased.Marker

  pub visited_entry : (ty : Ty) → HasVisited it ty → KnowsEntry it ty
  unfolding HasVisited KnowsEntry
  visited_entry ty (erased, found, _) = is_below _ _ {a = erased} found

  pub visited_term : (ty : Ty) → HasVisited it ty → (IsMarked ty → ⊥) → KnowsTerm it ty
  unfolding HasVisited KnowsTerm
  visited_term ty (Erased.Term term its, found, _) _ = (Erased.Term term its, found, refl)
  visited_term ty (Erased.Marker, found, _) unmarked = absurd (unmarked (_, found, refl))
  visited_term ty (Erased.Unvisited, _, never) _ = absurd never
  visited_term ty (Erased.Scalar _, _, never) _ = absurd never

  pub entry_is_term :
      (ty : Ty) (term : ℕ) → IsSound it → HasEntry it ty (HasTerm term) → IsTerm it term
  entry_is_term ty term sound (Erased.Term its other, found, same) =
      rw same (All-found (NamesTerm it) _ _ (Erased.Term its other) sound.entries found)
  entry_is_term ty term sound (Erased.Marker, _, never) = absurd never
  entry_is_term ty term sound (Erased.Unvisited, _, never) = absurd never
  entry_is_term ty term sound (Erased.Scalar _, _, never) = absurd never

  terms_in-append :
      (left right : List Ty) → terms_in it (left ++ right) ≡ terms_in it left + terms_in it right
  terms_in-append [] right = sym (zero-add _)
  terms_in-append (ty ∷ rest) right =
      ap (terms_of it ty +◌) (terms_in-append rest right) ∙ sym (add_assoc _ _ _)

  pub terms_more : (types : List Ty) (index : ℕ) (other : Ty)
      → index < length types
      → terms_in it (take (index + 1) types)
        ≡ terms_in it (take index types) + terms_of it (get_or types index other)
  terms_more types index other inside =
      ap (terms_in it) (take_next-get_or types index other inside)
      ∙ terms_in-append _ _
      ∙ ap (terms_in it (take index types) +◌) (add-zero _)

  pub marker_adds_none : (ty : Ty) → IsMarked ty → terms_of it ty ≡ 0
  marker_adds_none ty (erased, found, same) = rw (found, same) refl

  pub term_adds_one : (ty : Ty) → (IsMarked ty → ⊥) → terms_of it ty ≡ 1
  term_adds_one ty unmarked = by (get_elem? it.entries ty.index) refl
    where
      by : (found : Option Erased) → get_elem? it.entries ty.index ≡ found → terms_of it ty ≡ 1
      by (Some Erased.Marker) is = absurd (unmarked (_, is, refl))
      by _ is = rw is refl

  pub all_add_terms :
      (types : List Ty) → All (λ ty. IsMarked ty → ⊥) types → terms_in it types ≡ length types
  all_add_terms [] _ = refl
  all_add_terms (ty ∷ rest) each =
      let first = term_adds_one ty (All-head (λ ty. IsMarked ty → ⊥) ty rest each) in
      let later = all_add_terms rest (All-tail (λ ty. IsMarked ty → ⊥) ty rest each) in
      rw (first, later) omega

  pub one_adds_term : (types : List Ty) → Any (λ ty. IsMarked ty → ⊥) types → 0 < terms_in it types
  one_adds_term [] (_, _, inside, _, _) = absurd omega
  one_adds_term (ty ∷ rest) (zero, other, _, same, unmarked) =
      rw (term_adds_one ty (rw same unmarked)) omega
  one_adds_term (ty ∷ rest) (suc index, other, inside, same, unmarked) =
      let later = one_adds_term rest (index, other, omega only inside, same, unmarked) in
      let more : (a b : ℕ) → 0 < b → 0 < a + b = λ a b some. omega in more _ _ later
