-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The pieces of a scan cover every position, and loops keep positions in range.

from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌/◌, ◌<◌, ◌≤◌
from Rattle.limits.specs.TheConstants use SCANNED_ITEMS_PER_TASK
from Rattle.objects.specs.Positions use AreStarts, Cover, IsPiece
from Rattle.objects.types use linking-Uses as Uses
from RattleLemmas.Proofs.Quantifiers use
    All-append, All-cons, All-head, All-nil, All-push, All-tail, AllZip-get_or, AllZip-length
from RattleLemmas.Quantifiers use All, AllZip
from RattleLists.Elements use is_below, or_is
from RattleOwnership.References use RefValue as Borrowed
from native.List use get_elem?, length
from std.List use List, [], ◌++◌, ◌∷◌
from std.Option use some
from std.Path use subst, sym, ◌≡◌

pub All_of_AllZip : {T U : Type 0} {Q : T → U → Type 0} (P : U → Type 0)
    → ((input : Borrowed T) (output : U) → Q input.now output → P output)
    → (inputs : List T) (outputs : List U) → AllZip Q inputs outputs
    → All P outputs
All_of_AllZip P _ [] [] _ = All-nil P
All_of_AllZip _ _ [] (_ ∷ _) never = absurd never
All_of_AllZip _ _ (_ ∷ _) [] never = absurd never
All_of_AllZip P each (input ∷ inputs) (output ∷ outputs) (first, rest) =
    All-cons P output outputs (each (record { now = input }) output first)
      (All_of_AllZip P each inputs outputs rest)

pub pieces_cover : (count : ℕ) (starts : List ℕ) (pieces : List Uses)
    → AreStarts count starts
    → AllZip (IsPiece count) starts pieces
    → Cover count pieces
pieces_cover count starts pieces (enough, each) scanned position inside =
    let index = position / SCANNED_ITEMS_PER_TASK in
    let listed : index < length starts = omega only (enough, inside) in
    (omega only (listed, AllZip-length (IsPiece count) starts pieces scanned),
      λ any.
        let (long, below) =
          AllZip-get_or (IsPiece count) starts pieces index 0 any scanned listed in
        (grind_qf only (long, (each index 0 listed).0, inside), below))

mod _ {A : Type 0} (P : A → Type 0) where
  pub first_of : {all rest : List A} {first : A} → all ≡ first ∷ rest → All P all → P first
  first_of {rest} {first} is each = All-head P first rest (subst (All P) is each)

  pub rest_of : {all rest : List A} {first : A} → all ≡ first ∷ rest → All P all → All P rest
  rest_of {rest} {first} is each = All-tail P first rest (subst (All P) is each)

  pub found : (items : List A) (index : ℕ) (item : A)
      → get_elem? items index ≡ some item
      → All P items
      → P item
  found items index item is each =
      subst P (or_is items index item is) (each index item (is_below items index is))

  pub with_last :
      {old new : List A} {last : A} → new ≡ old ++ [ last ] → All P old → P last → All P new
  with_last {old} {last} is each holds = subst (All P) (sym is) (All-push P old last each holds)

  pub with_more : {old more new : List A} → new ≡ old ++ more → All P old → All P more → All P new
  with_more {old} {more} is each others = subst (All P) (sym is) (All-append P old more each others)
