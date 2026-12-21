-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Between what the tests find and `IsAdmissible`, in both directions.

from Prim.Native.Nat use suc, zero, ℕ, ◌<◌, ◌≤◌
from Rattle.body.specs.Internal.Testing use AreStructured, IsFit, read_body
from Rattle.body.specs.Lemmas.Passing use All-unmap
from Rattle.body.specs.Ranges use IsInRange
from Rattle.body.specs.Reading use read
from Rattle.body.specs.Structure use IsStructured
from Rattle.body.specs.Types.Function use Function
from Rattle.body.specs.Types.Ranged use Ranged
from Rattle.body.types use statement-Callee as Callee
from Rattle.known.specs.Admissible use
    CanBeErased, CanBeLowered, CanBeRead, HaveStructure, IsAdmissible, inherited_from, reach_within
from Rattle.known.specs.Bodies use AllStart, bodies_of
from Rattle.known.specs.Calls use IsReached, SeesCallee, SeesMethod, method_id
from Rattle.known.specs.Declaring use IsErasable
from Rattle.known.specs.Handles use awaits_in, function_in, functions_in, may_await
from Rattle.known.specs.Internal.Accepting use AreAccepted, FindsCallees, present
from Rattle.known.specs.World use IsSound, is_reached, reach_of
from Rattle.known.types use items-handles-Source as Source
from Rattle.types.specs.Checks.Kinds use World
from Rattle.types.specs.Checks.Reachable use HasLibrary, has_passed, or_local
from Rattle.types.specs.Checks.Tested use StayMarked, is_marked, is_seen
from Rattle.types.specs.Internal.Library use MarksLibrary
from Rattle.types.specs.Items use lang_id
from Rattle.types.specs.Layout.Lookup use Items
from Rattle.types.specs.Lemmas.Checks.Growing.Views use world_of-nil
from Rattle.types.specs.Lemmas.Checks.Passed use library_has_passed, names_passed, seen_has_passed
from Rattle.types.specs.Lemmas.Closure.Closed use has_its_id
from Rattle.types.specs.Lemmas.Options use IsSomeAnd-value
from Rattle.types.specs.Types.ItemHeader use Header
from Rattle.types.specs.Views use world_of
from RattleLemmas.Options use IfSome, IsSome, IsSomeAnd
from RattleLemmas.Proofs.Options use IfSome_weaken
from RattleLemmas.Proofs.Quantifiers use All-map
from RattleLemmas.Proofs.Rules use elements
from RattleLemmas.Quantifiers use All
from RattleLemmas.Tests use IsTrue
from native.List use drop, get_or, length
from std.Bool use Bool
from std.List use List, [], ◌∷◌
from std.Option use Option, none as None, some as Some
from std.Path use refl, sym, ◌∙◌, ◌≡◌

mod _ (items : Items) (marks : List Bool) (local : List Header) where
  method_has_passed : (trait index : ℕ)
      → SeesMethod (reach_of items marks local) trait index
      → SeesMethod (present items local) trait index
      → SeesMethod (reach_within items (has_passed items marks) local) trait index
  unfolding is_reached
  method_has_passed trait index seen found =
      (seen_has_passed items marks local trait seen.0 found.0,
        if_any (method_id (world_of items local) trait index) seen.1 found.1)
    where
      if_any : (method : Option ℕ)
          → IfSome method (λ id. IsTrue (is_seen items marks local id))
          → IfSome method (λ id. IsSome (world_of items local id))
          → IfSome method λ id. IsTrue (or_local (has_passed items marks) local id)
      if_any (Some id) = seen_has_passed items marks local id
      if_any None = λ _ _. tt

  callee_has_passed : (callee : Callee)
      → SeesCallee (reach_of items marks local) callee
      → SeesCallee (present items local) callee
      → SeesCallee (reach_within items (has_passed items marks) local) callee
  unfolding is_reached
  callee_has_passed (Callee.Function id _) = seen_has_passed items marks local id
  callee_has_passed (Callee.Method _ trait index _) = method_has_passed trait index
  callee_has_passed (Callee.DynMethod _ trait index _) = method_has_passed trait index
  callee_has_passed (Callee.Indirect _) = λ _ _. tt

  body_has_passed : (body : Function)
      → IsReached (reach_of items marks local) body
      → FindsCallees items local body
      → IsReached (reach_within items (has_passed items marks) local) body
  unfolding is_reached
  body_has_passed body is found = record {
    table = names_passed items marks local body.table body.generics is.scope is.table;
    scope = is.scope;
    callees = λ k default within.
        callee_has_passed _ (is.callees k default within) (found k default within);
  }

  pub bodies_have_passed : (bodies : List (ℕ × Ranged))
      → All (λ (it : ℕ × Ranged). IsReached (reach_of items marks local) (read it.1)) bodies
      → All (λ (it : ℕ × Ranged). FindsCallees items local (read it.1)) bodies
      → All
          (λ (it : ℕ × Function).
            IsReached (reach_within items (has_passed items marks) local) it.1)
          (bodies_of bodies)
  bodies_have_passed bodies reached found =
      All-map
        (λ (it : ℕ × Function). IsReached (reach_within items (has_passed items marks) local) it.1)
        read_body bodies
        λ k default within. body_has_passed _ (reached k default within) (found k default within)

pub are_readable : (world : World) (inherited : ℕ) (bodies : List (ℕ × Ranged))
    → All (λ (it : ℕ × Ranged). IsInRange (read it.1)) bodies
    → AllStart bodies
    → All (IsFit world inherited) bodies
    → All (λ (it : ℕ × Function). CanBeRead world it.1) (bodies_of bodies)
are_readable world _ bodies ranged start fit =
    All-map (λ (it : ℕ × Function). CanBeRead world it.1) read_body bodies
      λ k default within. record {
        in_range = ranged k default within;
        starts = start k default within;
        scoped = (fit k default within).scoped;
      }

mod _ (items : Items) (good : ℕ → Bool) (local : List Header) where
  pub each_is_reached : (inherited : ℕ) (bodies : List (ℕ × Ranged))
      → AreAccepted items good local inherited (bodies_of bodies)
      → All (λ (it : ℕ × Ranged). IsReached (reach_within items good local) (read it.1)) bodies
  each_is_reached _ bodies are =
      All-unmap (λ (it : ℕ × Function). IsReached (reach_within items good local) it.1) read_body
        bodies are.reached

  pub has_first :
      (bodies : List (ℕ × Function)) → IsAdmissible items good local bodies → 0 < length bodies
  has_first [] is = absurd is.typed
  has_first (_ ∷ _) _ = omega

  abbrev inherited_by : ℕ × Ranged → ℕ
  inherited_by it = inherited_from items (read_body it)

  pub is_accepted : (bodies : List (ℕ × Ranged)) (any : ℕ × Ranged)
      → IsAdmissible items good local (bodies_of bodies)
      → AreAccepted items good local (inherited_by (get_or bodies 0 any)) (bodies_of bodies)
  is_accepted [] _ is = absurd is.typed
  is_accepted (_ ∷ _) _ is = record { world = is.world; reached = is.reached; typed = is.typed }

  pub is_admissible : (bodies : List (ℕ × Ranged)) (any : ℕ × Ranged)
      → All (λ (it : ℕ × Function). CanBeRead (world_of items local) it.1) (bodies_of bodies)
      → AreAccepted items good local (inherited_by (get_or bodies 0 any)) (bodies_of bodies)
      → IsAdmissible items good local (bodies_of bodies)
  is_admissible [] _ _ are = let some = are.typed.some in absurd omega
  is_admissible (_ ∷ _) _ readable are = record {
    world = are.world;
    readable = readable;
    reached = are.reached;
    typed = are.typed;
  }

pub library_is_good : (items : Items) (local : List Header) (old new : List Bool)
    → IsSound items new local
    → StayMarked items old new
    → MarksLibrary items old
    → HasLibrary items (has_passed items new)
unfolding IsSound
library_is_good items _ old new sound stay marked =
    let Marked = λ (id : ℕ). IsTrue (is_marked items new id) in
    library_has_passed items new sound.0 (record {
      drop = IfSome_weaken _ {Q = Marked} marked.drop stay;
      future = IfSome_weaken _ {Q = Marked} marked.future stay;
      impls = λ at default within there. stay _ (marked.impls at default within there);
    })

pub if_some : {X Fact : Type 0} (it : Option X) → (IsSome it → Fact) → IfSome it λ _. Fact
if_some (Some _) fact = fact refl
if_some None _ = tt

pub can_be_erased : (items : Items) (marks : List Bool) (id : ℕ)
    → IsSomeAnd (world_of items [] id) (IsErasable items marks [])
    → CanBeErased items (has_passed items marks) id
can_be_erased items marks id is =
    let (item, found, erasable) =
      IsSomeAnd-value (world_of items [] id) (IsErasable items marks []) is in
    let there = sym (world_of-nil items id) ∙ found in
    let seen = rw (has_its_id items id item there) at erasable.seen in
    (grind_qf only (seen, there), rw there erasable.settled)

mod _ (items : Items) (local : List Header) where
  pub are_structured : (bodies : List (ℕ × Ranged)) (awaits : List Bool)
      → HaveStructure items local (bodies_of bodies) awaits
      → AreStructured (world_of items local) (lang_id items) bodies awaits
  are_structured bodies _ have = record {
    at = λ index it awaits found. have index (read_body it) awaits (grind elements);
  }

  has_structure : (source : Source)
      → CanBeLowered items local source
      → IsStructured (world_of items local) (lang_id items) (function_in source) (may_await source)
  has_structure (Source.Function _) can = can
  has_structure (Source.Coroutine _) can = can.1.function

  pub have_structure : (sources : List (ℕ × Source))
      → All (λ (it : ℕ × Source). CanBeLowered items local it.1) sources
      → HaveStructure items local (functions_in sources) (awaits_in sources)
  have_structure [] _ _ _ _ never _ = absurd (grind_qf only never)
  have_structure (first ∷ _) all zero it awaits found also =
      let same : it ≡ (first.0, function_in first.1) = cc only found in
      let alike : awaits ≡ may_await first.1 = cc only also in
      rw (same, alike) (has_structure first.1 (all 0 first omega))
  have_structure (_ ∷ rest) all (suc index) it awaits found also =
      have_structure rest (λ k other within. all (suc k) other omega) index it awaits found also
