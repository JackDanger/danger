-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The test of scopes and exits accepts each body that has them right.

from Prim.Native.Nat use suc, ℕ, ◌+◌, ◌-◌, ◌<◌, ◌≤◌
from Rattle.body.specs.Internal.Scoping use
    Declares, IsClear, IsMarked, Matches, PassesAt, PassesBody, PassesFrom, PassesInside,
    parameter_marks
from Rattle.body.specs.Lemmas.Extents use parent_is_earlier
from Rattle.body.specs.Lemmas.Ranges use EachOf, by_cases, goes_on_at, to_arms
from Rattle.body.specs.Lemmas.Scopes use
    HasMarkedIndex, IsIn, any_cases, any_in_back, any_in_front, any_parts, parameters_marked,
    same_variable
from Rattle.body.specs.Ranges use CanEnter, CanWalk, bodies_in, variables_of
from Rattle.body.specs.Storage use within
from Rattle.body.specs.Types.Function use Function
from Rattle.body.specs.Typing use
    IsInScope, Sees, declared_by, entry_of, named_by, on_path, on_path_within
from Rattle.body.types use
    function-Node as Node, handle-Arm as Arm, handle-Body as Body, handle-Variable as Variable,
    place-Entry as Entry, place-Place as Place, place-Step as Step, statement-Statement as Statement
from Rattle.types.specs.Checks.Kinds use World
from RattleLemmas.Lists use flat_map
from RattleLemmas.Proofs.Lists.Parts use drop_next
from RattleLemmas.Proofs.Quantifiers use
    All-append, All-cons, All-head, All-nil, All-tail, All_weaken, Any-cons, Any-head
from RattleLemmas.Quantifiers use All, AllPairs
from RattleLemmas.Tests use IsTrue
from RattleLists.Cases use same_or_not, unless_true
from RattleLists.Elements use at_front, at_other, at_set, or_is
from native.List use
    drop, get_elem?, get_elem?-eq-get_or, get_or, get_or-replicate, length, length-replicate,
    length-set, replicate, set
from std.Bool use Bool, false, true
from std.List use List, [], ◌++◌, ◌∷◌
from std.Logic use inl, inr, ◌↔◌, ◌≢◌, ◌⊎◌
from std.Option use none as None, some as Some
from std.Path use ap, refl, subst, sym, ◌∙◌, ◌≡◌

-- ## Lists

mod _ {A : Type 0} (P : A → Type 0) where
  pub all_parts : (front back : List A) → All P (front ++ back) → All P front × All P back
  all_parts [] _ all = (All-nil P, all)
  all_parts (x ∷ rest) back all =
      let (front, later) = all_parts rest back (All-tail P x (rest ++ back) all) in
      (All-cons P x rest (All-head P x (rest ++ back) all) front, later)

  -- Two tests in a row decide the whole list.
  mod _ (front back : List A) where
    pub front_passes : {result : Bool}
        → (IsTrue true ↔ All P front)
        → (IsTrue result ↔ All P back)
        → IsTrue result ↔ All P (front ++ back)
    front_passes first second = (λ holds. All-append P front back (first.0 refl) (second.0 holds),
        λ all. second.1 (all_parts front back all).1)

    pub front_fails : {result : Bool}
        → result ≡ false
        → (IsTrue result ↔ All P front)
        → IsTrue result ↔ All P (front ++ back)
    front_fails fails first = (λ never. absurd cc, λ all. first.1 (all_parts front back all).0)

  mod _ (x : A) (rest : List A) where
    pub head_passes : {result : Bool}
        → (IsTrue true ↔ P x)
        → (IsTrue result ↔ All P rest)
        → IsTrue result ↔ All P (x ∷ rest)
    head_passes first second = (λ holds. All-cons P x rest (first.0 refl) (second.0 holds),
        λ all. second.1 (All-tail P x rest all))

    pub head_fails :
        {result : Bool} → result ≡ false → (IsTrue result ↔ P x) → IsTrue result ↔ All P (x ∷ rest)
    head_fails fails first = (λ never. absurd cc, λ all. first.1 (All-head P x rest all))

  pub all_of_flat : {B : Type 0} (f : B → List A) (items : List B)
      → All P (flat_map f items)
      → All (λ item. All P (f item)) items
  all_of_flat f [] _ = All-nil λ item. All P (f item)
  all_of_flat f (first ∷ rest) all =
      let (its, others) = all_parts (f first) (flat_map f rest) all in
      All-cons (λ item. All P (f item)) first rest its (all_of_flat f rest others)

-- ## Marks

matches_same : {P Q : Variable → Type 0} {marks : List Bool}
    → ((x : Variable) → P x → Q x)
    → ((x : Variable) → Q x → P x)
    → Matches P marks
    → Matches Q marks
matches_same forth back old = record {
  marked = λ x is. forth x (old.marked x is);
  held = λ x holds. old.held x (back x holds);
}

is_clear : {P : Variable → Type 0} {marks : List Bool} (x : Variable)
    → x.field-0 < length marks
    → (P x → ⊥)
    → Matches P marks
    → IsClear marks x
is_clear {marks} x inside fresh old =
    let found = get_elem?-eq-get_or marks false {n = x.field-0} inside in
    found ∙ ap Some (unless_true _ λ is. fresh (old.marked x (found ∙ ap Some is)))

one_more_matches : {P : Variable → Type 0} {marks : List Bool} (x : Variable)
    → x.field-0 < length marks
    → Matches P marks
    → Matches (λ y. (x ≡ y) ⊎ P y) (set marks x.field-0 true)
one_more_matches {marks} x inside old = record {
  marked = λ y is. elim (same_or_not y.field-0 x.field-0) [
    | inl same ↦ inl (same_variable x y (sym same))
    | inr other ↦ inr (old.marked y (sym (at_other marks x.field-0 y.field-0 true other) ∙ is))
  ];
  held = λ y holds. elim (same_or_not y.field-0 x.field-0) [
    | inl same ↦ rw same (at_set marks x.field-0 true inside)
    | inr other ↦ elim holds [
      | inl same ↦ absurd (other (ap (λ (it : Variable). it.field-0) (sym same)))
      | inr held ↦ at_other marks x.field-0 y.field-0 true other ∙ old.held y held
    ]
  ];
}

record CanDeclare (P : Variable → Type 0) (marks : List Bool) (variables : List Variable)
    : Type 0 where
  inside : List Bool
  declares : Declares marks variables inside
  matches : Matches (λ x. IsIn variables x ⊎ P x) inside

can_declare : (P : Variable → Type 0) (variables : List Variable) (marks : List Bool)
    → Matches P marks
    → All (λ (x : Variable). x.field-0 < length marks) variables
    → All (λ x. P x → ⊥) variables
    → AllPairs (λ x y. x ≢ y) variables
    → CanDeclare P marks variables
can_declare _ [] marks old _ _ _ = record {
  inside = marks;
  declares = refl;
  matches =
      matches_same (λ _ held. inr held)
        (λ _ either. elim either [
          | inl (_, _, below, _, _) ↦ absurd (omega only below)
          | inr held ↦ held
        ])
        old;
}
can_declare P (x ∷ rest) marks old inside fresh distinct =
    let has : x.field-0 < length marks = inside 0 x omega in
    let next =
      can_declare (λ y. (x ≡ y) ⊎ P y) rest (set marks x.field-0 true) (one_more_matches x has old)
        (λ index other below.
          rw (length-set marks x.field-0 true) (inside (suc index) other (omega only below)))
        (λ index other below either. elim either [
          | inl same ↦ distinct 0 (suc index) other omega (omega only below) same
          | inr held ↦ fresh (suc index) other (omega only below) held
        ])
        λ i j other before below.
          distinct (suc i) (suc j) other (omega only before) (omega only below) in
    record {
      inside = next.inside;
      declares = (is_clear x has (fresh 0 x omega) old, next.declares);
      matches =
          matches_same
            (λ y either. elim either [
              | inl found ↦ inl (Any-cons (λ other. other ≡ y) x rest found)
              | inr (inl same) ↦ inl (Any-head (λ other. other ≡ y) x rest same)
              | inr (inr held) ↦ inr held
            ])
            (λ y either. elim either [
              | inl found ↦ elim (any_cases (λ other. other ≡ y) x rest found) [
                | inl same ↦ inr (inl same)
                | inr further ↦ inl further
              ]
              | inr held ↦ inr (inr held)
            ])
            next.matches;
    }

pub declares_first :
    (variables : List Variable) (marks new : List Bool) (index : ℕ) (none : Variable)
    → index < length variables
    → Declares marks (drop index variables) new
    → let x = get_or variables index none in
      (get_or marks x.field-0 false ≡ false)
      × Declares (set marks x.field-0 true) (drop (index + 1) variables) new
declares_first variables marks new index none below declares =
    let (was, later) =
      subst (λ (left : List Variable). Declares marks left new)
        (drop_next variables index none below) declares in
    (or_is marks _ false {a = false} was, later)

-- ## Walks

mod _ (it : Function) where
  pub parameters_match : (world : World) → Matches (IsInScope world it []) (parameter_marks it)
  parameters_match world = record {
    marked = (parameters_marked it world).marked;
    held = λ x holds. elim holds [
      | inl below ↦
          let count = it.parameter_count in
          let inside : x.field-0 < length (replicate count true) =
            rw (length-replicate count true) below in
          at_front _ (replicate (variables_of it - count) false) x.field-0 inside
          ∙ get_elem?-eq-get_or _ false {n = x.field-0} inside
          ∙ ap Some (get_or-replicate true false {i = x.field-0} count below)
      | inr (_, _, below, _, _) ↦ absurd (omega only below)
    ];
  }

  mod _ (world : World) (in_scope : List Variable) where
    with_declared : (variables : List Variable) (inside : List Bool)
        → Matches (λ x. IsIn variables x ⊎ IsInScope world it in_scope x) inside
        → Matches (IsInScope world it (variables ++ in_scope)) inside
    with_declared variables _ =
        matches_same
          (λ x either. elim either [
            | inl found ↦ inr (any_in_front (λ other. other ≡ x) variables in_scope found)
            | inr (inl below) ↦ inl below
            | inr (inr found) ↦ inr (any_in_back (λ other. other ≡ x) variables in_scope found)
          ])
          λ x either. elim either [
            | inl below ↦ inr (inl below)
            | inr found ↦ elim (any_parts (λ other. other ≡ x) variables in_scope found) [
              | inl in_front ↦ inl in_front
              | inr in_back ↦ inr (inr in_back)
            ]
          ]

    pub passes_body : {marks : List Bool} {targets start end : ℕ}
        → Matches (IsInScope world it in_scope) marks
        → Sees world it in_scope start end
        → CanWalk it targets (record { field-0 = record { start = start; end = end } })
        → PassesFrom it marks targets start end
    passes_body matches sees leads = record {
      world = world;
      in_scope = in_scope;
      matches = matches;
      sees = sees;
      leads = leads;
    }

  mod _ (world : World) (in_scope : List Variable) (marks : List Bool)
      (matches : Matches (IsInScope world it in_scope) marks) (targets : ℕ) where
    passes_inside : (statement : Statement)
        → All (λ x. IsInScope world it in_scope x → ⊥) (declared_by world it statement)
        → AllPairs (λ x y. x ≢ y) (declared_by world it statement)
        → EachOf (bodies_in it statement) (λ body.
          Sees world it
            (declared_by world it statement ++ in_scope)
            body.field-0.start body.field-0.end)
        → CanEnter it targets statement
        → PassesInside it marks targets statement
    passes_inside (Statement.Scope its body) fresh distinct seen enters = λ has.
        let variables = within it.tables.variables its.field-0 in
        let opened =
          can_declare (IsInScope world it in_scope) variables marks matches has fresh distinct in
        record {
          inside = opened.inside;
          declares = opened.declares;
          passes =
              passes_body world (variables ++ in_scope)
                (with_declared world in_scope variables opened.inside opened.matches)
                (seen 0 body refl) enters;
        }
    passes_inside (Statement.Branch _ on_true on_false) _ _ seen enters =
        (passes_body world in_scope matches (seen 0 on_true refl) enters.0,
          passes_body world in_scope matches (seen 1 on_false refl) enters.1)
    passes_inside (Statement.Switch _ arms otherwise) _ _ seen enters =
        let in_arms =
          to_arms (λ body. Sees world it in_scope body.field-0.start body.field-0.end)
            (within it.tables.arms arms.field-0) λ at. seen (suc at) in
        (λ index other below.
            passes_body world in_scope matches (in_arms index other below)
              (enters.0 index other below),
          passes_body world in_scope matches (seen 0 otherwise refl) enters.1)
    passes_inside (Statement.Block body) _ _ seen enters =
        passes_body world in_scope matches (seen 0 body refl) enters
    passes_inside (Statement.Loop body) _ _ seen enters =
        passes_body world in_scope matches (seen 0 body refl) enters
    passes_inside (Statement.Await _ body) _ _ seen enters =
        passes_body world in_scope matches (seen 0 body refl) enters
    passes_inside _ _ _ _ _ = tt

  mod _ {marks : List Bool} {targets start end : ℕ} (from : PassesFrom it marks targets start end)
      (left : ¬ (start ≡ end)) where
    pub passes_next : (node : Node)
        → get_elem? it.tables.nodes start ≡ Some node
        → PassesAt it marks targets node.statement
          × PassesFrom it marks targets node.end.field-0 end
    passes_next node found =
        let ((named, fresh, distinct), seen, sees) = goes_on_at it _ _ node found from.sees left in
        let (needed, inner, leads) = goes_on_at it _ _ node found from.leads left in
        (record {
          world = from.world;
          named =
              All_weaken (IsInScope from.world it from.in_scope) (IsMarked marks) from.matches.held
                (named_by from.world it node.statement) named;
          needed = needed;
          inside =
              passes_inside from.world from.in_scope marks from.matches targets node.statement fresh
                distinct seen (by_cases it targets node.statement needed inner);
        },
          passes_body from.world from.in_scope from.matches sees leads)

-- ## Paths

mod _ (it : Function) (marks : List Bool) (world : World) where
  -- What is left of a marked path starts at this entry.
  pub record IsOnPath (entry : Entry) : Type 0 where
    pub place : Place
    pub fuel : ℕ
    pub enough : place.field-0 ≤ fuel
    pub found : get_elem? it.tables.places.entries place.field-0 ≡ Some entry
    pub marked : All (IsMarked marks) (on_path_within world it (suc fuel) place)

  pub path_starts : (place : Place) (entry : Entry)
      → get_elem? it.tables.places.entries place.field-0 ≡ Some entry
      → All (IsMarked marks) (on_path world it place)
      → IsOnPath entry
  unfolding on_path
  path_starts place _ found marked = record {
    place = place;
    fuel = place.field-0;
    enough = omega;
    found = found;
    marked = marked;
  }

  pub path_ends : (entry : Entry) → entry.from ≡ None → IsOnPath entry → IsMarked marks entry.root
  path_ends entry is_root path =
      All-head (IsMarked marks) entry.root [] (rw (path.found, is_root) at path.marked)

  one_step : (fuel : ℕ) (place parent : Place) (step : Step) (entry : Entry)
      → entry_of world it place ≡ Some entry
      → entry.from ≡ Some (parent, step)
      → All (IsMarked marks) (on_path_within world it (suc fuel) place)
      → HasMarkedIndex it marks step × All (IsMarked marks) (on_path_within world it fuel parent)
  one_step fuel _ parent (Step.Element index) _ found from marked =
      let both : All (IsMarked marks) (index ∷ on_path_within world it fuel parent) =
        rw (found, from) at marked in
      (λ other same.
          let is : index ≡ other = cc in
          subst (IsMarked marks) is (All-head (IsMarked marks) index _ both),
        All-tail (IsMarked marks) index _ both)
  one_step _ _ _ _ _ found from marked = (λ _ never. absurd cc, rw (found, from) at marked)

  pub path_goes_on : (entry : Entry) (parent : Place) (step : Step)
      → entry.from ≡ Some (parent, step)
      → IsOnPath entry
      → HasMarkedIndex it marks step
        × ((above : Entry)
            → get_elem? it.tables.places.entries parent.field-0 ≡ Some above
            → IsOnPath above)
  path_goes_on entry parent step from path =
      let earlier : parent.field-0 < path.place.field-0 =
        rw from at (parent_is_earlier it path.place entry path.found) in
      let (index, rest) =
        one_step path.fuel path.place parent step entry path.found from path.marked in
      let less : path.fuel ≡ suc (path.fuel - 1) = omega (earlier, path.enough) in
      (index,
        λ _ found. record {
          place = parent;
          fuel = path.fuel - 1;
          enough = omega (earlier, path.enough);
          found = found;
          marked =
              subst (λ fuel. All (IsMarked marks) (on_path_within world it fuel parent)) less rest;
        })
