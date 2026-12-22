-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The functions of `Arena<P>`.
from Rattle.arena.crate.proofs.Layouts {𝓁} use beside_marker, through_field
from Rattle.core.specs.Lemmas.Objects.Tails.Structs use is_struct
from RattleGenerated.Prelude use ThisTarget
mod Arena {𝓁} ⦃this_target : ThisTarget⦄ where
use Rattle.arena.contracts {𝓁} as contracts
use Rattle.arena.crate.goals {𝓁} as goals
from Rattle.arena.crate.proofs.Bump {𝓁} use Error, OrError, errors, ok_in, refusal_in, results
from Rattle.arena.crate.proofs.Laws {𝓁} use Arena, HasFields, empty, fill, look_arena
use Rattle.arena.crate.src
from Rattle.arena.specs {𝓁} use Bump, CursorType, Cell, Ledger, Phantom, cursor_value
use Rattle.arena.types {𝓁} as types
use Rattle.core.contracts {𝓁} as core
from Rattle.core.specs use IsSpan, fact
from Rattle.core.specs.Unsafe.Allocator.Trait use Members
from Rattle.core.specs.Unsafe.Allocator.Words use if_ok, lent_bytes, may_free, outlives
from Rattle.core.specs.Lemmas.Steps.Answer {𝓁} use ok_or_err
from Rattle.core.specs.Lemmas.Steps.ByHand {𝓁} use
    and_scalar, asking_only, calls_down, naming_pointer, naming_size, nth_number, nth_pointer,
    passing_in, plain_result, rewriting_latest, scalar_owned, the_callee, typing_latest, with_plain
from Rattle.core.specs.Lemmas.Threads.Cells {𝓁} use cell_content, in_cell, struct_fields
from Rattle.core.specs.Lemmas.Steps.Entering {𝓁} use entered, passed_on
from Rattle.core.specs.Lemmas.Steps.Invoking use invoking, invoking_method
from Rattle.core.specs.Lemmas.Unsafe.Slices {𝓁} use from_fields
from Rattle.core.specs.Lemmas.Steps.Unlimited {𝓁} use covering, implementing_plain
from Rattle.core.specs.Lemmas.Steps.Wrappers {𝓁} use known_data, known_start, known_struct, the_row
from Rattle.core.specs.Lemmas.Written use fact_among, fact_of, with_clause
use Rattle.core.types {𝓁} as core_types
from RattleAssertions.Assertion {𝓁} use Resources, emp
from RattleAssertions.Shares use whole
from RattleContracts.AtomicSteps {𝓁} use pointer_is_atomic
from RattleContracts.Forms.Facts use by_fact
from RattleContracts.Steps use implementing
from RattleContracts.Steps {𝓁, 𝓁} use leaving
from RattleContracts.Witness {𝓁} use unpinned
from RattleDescriptions.Calls use panic
from RattleDescriptions.DataType {𝓁} use fields_use
from RattleDescriptions.Derived {𝓁} use arguments_of
from RattleDescriptions.Linking.HostFacts {𝓁} use SupportsAtomicPointers
from RattleDescriptions.Rows {𝓁} use calls_rows, row_for_index
from RattleDescriptions.Use {𝓁} use lower_rank, of_the_host
from RattleGenerated.Logic.Types.Forms {𝓁} use no_layout
from RattleLanguage.Syntax use Ty
from RattleLanguage.Types use Concrete, instance_of, to_args
from RattleLanguage.Value use Value, aggregate, ptr, to_values
from RattleOwnership.Builtin {𝓁} use Mut, Scalar
from RattleOwnership.Lifetime use ◌⊑◌
from RattleOwnership.Meaning {𝓁} use mean, own
from RattleOwnership.Model use left_of, nil, number, right_of
from RattleOwnership.Name {𝓁} use Name, concrete_of
from RattleOwnership.Place {𝓁} use points
from RattleOwnership.Proofs.Lifetime use ⊑_parent, ⊑_static, ⊑_trans
from RattleOwnership.References use mut_name, mut_now, pointer_model, scalar_model
from RattleOwnership.Setting {𝓁} use
    Setting, the_base, the_declarations, the_lifetimes, the_machine, the_notes
from RattleOwnership.Source {𝓁} use pointer_source
from RattleOwnership.Tokens use halved
from RattleOwnership.Values use
    HasVariants, a_usize, field_pointer, first_value, pointer_of, raw_pointer_type
from RattleSep.Obtaining use learn
from RattleSep.Places.Alignments use align_1
from RattleSep.Places.Fields {𝓁} use fields_points, points_fields, rooms_room
from RattleSep.Places.Laws {𝓁} use lent_whole, points_lent, points_place, points_room
from RattleSep.Places.Typing use declared_variants, field_place, place_non_null, the_variant
from RattleSep.Script {𝓁} use ◌▸◌
from RattleSep.Statements.Accesses {𝓁} use loading, releasing, reserving, storing
from RattleSep.Statements.Copies {𝓁} use past_copies
from RattleSep.Statements.Effects {𝓁} use addressing, addressing_part, known_variant
from RattleSep.Statements.Scalars use as_raw, usize_result, usize_type
from RattleSep.Statements.Steps {𝓁} use assigning, computing, returning, switching
from RattleSpecs.Contract {𝓁} use the_logic
from RattleSpecs.Proofs.SepAssertion {𝓁} use
    add_emp, alone, along, applied, assoc, first, forget, itself, mono, same, second, ◌⨾◌
from RattleSpecs.Proofs.SepDerived {𝓁} use on_left
from RattleSpecs.Proofs.SepObtaining use obtain
from RattleSpecs.Proofs.SepQuantifiers use choosing, for_each, give, picking
from RattleSpecs.Proofs.SepScript {𝓁} use entailed, have, update, ◌>>=◌, ◌>>◌
from RattleStatements.Proofs.Calls {𝓁} use
    goal_contract, known_by, met_above, method_found, while_it_lasts
from RattleStatements.Proofs.Floors {𝓁} use may_call_at, to_height
from RattleStatements.Use {𝓁} use calls_function
from RattleTriples.Locations use offset_by
from RattleTypes.Alive {𝓁} use alive_join, alive_split
from RattleTypes.Builtin.Mutable {𝓁} use mut_close, mut_open, mut_shape
from RattleTypes.Builtin.Shared {𝓁} use lend_shared, ref_in, ref_out, shared_back
from RattleTypes.Lifetime use meet_left, meet_right, ⊑_meet, ⊑_refl
from RattleTypes.Observing use observed_mono, observed_possible, observed_twice
from RattleTypes.Pin {𝓁} use pin
from RattleTypes.Rules.Borrows {𝓁} use begin_lifetime, end_lifetime, within
from RattleTypes.Rules.Ownership {𝓁} use pack
from RattleTyping.Givens {𝓁} use use_among
from std.Bool use true
from std.List use [], ◌∷◌
from std.Logic use inl, inr, ◌⊎◌
from std.Option use none
from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌

abbrev arena_of : (P : Name) (witness : Concrete) → Concrete
arena_of P witness = instance_of types.Arena-head.id (to_args [ concrete_of P, witness ])

abbrev members : {V : Type 0} → core.alloc-allocator-Allocator-Members V → Members {𝓁}
members it = record { heap = it.heap; Extra = it.Extra }

mod _ ⦃R : Resources⦄ ⦃S : Setting⦄ where
  abbrev Answer : Concrete
  Answer = concrete_of (OrError (Scalar Ty.raw_pointer))

  pub impl-Arena-P-new_in-by_hand : goals.impl-Arena-P-new_in
  impl-Arena-P-new_in-by_hand G B x uses met _ =
      let instance builtins = G.runtime.builtins in
      let has = use_among G B.callees goals.impl-Arena-P-new_in-uses uses in
      let K = known_by G B.callees goals.impl-Arena-P-new_in-uses uses in
      let (lasting, (outlived, (_, (allocates, (_, (_, (_, (_, (drops, _))))))))) = met in
      implementing_plain src.impl-Arena-P-new_in
        [ concrete_of x.P.name, x.P-Allocator-witness, x.P-Drop-witness ]
        contracts.impl-Arena-P-new_in-contract none B x K refl refl
        λ no_limit g τ t lasts suits. do
          let instance unlimited = no_limit
          let instance calm = entered B t suits
          let P = x.P.name
          let X = members x.P-Allocator
          let c = arena_of P x.P-Allocator-witness
          let it = has contracts.Arena-ownership refl
          let size = nth_number g.0.models 0
          let a = left_of (right_of g.0.models)
          let during = B.witnesses.during
          let below = to_height B during 0 ⊑_refl
          let may_call = may_call_at B during B.witnesses.level 0
          have [ "pre" ] [ "parent", "asked", "requires" ] (mono itself (observed_twice _))
          _ ← naming_size _ _ G 0 "parent" refl
          self ← reserving "self" "storage" refl
          storing "self" refl itself
          is_place ← learn [ "self" ] (points_place _ _ _ _)
          addressing refl is_place
          update [ "alive" ] [ "alive" ] (begin_lifetime _ τ)
          k ← obtain "alive" itself
          let σ = within k τ
          update [ "self", "parent" ] [ "self", "lender" ] (
              entailed (choosing _ _ (mono itself (first _)))
              ▸ lend_shared _ a self σ.lifetime P)
          _ ←
              invoking_method σ t (method_found B.wanted (met_above G _ _ below (while_it_lasts lasting allocates)))
                (passing_in σ.lifetime [ a, number size, number 1 ]
                  [ ptr self, a_usize size, a_usize 1 ])
                [ "self", "asked" ] "block" refl (⊑_meet ⊑_refl (⊑_trans ⊑_parent lasts))
                (passed_on B t _ suits) may_call
                (mono
                  (alone
                    ⨾ mono (ref_in _ P a (ptr self))
                        (and_scalar G _ (a_usize size) (and_scalar G _ (a_usize 1) itself)))
                  (alone
                    ⨾ mono
                        (observed_mono λ _ h. (record { lower = align_1 }, λ e. (h.1 e).0.0 _ _ _,
                          covering _ B.wanted (λ cause. h.2 panic (inl (inl (_, (_, (_, cause)))))), tt))
                        itself))
          update [ "alive" ] [ "alive", "dead" ] (end_lifetime k τ)
          update [ "lender", "dead" ] [ "self", "_" ] (shared_back _ σ.lifetime P a self)
          _ ← obtain "block" itself
          have [ "block" ] [ "answer", "_", "block" ] itself
          is_result ← obtain "answer" itself
          typed ← typing_latest refl
          elim (ok_or_err Answer (concrete_of Error) (known_data K Answer refl) typed) [
            | inr (_, is_typed, is_error) ↦ do
              let only = struct_fields (known_struct K (concrete_of Error) refl) is_typed
              rewriting_latest refl
                  (is_error ∙ ap (λ u. aggregate Answer 1 (to_values [ u ])) (sym only.1))
              assigning refl
              switching refl
              assigning refl
              assigning refl
              addressing refl is_place
              _ ←
                  invoking_method τ t (method_found B.wanted (met_above G _ _ below (while_it_lasts lasting drops)))
                    (passing_in [] [ a ] [ ptr self ]) [ "self", "requires" ] "self" refl
                    (⊑_meet ⊑_static lasts) (passed_on B t _ suits) may_call
                    (mono (on_left _ ⨾ alone) (
                      observed_mono λ _ h.
                        (tt, λ e. (h.1 e).1.0.0 _, covering _ B.wanted (λ cause. h.2 panic (inr (inl (inl (_, cause))))), tt)))
              returning refl
              releasing "self" "storage" refl (mono (for_each λ _. first _ ⨾ first _) itself)
              leaving [] refl (
                  refusal_in (has (fields_use results) refl) (Arena it c X P)
                    (has (fields_use errors) refl)
                  ⨾ choosing _ _ (with_plain λ _. tt))
            | inl (start, is_ok) ↦ do
              let h = X.heap a
              let allocated = λ (v : Value). mean (
                  if_ok v λ p. [ fact (IsSpan p size 1), outlives h P, lent_bytes h p size,
                    may_free X.Extra h p size 1 ])
              have [ "block" ] [ "span", "block" ] (along allocated (sym is_result ∙ is_ok))
              span ← obtain "span" itself
              parent ← obtain "self" itself
              have [ "self" ] [ "self", "parent" ] itself
              update [ "parent", "block", "alive" ] [ "arena", "alive" ] (
                  entailed (mono itself (mono (give span) itself))
                  ▸ fill it c X P a parent start size τ (has contracts.Ledger-ownership refl)
                      (⊑_trans lasts (⊑_trans (fact_of lasting.satisfied) (fact_of outlived.satisfied))))
              m ← obtain "arena" itself
              rewriting_latest refl is_ok
              assigning refl
              switching refl
              assigning refl
              past_copies refl
              assigning refl
              computing refl (usize_result _ span.in_space)
              assigning refl
              let new = core.cell-impl-UnsafeCell-T-new-contract
              let rows = core.cell-impl-UnsafeCell-T-new-rows
              _ ←
                  invoking τ t
                    (the_row G B new rows
                      (record { T = pointer_source Ty.raw_pointer })
                      (has (calls_rows lower_rank new rows) refl)
                      (tt, (record { satisfied = by_fact ⊑_static }, tt)) (row_for_index tt))
                    _ [] "is" refl ⊑_static (passed_on B t _ suits) (calls_down B 1) itself
              is_cell ← obtain "is" itself
              rewriting_latest refl is_cell
              assigning refl
              assigning refl
              loading _ _ "self" refl itself
              assigning refl
              assigning refl
              returning refl
              releasing "self" "storage" refl (mono (points_room _ _ _) itself)
              leaving [ "arena" ] refl (
                  ok_in (has (fields_use results) refl) (Arena it c X P) m _
                  ⨾ choosing _ _ (with_plain λ _. tt))
          ]

  pub impl-Arena-P-2-reset-by_hand : goals.impl-Arena-P-2-reset
  impl-Arena-P-2-reset-by_hand G B x uses met _ =
      let instance builtins = G.runtime.builtins in
      let has = use_among G B.callees goals.impl-Arena-P-2-reset-uses uses in
      let K = known_by G B.callees goals.impl-Arena-P-2-reset-uses uses in
      let (lasting, (outlived, _)) = met in
      implementing src.impl-Arena-P-2-reset [ concrete_of x.P.name, x.P-Allocator-witness ]
        (goal_contract contracts.impl-Arena-P-2-reset-contract none B x) K refl refl
        λ g τ _ lasts _. do
          let P = x.P.name
          let X = members x.P-Allocator
          let c = arena_of P x.P-Allocator-witness
          let it = has contracts.Arena-ownership refl
          let Self = Arena it c X P
          let m = left_of g.0.models
          let self = first_value g.0.values
          let l = pointer_of self
          let bump = field_pointer c 0 0 l
          let κ = g.0.ghost.0 0
          let during = B.witnesses.during
          let arena_fields =
              known_variant {types = [ CursorType, usize_type, concrete_of P ]} K c 0 refl
          let bump_fields =
              known_variant {types = [ raw_pointer_type, Cell, Phantom ]} K CursorType 0
                refl
          let cell : HasVariants Cell true [ [ raw_pointer_type ] ] =
              declared_variants (K.has_types core_types.cell-UnsafeCell-head.id _ refl) _ refl
          naming_pointer 0 refl as_raw
          have [ "pre" ] [ "self" ] (first _ ⨾ first _ ⨾ same (own (Mut κ Self) m self))
          is_mut ← learn [ "self" ] (mut_shape κ Self m self)
          have [ "self" ] [ "self" ] (along (λ n. own (Mut κ Self) n self) is_mut)
          have [ "alive" ] [ "alive", "spare" ] (alive_split τ)
          update [ "self", "alive" ] [ "opened", "arena" ] (
              mut_open emp (halved τ) Self (mut_name m) (mut_now m) self
                (⊑_trans lasts (meet_left κ during)))
          v ← obtain "arena" itself
          have [ "arena" ] [ "place", "arena" ] itself
          is_place ← learn [ "place" ] (points_place _ _ _ _)
          update [ "arena" ] [ "arena" ] (empty it c X P (mut_now m) v)
          z ← obtain "arena" itself
          let start = z.0.start
          let top = ptr (offset_by start z.0.size)
          span ← learn [ "arena" ] (second _ ⨾ for_each λ it. forget ⨾ give it)
          update [ "arena", "spare" ] [ "arena", "spare" ] (
              entailed (assoc _ _ _)
              ▸ fill it c X P z.1 z.0.parent start z.0.size (halved τ)
                  (has contracts.Ledger-ownership refl)
                  (⊑_trans lasts (
                    ⊑_trans (meet_right κ during)
                      (⊑_trans (fact_of lasting.satisfied) (fact_of outlived.satisfied)))))
          n ← obtain "arena" itself
          have [ "place" ] [ "bump", "size", "rest" ] (
              along (points c whole l) (sym z.2)
              ⨾ points_fields whole l arena_fields
                  (cursor_value start z.0.top, (a_usize z.0.size, (z.0.parent, tt))))
          have [ "bump" ] [ "start", "top", "padding" ]
              (points_fields whole bump bump_fields (ptr start, (in_cell Cell z.0.top, (_, tt))))
          have [ "top" ] [ "top", "back" ]
              (points_lent _ _ _ ⨾ cell_content cell (known_start K cell refl refl) whole _ z.0.top)
          loading _ _ "start" refl itself
          addressing refl is_place
          past_copies refl
          assigning refl
          loading _ _ "size" refl itself
          computing refl (usize_result _ span.in_space)
          assigning refl
          storing "top" refl (points_room _ _ _)
          assigning refl
          have [ "back", "top" ] [ "top" ]
              (mono (picking _ top) itself ⨾ applied _ ⨾ lent_whole _ _ _)
          have [ "start", "top", "padding" ] [ "bump" ]
              (fields_points whole bump bump_fields (ptr start, (in_cell Cell top, (_, tt))))
          have [ "bump", "size", "rest" ] [ "place" ] (
              fields_points whole l arena_fields
                (cursor_value start top, (a_usize z.0.size, (z.0.parent, tt))))
          update [ "opened", "place", "arena" ] [ "_", "alive" ] (
              entailed (mono itself (choosing _ _ itself))
              ▸ mut_close emp κ (halved τ) Self (mut_name m) n self)
          have [ "alive", "spare" ] [ "alive" ] (alive_join τ)
          returning refl
          leaving [] refl (plain_result G _ _ Value.unit λ _. tt)

  pub impl-Deref-for-Arena-P-deref-by_hand : goals.impl-Deref-for-Arena-P-deref
  impl-Deref-for-Arena-P-deref-by_hand G B x uses met _ =
      let instance builtins = G.runtime.builtins in
      let has = use_among G B.callees goals.impl-Deref-for-Arena-P-deref-uses uses in
      let used_fact = fact_among G B.callees goals.impl-Deref-for-Arena-P-deref-uses uses in
      let K = known_by G B.callees goals.impl-Deref-for-Arena-P-deref-uses uses in
      let (_, (outlived, _)) = met in
      implementing src.impl-Deref-for-Arena-P-deref [ concrete_of x.P.name, x.P-Allocator-witness ]
        (goal_contract contracts.impl-Deref-for-Arena-P-deref-contract none B x) K refl refl
        λ g τ _ lasts _. do
          let P = x.P.name
          let X = members x.P-Allocator
          let c = arena_of P x.P-Allocator-witness
          let it = has contracts.Arena-ownership refl
          let m = left_of g.0.models
          let κ = g.0.ghost.0 0
          let l = nth_pointer g.0.values 0
          let host = used_fact (of_the_host 1 SupportsAtomicPointers) refl
          let cell : HasVariants Cell true [ [ raw_pointer_type ] ] =
              declared_variants (K.has_types core_types.cell-UnsafeCell-head.id _ refl) _ refl
          let shape : HasFields it c X (concrete_of P) = record {
            arena =
                the_variant (declared_variants (K.has_types types.Arena-head.id _ refl) _ refl) 0
                  refl;
            bump =
                the_variant (declared_variants (K.has_types types.Cursor-head.id _ refl) _ refl) 0
                  refl;
            cell = cell;
            is_first = known_start K cell refl refl;
            is_like =
                through_field
                  (beside_marker (is_struct K refl refl) (is_struct K refl refl) (is_struct K refl refl))
                  (is_struct K refl refl);
          }
          naming_pointer 0 refl as_raw
          have [ "pre" ] [ "self", "requires" ] (mono (first _ ⨾ ref_out _ _ _ _) itself)
          asked ← learn [ "requires" ] (observed_possible _)
          update [ "self", "alive" ] [ "bump", "alive" ] (
              look_arena it c X P τ m l (has contracts.Bump-ownership refl)
                (pointer_is_atomic ⦃A = record { aligned = host.aligned; wide = host.wide }⦄) shape
                (⊑_trans lasts (meet_left κ B.witnesses.during))
                (⊑_trans (asked.1).3.0 (fact_of outlived.satisfied)))
          is_place ← obtain "bump" itself
          addressing refl is_place
          past_copies refl
          addressing_part refl refl (place_non_null (field_place is_place shape.arena 0 refl))
          returning refl
          leaving [ "bump" ] refl (
              choosing _ m
                (ref_in κ Bump m (ptr (field_pointer c 0 0 l)) ⨾ with_clause λ _. tt))

  pub impl-Drop-for-Arena-P-drop-by_hand : goals.impl-Drop-for-Arena-P-drop
  impl-Drop-for-Arena-P-drop-by_hand G B x uses met _ =
      let instance builtins = G.runtime.builtins in
      let has = use_among G B.callees goals.impl-Drop-for-Arena-P-drop-uses uses in
      let K = known_by G B.callees goals.impl-Drop-for-Arena-P-drop-uses uses in
      let (lasting, (_, (_, (_, (frees, (_, (_, (_, (drops, _))))))))) = met in
      let drop_cursor = contracts.Cursor-impl-Drop-drop-contract in
      implementing_plain src.impl-Drop-for-Arena-P-drop
        [ concrete_of x.P.name, x.P-Allocator-witness, x.P-Drop-witness ]
        contracts.impl-Drop-for-Arena-P-drop-contract none B x K refl refl
        λ no_limit g τ t lasts suits. do
          let instance unlimited = no_limit
          let instance calm = entered B t suits
          let P = x.P.name
          let X = members x.P-Allocator
          let c = arena_of P x.P-Allocator-witness
          let it = has contracts.Arena-ownership refl
          let l = nth_pointer g.0.values 0
          let during = B.witnesses.during
          let in_call : τ.lifetime ⊑ during = ⊑_trans lasts (meet_right _ during)
          let below = to_height B during 0 ⊑_refl
          let may_call = may_call_at B during B.witnesses.level 0
          let arena_fields =
              known_variant {types = [ CursorType, usize_type, concrete_of P ]} K c 0 refl
          let bump_fields =
              known_variant {types = [ raw_pointer_type, Cell, Phantom ]} K CursorType 0
                refl
          naming_pointer 0 refl as_raw
          have [ "pre" ] [ "arena", "asked", "requires" ] (mono (first _) (observed_twice _))
          v ← obtain "arena" (unpinned _ _ _ _ it λ _. refl)
          have [ "arena" ] [ "place", "arena" ] itself
          is_arena ← learn [ "place" ] (points_place _ _ _ _)
          update [ "arena" ] [ "arena" ] (empty it c X P (left_of g.0.models) v)
          z ← obtain "arena" itself
          let start = z.0.start
          let size = z.0.size
          let a = z.1
          have [ "arena" ] [ "parent", "block" ] (mono itself (for_each λ _. second _))
          have [ "place" ] [ "bump", "size", "self", "rest" ] (
              along (points c whole l) (sym z.2)
              ⨾ points_fields whole l arena_fields
                  (cursor_value start z.0.top, (a_usize size, (z.0.parent, tt))))
          let bump = field_pointer c 0 0 l
          have [ "bump" ] [ "start", "top", "ledger", "padding" ]
              (points_fields whole bump bump_fields (ptr start, (in_cell Cell z.0.top, (_, tt))))
          let self = field_pointer c 0 2 l
          addressing refl is_arena
          loading _ _ "start" refl itself
          addressing refl is_arena
          loading _ _ "size" refl itself
          update [ "alive" ] [ "alive" ] (begin_lifetime _ τ)
          k ← obtain "alive" itself
          let σ = within k τ
          update [ "self", "parent" ] [ "self", "lender" ]
              (entailed (choosing _ _ itself) ▸ lend_shared _ a self σ.lifetime P)
          _ ←
              invoking_method σ t (method_found B.wanted (met_above G _ _ below (while_it_lasts lasting frees)))
                (passing_in σ.lifetime [ a, pointer_model start, number size, number 1 ]
                  [ ptr self, ptr start, a_usize size, a_usize 1 ])
                [ "self", "asked", "block" ] "_" refl (⊑_meet ⊑_refl (⊑_trans ⊑_parent in_call))
                (passed_on B t _ suits) may_call
                (mono
                  (alone
                    ⨾ mono (ref_in _ P a (ptr self)) (
                        and_scalar G _ (ptr start)
                          (and_scalar G _ (a_usize size) (and_scalar G _ (a_usize 1) itself))))
                  (mono
                    (observed_mono λ _ h. (tt, λ e. (h.1 e).0.1.0 _ _ _ _,
                      covering _ B.wanted (λ cause. h.2 panic (inl (inr (inl (_, (_, (_, (_, cause)))))))), tt))
                    itself))
          update [ "alive" ] [ "alive", "dead" ] (end_lifetime k τ)
          update [ "lender", "dead" ] [ "self", "_" ] (shared_back _ σ.lifetime P a self)
          let Cursor = types.Cursor-name
          let top = in_cell Cell z.0.top
          let n = scalar_model z.0.top
          have [ "start", "top", "ledger", "padding" ] [ "bump" ]
              (fields_points whole bump bump_fields (ptr start, (top, (_, tt))))
          have [] [ "cursor" ] (
              and_scalar G _ (ptr start) (
                add_emp
                ⨾ mono
                    (choosing _ (z.0.top, refl) (scalar_owned G _ z.0.top)
                      ⨾ pack n top (has core.cell-UnsafeCell-ownership refl) Cell
                          (arguments_of (core_types.cell-UnsafeCell-name (Scalar Ty.raw_pointer))))
                    (from_fields (core.marker-PhantomData-type no_layout)
                        (has core.marker-PhantomData-ownership refl)
                        (arguments_of (core_types.marker-PhantomData-name Ledger)) 0 [] [] refl (λ _. tt)
                      ⨾ alone))
              ⨾ from_fields (contracts.Cursor-type no_layout)
                  (has contracts.Cursor-ownership refl) (arguments_of Cursor) 0
                  [ _, n, _ ] [ ptr start, top, _ ] refl λ _. tt)
          addressing refl is_arena
          _ ←
              invoking τ t
                (the_callee G B drop_cursor (record {})
                  (has (calls_function drop_cursor) refl) (tt, tt))
                (passing_in [] [ _ ] [ ptr bump ]) [ "bump", "cursor" ] "bump" refl
                (⊑_meet ⊑_static ⊑_static) (passed_on B t _ suits) (calls_down B 1)
                (choosing _ _ itself ⨾ pin Cursor _ bump ⨾ alone ⨾ with_plain λ _. asking_only B.wanted tt)
          addressing refl is_arena
          _ ←
              invoking_method τ t (method_found B.wanted (met_above G _ _ below (while_it_lasts lasting drops)))
                (passing_in [] [ a ] [ ptr self ]) [ "self", "requires" ] "self" refl
                (⊑_meet ⊑_static in_call) (passed_on B t _ suits) may_call
                (mono (on_left _ ⨾ alone) (
                  observed_mono λ _ h.
                    (tt, λ e. (h.1 e).1.0.0 _, covering _ B.wanted (λ cause. h.2 panic (inr (inl (inl (_, cause))))), tt)))
          returning refl
          leaving [ "bump", "size", "self", "rest" ] refl (
              mono (for_each λ _. first _ ⨾ first _)
                (mono (points_room _ _ _) (mono (for_each λ _. first _ ⨾ first _) itself))
              ⨾ rooms_room l arena_fields
              ⨾ choosing _ nil
                  (alone
                    ⨾ mono itself (scalar_owned G _ Value.unit)
                    ⨾ with_clause λ _. tt))
