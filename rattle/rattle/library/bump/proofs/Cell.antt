-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Owning a `Top`, and opening this thread's.
mod Cell {𝓁} where
from Prim.Native.Nat use ℕ
use Rattle.bump.mir
from Rattle.bump.specs use top_at, top_definition, unused
use Rattle.bump.types {𝓁} as types
use Rattle.core.mir as core_mir
from Rattle.core.specs.Lemmas.Threads.Cells {𝓁} use
    cell_content, in_cell, lent_longer, struct_fields
from Rattle.core.specs.Lemmas.Steps.Wrappers {𝓁} use Means, look_at, owned_in, owned_out
use Rattle.core.types {𝓁} as core_types
from RattleAssertions.Assertion {𝓁} use Assertion, Resources, emp, ◌∗◌, ◌⊢◌
from RattleAssertions.Derived {𝓁} use step_to
from RattleAssertions.Quantifiers use exists, given
from RattleAssertions.Shares use half
from RattleContracts.Threads.Cells {𝓁} use
    cell_put, cell_take, cell_taken, cells_except, thread_cell, thread_cell_new, thread_cell_twice
from RattleContracts.Threads.Keys {𝓁} use atom_of
from RattleContracts.Threads.Locals {𝓁} use begin_with, end_with, inside_with, local_at
from RattleContracts.Threads.Start {𝓁} use all_statics, ambient_in, ambient_out, at_my_home
from RattleDescriptions.Derived {𝓁} use arguments_of
from RattleLanguage.Types use Concrete, instance_of, no_args, to_args
from RattleLanguage.Value use Pointer, Value, ptr
from RattleOwnership.Alive {𝓁} use alive
from RattleOwnership.Formula {𝓁} use Formula, fborrow
from RattleOwnership.Formula.Forms {𝓁} use flent_place
from RattleOwnership.Lifetime use Lifetime, ◌⊑◌
from RattleOwnership.Meaning {𝓁} use mean, own, shared
from RattleOwnership.Model use nil
from RattleOwnership.Name {𝓁} use Name, concrete_of, item
from RattleOwnership.Place {𝓁} use lent_points
from RattleOwnership.Proofs.Lifetime use ⊑_static
from RattleOwnership.Setting {𝓁} use
    Setting, the_base, the_declarations, the_lifetimes, the_machine, the_notes
from RattleOwnership.Stored.World {𝓁} use borrow_world, ◌⇛◌
from RattleOwnership.Tokens use Token, with_atom
from RattleOwnership.Values use HasVariants, IsPlace, field_pointer, pointer_of, raw_pointer_type
from RattleSep.Obtaining use learn
from RattleSep.Places.Fields {𝓁} use lent_in, lent_out
from RattleSep.Places.Laws {𝓁} use lent_typed
from RattleSep.Places.Offsets {𝓁} use first_field
from RattleSep.Places.Typing use declared_variants, the_variant
from RattleSep.Script {𝓁} use resuming
from RattleSep.Statements.Scalars use typed_raw
from RattleSpecs.Accounts use Thread
from RattleSpecs.Ambient {𝓁} use HasGlobals, flocals
from RattleSpecs.Proofs.SepAssertion {𝓁} use along, applied, first, itself, mono, same, ◌⨾◌
from RattleSpecs.Proofs.SepObtaining use obtain
from RattleSpecs.Proofs.SepQuantifiers use choosing, give, picking
from RattleSpecs.Proofs.SepScript {𝓁} use begin, by, exact, finish, from, have, update, ◌>>=◌, ◌>>◌
from RattleSpecs.Steps {𝓁, 𝓁} use on_thread
from RattleSpecs.Thread {𝓁} use flocals_last, fstanding
from RattleTriples.Memory {𝓁} use obligations
from RattleTypes.Builtin.Shared {𝓁} use some_twice
from RattleTypes.Lifetime use ⊑_child, ⊑_refl
from RattleTypes.Rules.Borrows {𝓁} use borrow_close, borrow_open, lend_one, opened
from RattleTypes.Rules.Inclusion {𝓁} use extend
from RattleTypes.World {𝓁} use on_borrows
from std.Bool use false, true
from std.List use [], ◌∷◌
from std.Option use some
from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌

abbrev Top : Name
Top = types.Top-name

abbrev pub TopType : Concrete
TopType = concrete_of Top

abbrev pub CellType : Concrete
CellType = instance_of core_types.cell-UnsafeCell-head.id (to_args [ raw_pointer_type ])

mod _ ⦃R : Resources⦄ ⦃S : Setting⦄ where
  abbrev top_value : Value → Value
  top_value v = in_cell TopType (in_cell CellType v)

  abbrev pub content : Pointer → Formula
  content l = top_at (field_pointer TopType 0 0 l)

  abbrev IsTop : (arguments : Name) → Type (𝓁 + 1)
  IsTop a = Means types.Top-head.id a (top_definition TopType)

  pub top_in : {a : Name}
      → IsTop a
      → (p : Pointer)
      → mean (unused p) ⊢ own (item TopType types.Top-head.id a) nil (top_value (ptr p))
  top_in it p = owned_in it TopType nil (top_value (ptr p))

  mod _ ⦃G : HasGlobals⦄ (t : Thread) (τ : Token) (l : Pointer) where
    -- The thread can call nothing meanwhile.
    pub in_use : Assertion
    in_use = exists λ (z : ℕ × Lifetime × Token).
        opened z.1 (content l) z.2
        ∗ step_to borrow_world (alive z.2) (alive (with_atom z.0 (λ _. half t.share) τ))
        ∗ cell_taken t.home l.address (fborrow z.1 (content l))
        ∗ cells_except t.home [ l.address ]
        ∗ (all_statics ∗ mean (flocals G.globals t.id t.home))
        ∗ (mean (flocals_last t.home (inside_with t).share t.alive)
            ∗ mean (fstanding t.id t.running t.spare))
        ∗ obligations t.id t.owes
        ∗ atom_of t.home 1 z.0

    pub close_cell : in_use ∗ mean (content l) ⇛ alive τ ∗ on_thread t
    unfolding in_use
    close_cell = by do
      begin [ "open", "content" ]
      z ← obtain "open" itself
      have [ "open" ] [ "opened", "back", "taken", "keys", "rest", "share", "debts", "atom" ] itself
      update [ "opened", "content" ] [ "borrow", "alive" ] (borrow_close emp z.1 z.2 (content l))
      update [ "back", "alive" ] [ "alive" ] (on_borrows _ (resuming _))
      update [ "borrow", "taken", "keys" ] [ "keys" ]
          (cell_put t.home l.address (fborrow z.1 (content l)) [] refl)
      have [ "keys", "rest" ] [ "thread" ] (ambient_in t.id t.home)
      have [ "thread", "share" ] [ "thread" ] itself
      have [ "thread", "debts" ] [ "thread" ] itself
      finish [ "alive", "thread", "atom" ] (end_with t τ z.0)

  mod _ (it : IsTop (arguments_of Top))
      (has_top : S.declarations.types types.Top-head.id ≡ some mir.Top)
      (has_cell : S.declarations.types core_types.cell-UnsafeCell-head.id
        ≡ some core_mir.cell-UnsafeCell) where
    outer : HasVariants TopType false [ [ CellType ] ]
    outer = declared_variants has_top no_args refl

    inner : HasVariants CellType true [ [ raw_pointer_type ] ]
    inner = declared_variants has_cell (to_args [ raw_pointer_type ]) refl

    look_cell : {κ : Lifetime} (τ : Token) (l : Pointer)
        → τ.lifetime ⊑ κ
        → shared Top κ nil l ∗ alive τ
          ⇛ lent_longer (top_definition TopType) κ nil l ∗ alive τ
    look_cell τ l lasts = look_at it TopType τ nil l _ lasts λ b β below. record {
      begins = λ r G σ live _. by do
        begin [ "both" ]
        let name = item TopType types.Top-head.id b
        let only = the_variant outer 0 refl
        update [ "both" ] [ "opened", "place" ] (borrow_open G σ (flent_place name r nil l) live)
        v ← obtain "place" itself
        is_place ← learn [ "place" ] (first _ ⨾ lent_typed _ _ _ _)
        let cell = struct_fields outer is_place.0
        let inside = struct_fields inner cell.2.0
        let p = pointer_of inside.0.0
        have [ "place" ] [ "place", "unused" ] (
            along (λ w. lent_points TopType r l w ∗ own name nil w)
              (sym (ap (in_cell TopType) inside.1 ∙ cell.1)
                ∙ ap top_value (typed_raw inside.2.0).0)
            ⨾ mono itself (owned_out below TopType nil (top_value (ptr p))))
        have [ "place" ] [ "place", "rest" ] (lent_out _ _ only (in_cell CellType (ptr p), tt))
        have [ "place" ] [ "place", "back" ]
            (cell_content inner (λ laid. first_field laid inner has_cell refl) _ _ (ptr p))
        have [ "place", "unused" ] [ "content" ] (choosing _ p itself ⨾ same (mean (content l)))
        update [ "opened", "content", "back", "rest" ] [ "content", "_", "alive" ] (
            lend_one G _ σ (flent_place name r nil l) (content l) (⊑_refl {α = β}) (
              by do
                from [ "content", "back", "rest" ]
                q ← obtain "content" itself
                have [ "content" ] [ "place", "unused" ] itself
                have [ "back", "place" ] [ "place" ] (mono (picking _ (ptr q)) itself ⨾ applied _)
                have [ "place", "rest" ] [ "place" ]
                    (lent_in _ _ only (in_cell CellType (ptr q), tt))
                exact [ "place", "unused" ]
                    (choosing _ (top_value (ptr q)) (mono itself (top_in below q)))))
        update [ "content" ] [ "cell" ] (thread_cell_new G S.home l.address (fborrow β (content l)))
        finish [ "cell", "alive" ] (mono (give is_place.1) itself);
      begins_pinned = tt;
      twice = some_twice λ _. thread_cell_twice S.home l.address (fborrow β (content l));
      shortens = choosing _ β itself;
    }

    pub open_cell : ⦃G : HasGlobals⦄ (t : Thread) (τ : Token) (l : Pointer)
        → local_at t.home Top nil l ∗ alive τ ∗ on_thread t
          ⇛ given (IsPlace TopType l) (in_use t τ l ∗ mean (content l))
    unfolding in_use
    open_cell t τ l = by do
      begin [ "cell", "alive", "thread" ]
      is_mine ← learn [ "thread" ] (at_my_home t)
      ν ← obtain "cell" itself
      have [ "cell" ] [ "atom", "cell" ] itself
      have [ "alive", "thread", "atom" ] [ "alive", "thread", "atom" ] (begin_with t τ ν)
      let σ = with_atom ν (λ _. half t.share) τ
      let lasts : σ.lifetime ⊑ [ ν ] = ⊑_child ⊑_static
      update [ "cell", "alive" ] [ "cell", "alive" ] (look_cell σ l lasts)
      β ← obtain "cell" itself
      have [ "cell" ] [ "included", "cell" ] itself
      is_place ← obtain "cell" itself
      have [ "cell" ] [ "cell" ]
          (along (λ home. thread_cell home l.address (fborrow β (content l))) is_mine)
      have [ "thread" ] [ "thread", "debts" ] itself
      have [ "thread" ] [ "thread", "share" ] itself
      have [ "thread" ] [ "keys", "rest" ] (ambient_out t.id t.home)
      update [ "cell", "keys" ] [ "borrow", "taken", "keys" ]
          (cell_take t.home l.address (fborrow β (content l)) [] refl)
      update [ "included", "alive" ] [ "alive" ] (on_borrows _ (extend _ _ lasts))
      z ← obtain "alive" itself
      have [ "alive" ] [ "alive", "back" ] itself
      update [ "borrow", "alive" ] [ "opened", "content" ] (borrow_open emp z.0 (content l) z.1)
      have [ "opened", "back", "taken", "keys", "rest", "share", "debts", "atom" ] [ "open" ]
          (choosing _ (ν, β, z.0) itself ⨾ same (in_use t τ l))
      finish [ "open", "content" ] (give is_place)
