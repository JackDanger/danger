-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Lemmas for `call.rt`, `generic.rt` and `prologue.rt`.

from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌, ◌<◌, ◌≤◌
from Rattle.assembler.specs.Assembler use Appends, Draft, ForEach, Fragment, Given, Nothing, When
from Rattle.assembler.specs.Lemmas.Appends use given, weaken, ◌▸◌
from Rattle.assembler.types use instruction-Register as Register
from Rattle.mir.specs.Meaning use generic_arg_of
from Rattle.mir.types use rvalue-GenericArg as GenericArg
from Rattle.x64_backend.specs.Frames.Slots use OpenFrameOf, SetUpWith
from Rattle.x64_refinement.specs.Convention use after_argument
from Rattle.x64_refinement.specs.Internal.Codegen use LoadTable, StoreWord
from Rattle.x64_refinement.specs.Internal.Frame use
    Plan, below, locals_depth, own_signature, result_home
from Rattle.x64_refinement.specs.Internal.Generic use StoreTables, term_count
from Rattle.x64_refinement.specs.Internal.Prologue use
    FindTables, MayStart, PrologueCode, Receive, fixed_size, is_by_address, local_passing, taken_by
from RattleLanguage.Syntax use local_types
from native.List use length
from native.Numerals use add-one
from std.List use List, map, ◌∷◌
from std.Logic use ◌≢◌
from std.Path use subst, ◌≡◌

pub given_first : {a b c : Draft} {Fact : Type 0} {fragment : Fragment}
    → Appends a b (Given Fact Nothing)
    → Appends b c fragment
    → Appends a c (Given Fact fragment)
given_first {fragment} checks emits = weaken (checks ▸ emits) λ at _ to code. record {
  fact = code.first.fact;
  code = subst (λ start. fragment at start to) code.first.code code.rest;
}

pub store_first_table :
    (plan : Plan) (depth term : ℕ) (all rest : List GenericArg) (a b c d : Draft)
    → all ≡ GenericArg.Known term ∷ rest
    → Appends a b (Given (term < term_count plan) (LoadTable plan Register.Rax term))
    → Appends b c (StoreWord (below Register.Rbp depth) Register.Rax)
    → Appends c d (StoreTables plan (depth - 8) (map generic_arg_of rest))
    → Appends a d (StoreTables plan depth (map generic_arg_of all))
store_first_table _ _ _ _ _ _ _ _ _ starts loads stores others = rw starts (loads ▸ stores ▸ others)

pub taken_by_next : (plan : Plan) (local : ℕ)
    → taken_by plan (local + 1) ≡ after_argument (local_passing plan local) (taken_by plan local)
taken_by_next plan local = rw add-one

pub prologue_code : {a b c d e f : Draft} (plan : Plan) (id : ℕ)
    → Appends a b (OpenFrameOf (fixed_size plan))
    → Appends b c
        (When (is_by_address (own_signature plan).result) (StoreWord result_home Register.R11))
    → Appends c d (ForEach (length plan.f.parameters) (Receive plan))
    → Appends d e (When plan.instantiates (FindTables plan id))
    → Appends e f
        (ForEach (length (local_types plan.f)) (SetUpWith plan (length plan.f.parameters)))
    → MayStart plan
    → locals_depth plan ≤ plan.greatest_depth
    → fixed_size plan ≤ 0x80000000
    → Appends a f (PrologueCode plan id)
prologue_code _ _ opens saves receives finds sets_up may_start has_locals is_small =
    given may_start (given (has_locals, is_small) opens ▸ (saves ▸ receives) ▸ finds ▸ sets_up)
