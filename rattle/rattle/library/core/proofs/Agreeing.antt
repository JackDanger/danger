-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Why a type may recur through each of these.
from RattleGenerated.Prelude use ThisTarget
mod Agreeing {𝓁} ⦃this_target : ThisTarget⦄ where
use Rattle.core.crate.goals {𝓁} as goals
from RattleStatements.Proofs.Reader {𝓁} use same_reader

pub cell-UnsafeCell-agrees-by_hand : goals.cell-UnsafeCell-agrees
cell-UnsafeCell-agrees-by_hand _ _ _ _ _ _ agrees = agrees

pub cell-plain_cell-Cell-agrees-by_hand : goals.cell-plain_cell-Cell-agrees
cell-plain_cell-Cell-agrees-by_hand _ _ _ _ _ _ _ = same_reader _ _

pub cell-ref_cell-RefCell-agrees-by_hand : goals.cell-ref_cell-RefCell-agrees
cell-ref_cell-RefCell-agrees-by_hand _ _ _ _ _ _ _ = same_reader _ _

pub cell-once_cell-OnceCell-agrees-by_hand : goals.cell-once_cell-OnceCell-agrees
cell-once_cell-OnceCell-agrees-by_hand _ _ _ _ _ _ _ = same_reader _ _

pub cell-keyed_cell-EntryCell-agrees-by_hand : goals.cell-keyed_cell-EntryCell-agrees
cell-keyed_cell-EntryCell-agrees-by_hand _ _ _ _ _ _ agrees = agrees

pub cell-keyed_cell-Seen-agrees-by_hand : goals.cell-keyed_cell-Seen-agrees
cell-keyed_cell-Seen-agrees-by_hand _ _ _ _ _ _ agrees = record {
  on = λ model small i. (model, agrees.on model small i);
}

pub sync-keyed_once-EntryOnce-agrees-by_hand : goals.sync-keyed_once-EntryOnce-agrees
sync-keyed_once-EntryOnce-agrees-by_hand _ _ _ _ _ _ agrees = agrees

pub sync-set_once-SetOnce-agrees-by_hand : goals.sync-set_once-SetOnce-agrees
sync-set_once-SetOnce-agrees-by_hand _ _ _ _ _ _ _ = same_reader _ _
