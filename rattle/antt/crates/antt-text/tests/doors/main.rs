// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The doors of a session (`antt_terms::Globals`) with antt-judge behind it: ids, names, groups, loads, promises and trust,
//! and what a caller that misuses them is told.

#![allow(
    clippy::disallowed_types,
    reason = "the ban is for what is printed or saved"
)]

use antt_text::door;

mod build;
mod common;
#[path = "../common/judged.rs"]
mod judged;

mod a_group_goes_in_whole_or_not_at_all;
mod a_hand_apart_is_seen_by_nobody;
mod a_judged_is_the_kernels_own_word;
mod a_number_made_by_hand_does_not_wrap;
mod a_promise_is_kept_or_withdrawn;
mod a_reserved_id_is_used_once;
mod an_index_does_not_wrap;
mod an_own_item_is_not_in_view;
mod api_promises;
mod api_refusals;
mod assumed;
mod board_ids_are_read_from_the_board;
mod boundary_walks_are_bounded;
mod data;
mod foreign_prepared;
mod groups_and_ids_by_a_model;
mod one_shot_door_undoes_its_preparation;
mod prepare;
mod sealed;
mod shared_signature_terms_are_bounded;
mod the_scope_pass_reads_every_part_at_its_depth;
mod trace;
mod trust_report;
