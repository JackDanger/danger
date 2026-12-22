// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Core texts as `antt` checks and computes them.

pub const BY: antt_text::session::Normalizes = antt_elab::session::normal_form_of_a_core_definition;

pub fn session(stack: antt_terms::StackBudget) -> antt_text::Session {
    antt_elab::session::kernel::core_session(stack)
}
