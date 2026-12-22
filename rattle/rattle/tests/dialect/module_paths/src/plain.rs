// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A path starts beside this file, or else in the folder of the module around it.

#[path = "parts/leaf.rs"]
pub mod near;

pub mod inline {
    #[path = "far_away.rs"]
    pub mod far;
}
