// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Waiting on a metavariable (section 16).
//!
//! Within this crate a judgment that is blocked on a metavariable stops (2.11, 19.7), and the whole
//! match waits (16.3). What is tried again, and when the waiting ends (16.5), is decided where the
//! match was started.
