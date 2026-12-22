// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scratch id is issued once, tested
//! through the public API alone, as a Rust caller outside the crate meets it.
//!
//! A term handle (`TmId`) is four bytes and `Copy`, so nothing stops a caller from keeping one
//! after the term it named has been dropped. A term that may be dropped is therefore built in the
//! driver's scratch region or in a task's arena, under an id that no arena of the session issues
//! again. A handle that has outlived its term names nothing, and every use of it is refused in
//! words. It never comes to name whatever was built next, which the kernel would check and install
//! in good faith: nothing false, but not what the caller built. What a caller wants to keep of a
//! region it copies into the final tables itself, under the region's seal ([`common::keep`]).
//!
//! There are three parts. [`small`] is small programs, one property each. [`every_sequence`] runs
//! every short sequence of arena and door calls and asks that whatever was installed is what the
//! caller built. [`model`] is a long random walk over the driver and several task arenas, against a
//! model that knows what every handle ever issued should read as.
//!
//! Not covered: a handle shown to ANOTHER SESSION that holds something under the same number. Each
//! session counts its scratch ids from the same first id, so the promise is one session's. So does a hand:
//! of its handles the end of [`small`] shows that no door takes one.

#![allow(
    clippy::disallowed_types,
    reason = "the ban is for what is printed or saved"
)]

use antt_text::door;

mod common;
mod every_sequence;
#[path = "../common/judged.rs"]
mod judged;
mod model;
mod small;
