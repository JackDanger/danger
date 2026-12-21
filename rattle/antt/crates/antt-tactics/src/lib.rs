// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The prelude's tactics (docs/elaborator/crates.md): each is a function from a call's task to its answer (s4 §4.13). A tactic reads no text and
//! works on a machine of its own. Nothing here is trusted: the kernel judges the term that comes back.
#![forbid(unsafe_code)]
#![allow(clippy::type_complexity)]

pub mod list;
pub mod no;
mod task;
pub mod tc;

mod calls;
mod clauses;
pub mod lemma;
pub mod matcher;
pub mod motive;
pub mod walk;
pub mod written;

// (by its path, so that the files which it lists stand beside it)
#[path = "ours.rs"]
pub mod ours;

pub use antt_tree::finding::Kind;
pub use antt_tree::{self as tree, Place};
pub use antt_values as values;
pub use list::{Entry, Function, Given, Head, Is, Opened, Read};
pub use no::{Class, Fields, No, Part, Res};
pub use task::{CEILING, Loaded, MOST_STEPS, Rows, Tactics, broke_off};
pub use tc::Tc;

pub use ours::lemmas_named;

use antt_values::{Tm, Val};
use ours::*;

/// What a tactic gives: a term of the goal, under the call's entries and then a variable for each rest ([`Tc::rest`]); of a shape that states it, its type.
pub struct Made {
    pub term: Tm,
    pub ty: Option<Val>,
}

impl Made {
    pub fn of(term: Tm) -> Made {
        Made { term, ty: None }
    }
}

/// What runs a call.
pub struct Code<'a> {
    /// the defaults of its options
    pub options: Vec<u64>,
    /// which of them is `steps`
    pub steps: Option<usize>,
    /// It ends whatever it is given, so it has no ceiling.
    pub always_ends: bool,
    /// It neither evaluates a term of its goal nor builds on it, so it may leave its check to the kernel ([`Tc::leaves_the_check`]).
    pub unread: bool,
    /// It is the prelude's, and its no is not passed over by the run: it may make a last attempt.
    pub tries_again: bool,
    pub run: &'a dyn Fn(&mut Tc, Given) -> Res<Made>,
}
