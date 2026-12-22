// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why the specializer left a function as it is, in words.

use fallback::Cause;
use mir::{AllStatements, Entry, Function, Statement};

const SPECIALIZER: &str = "the specializer";

#[never_panics]
pub fn unspecialized(function: &Function<'_>) -> Cause {
    let reason = if opens_a_table(function) {
        "it opens or upcasts a `dyn`"
    } else if let Entry::Resume(..) = &function.entry {
        "it resumes, and its plain form misses a limit"
    } else {
        "it has a form that isn't read, or misses a limit"
    };
    Cause {
        pass: SPECIALIZER,
        reason,
    }
}

pub const NOT_COPIED: Cause = Cause {
    pass: SPECIALIZER,
    reason: "the caller's fuel buys no copy, or none can be made",
};

#[never_panics]
fn opens_a_table(function: &Function<'_>) -> bool {
    for statement in AllStatements::new(function.body.clone()) {
        if let Statement::WithWitness(..) = statement {
            return true;
        }
    }
    false
}
