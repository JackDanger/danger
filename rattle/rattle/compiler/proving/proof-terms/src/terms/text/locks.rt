// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Says what a goal about `lock_limit` is for. Each text states a rule, since the goal may fail for another reason.

use crate::builder::Builder;
use crate::items::Callable;
use crate::terms::text::mentions;

const ORDER: &str = "  -- to rule out deadlock, a thread takes locks in order of falling level\n";

const FIRST_LOCK: &str = "  -- so what this takes needs a known level, below that of any lock that the caller holds
  -- a function asks for that with `total_if { LEVEL + 1 < this-call.lock_limit }`
";

const IN_CLOSURE: &str = "  -- a closure's `total_if` isn't inferred, so this has to hold at every `this-call.lock_limit`
  -- if it doesn't, write the callee's `total_if` on the closure, which then needs its own `requires`
";

/// Whether its condition for ending does.
fn reads_lock_limit(callee: Callable<'_>) -> bool {
    for wording in &callee.clauses().wordings {
        if matches!(wording.part.as_str(), "total_if" | "spec")
            && mentions(wording.text.as_str(), "lock_limit")
        {
            return true;
        }
    }
    false
}

impl<'a> Builder<'a> {
    /// For the goal that this callee ends.
    pub(crate) fn lock_limit_text(&self, callee: Callable<'a>) -> String {
        if !reads_lock_limit(callee) {
            return String::new();
        }

        let (held, acquires) = (self.held_text(), callee.summary().acquires);
        if !held.is_empty() {
            let rule = if acquires {
                "what this takes needs a known level,"
            } else {
                "this call may take only locks with a level"
            };
            format!("{ORDER}  -- so {rule} below that of any lock that is still held: {held}\n")
        } else if acquires {
            format!("{ORDER}{FIRST_LOCK}")
        } else if self.infers_pre() {
            String::from(IN_CLOSURE)
        } else {
            String::new()
        }
    }
}
