// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Puts the heuristics' choices in the forms that the passes ask for.

ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use AreWalkable, IsWalkable };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as slice_get };

use crate::finished::Finished;
use crate::passes::inline::Callees;
use crate::table::at;
use crate::waves::Jobs;
use base::ItemId;
use mir::PackedFunction;

/// The functions of earlier waves.
#[derive(Drop)]
pub struct Earlier<'p, 'l> {
    pub jobs: &'p Jobs<'p, 'l>,
    pub finished: &'p [Option<&'p Finished>],
    /// How many calls of each node are left once all are optimized, or empty before that.
    pub callers: &'p [u32],
    ghost has_each: { length finished.now ≡ length jobs.now.jobs },
    ghost are_walkable: { AreWalkable finished.now },
}

impl<'p, 'l> Earlier<'p, 'l> {
    /// Whether every node has been optimized once.
    pub fn are_all(&self) -> bool {
        !self.callers.is_empty()
    }

    pub fn result_of(&self, node: u32) -> Option<&'p Finished>
        requires { node < length self.now.jobs.now.jobs }
        ensures found { IfSome result λ it. slice_get self.now.finished.now node ≡ Some (Some it) }
        ensures walkable { IfSome result λ it. IsWalkable it.now.function }
    {
        source_at(self.finished, node)
    }
}

impl<'p, 'l> Callees for Earlier<'p, 'l> {
    ghost { from Rattle.mir_optimizer.specs.Waves.Jobs use offered };

    ghost offers = { λ it. offered it.jobs.now it.finished.now };

    fn get(&self, id: ItemId) -> Option<&PackedFunction> {
        let (node, _job) = self.jobs.find(id)?;
        let source = source_at(self.finished, node)?;
        Some(&source.function)
    }
}

fn source_at<'p>(finished: &[Option<&'p Finished>], node: u32) -> Option<&'p Finished>
    requires { node < length finished.now }
    ensures { IfSome result λ it. slice_get finished.now node ≡ Some (Some it) }
{
    match at(finished, node as usize) {
        Some(source) => Some(*source),
        None => None,
    }
}
