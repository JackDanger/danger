// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Takes many functions through the specializer, then through the flat backend, and then through the
//! rest. All together have more code than a processor's caches hold.

use super::Worker;
use crate::claims::Own;
use base::ItemId;
use codegen::BuildError;
use std::collections::VecDeque;

impl<'c, 'a> Worker<'c, 'a> {
    /// Says whether it took anything.
    pub(super) fn try_run(
        &mut self,
        turn: &mut VecDeque<Own<'a>>,
        most: usize,
        found: &mut Vec<Own<'a>>,
    ) -> Result<bool, BuildError> {
        let claimed = self.claim_instances(most)?;
        let (items, ids) = take_front(turn, most.saturating_sub(claimed.len()));
        let mut copies = Vec::new();
        'copies: for &(id, _) in &claimed {
            copies.push(id);
        }
        self.session.write_run(&copies, &ids);

        'instances: for &(id, is_exposed) in &claimed {
            self.make_recalled(id, is_exposed, found)?;
        }
        let mut drafts = Vec::with_capacity(items.len());
        'drafted: for item in items {
            drafts.push(self.draft_item(item.library(), item.id(), true)?);
        }
        'emitted: for (subject, draft) in drafts {
            let emitted = self.emitter.emit(&subject, draft)?;
            self.keep(emitted, found);
        }

        // Code that is left would have hidden what came after it.
        if let Some(id) = self.session.left_in_run() {
            return Err(BuildError::Missing(id));
        }
        Ok(!claimed.is_empty() || !ids.is_empty())
    }

    /// Those that are this thread's, and whether each is to be declared.
    fn claim_instances(&mut self, most: usize) -> Result<Vec<(ItemId, bool)>, BuildError> {
        let mut claimed = Vec::new();
        while claimed.len() < most {
            let is_exposed = self.queue_exposed();
            let Some(instance) = self.session.next_instance() else {
                break;
            };
            let is_own = self.claim(instance, is_exposed)?;
            self.session.set_aside();
            if is_own {
                claimed.push((instance.id, is_exposed));
            }
        }
        Ok(claimed)
    }

    fn make_recalled(
        &mut self,
        id: ItemId,
        is_exposed: bool,
        found: &mut Vec<Own<'a>>,
    ) -> Result<(), BuildError> {
        if self.session.recall(id)
            && let Some(instance) = self.session.next_instance()
        {
            return self.make_instance(instance, is_exposed, true, found);
        }
        Err(BuildError::Missing(id))
    }
}

/// With their ids.
fn take_front<'a>(turn: &mut VecDeque<Own<'a>>, count: usize) -> (Vec<Own<'a>>, Vec<ItemId>) {
    let (mut taken, mut ids) = (Vec::new(), Vec::new());
    while taken.len() < count
        && let Some(item) = turn.pop_front()
    {
        ids.push(item.id());
        taken.push(item);
    }
    (taken, ids)
}
