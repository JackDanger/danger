// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The queries from source to MIR.

ghost { from Rattle.driver.specs.Inputs use MayAsk, inputs_of };
ghost { from Rattle.driver.specs.Ranks use WaitsUpTo };
ghost { from Rattle.driver.types use query-Key as Key };
ghost { from Rattle.engine.specs.Reader use Extends };
ghost { from RattleLemmas.Results use IfErr };

use crate::batch::Batch;
use crate::checked::Checked;
use crate::passes;
use crate::query::{Db, Key, Passes, Read, read};
use crate::scratch::SpareTested;
use base::ItemId;
use engine::Mode;
use limits::{
    ENTRIES_IN_SPARES, ENTRIES_PER_SPARE, GROUPS_PER_SHARE, ITEMS_IN_STAGES, MAX_ITEMS_PER_STAGE,
    MIN_ENTRIES_PER_SPARE, MIN_ITEMS_PER_STAGE,
};
use pool::Pool;
use std::collections::HashMap;
use std::mem::replace;
use std::sync::Arc;

/// The MIR of batches that were lowered before their queries ran.
pub type Ahead = HashMap<ItemId, Arc<Checked>>;

pub fn mir(
    context: &Passes,
    tested: &SpareTested<'_>,
    revealed: &SpareTested<'_>,
    ahead: &Ahead,
    db: &mut Db<'_>,
    id: ItemId,
) -> Read<Arc<Checked>>
    requires { MayAsk (inputs_of db.old) (Key.Text id) }
    ensures reader { Extends db.old db.new }
    ensures waits { WaitsUpTo 1 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    let text = &read(db, Key::Text(id))?.text().batch;
    if let Some(checked) = ahead.get(&id) {
        return Ok(checked.clone());
    }
    let mut lowered = lower_group(
        context,
        tested,
        revealed,
        std::slice::from_ref(text),
        MIN_ITEMS_PER_STAGE,
        ENTRIES_PER_SPARE,
    );
    Ok(lowered.swap_remove(0))
}

/// Most batches have too few items to fill the stages, so neighbors are lowered together. This
/// records no reads, so it is only for a one-shot build.
pub fn lower_ahead(
    context: &Passes,
    tested: &SpareTested<'_>,
    revealed: &SpareTested<'_>,
    mut batches: Vec<Arc<Batch>>,
    pool: &Pool,
) -> Ahead {
    // Items of one kind take the same paths through the passes.
    batches.sort_by_key(|it| it.kind as u8);
    let groups = groups_of(batches, pool.threads());
    let share = ITEMS_IN_STAGES / pool.threads().max(1);
    let items_per_stage = share.min(MAX_ITEMS_PER_STAGE).max(MIN_ITEMS_PER_STAGE);
    let entries = ENTRIES_IN_SPARES / pool.threads().max(1);
    let entries = entries.min(ENTRIES_PER_SPARE).max(MIN_ENTRIES_PER_SPARE);
    let lowered = pool.map(&groups, |group| {
        lower_group(context, tested, revealed, group, items_per_stage, entries)
    });

    let mut ahead = HashMap::new();
    'groups: for (group, all) in groups.iter().zip(lowered.into_iter()) {
        'batches: for (batch, checked) in group.iter().zip(all.into_iter()) {
            ahead.insert(batch.id, checked);
        }
    }
    ahead
}

fn lower_group(
    context: &Passes,
    tested: &SpareTested<'_>,
    revealed: &SpareTested<'_>,
    batches: &[Arc<Batch>],
    items_per_stage: usize,
    entries_per_spare: usize,
) -> Vec<Arc<Checked>>
    ensures { length batches.now ≤ length result }
{
    let mut scratch = context.scratches.take();
    scratch.elaborate.set_entries_per_spare(entries_per_spare);
    let (mut marks, mut revealed_marks) = (tested.take(), revealed.take_lazy());
    let records_reads = matches!(context.mode, Mode::Incremental);
    let mut kept = Vec::new();
    'kept: for batch in batches.iter().rev() {
        kept.append(&mut context.reusable.take(batch));
    }
    let lowered = passes::lower_batches(
        &context.scope,
        &mut scratch,
        &mut marks,
        &mut revealed_marks,
        batches,
        kept,
        items_per_stage,
        records_reads,
    );
    context.scratches.give_back(scratch);
    tested.give_back(marks);
    revealed.give_back_lazy(revealed_marks);
    lowered
}

/// They get shorter toward the end, so that the threads finish at about the same time.
fn groups_of(batches: Vec<Arc<Batch>>, threads: usize) -> Vec<Vec<Arc<Batch>>> {
    // One thread waits for no other, so it gets one group.
    let others = threads.saturating_sub(1).saturating_mul(GROUPS_PER_SHARE);
    let (shares, mut left) = (others.saturating_add(1), 0usize);
    'total: for batch in &batches {
        left = left.saturating_add(batch.source_len());
    }

    let (mut groups, mut group, mut bytes) = (Vec::new(), Vec::new(), 0usize);
    'groups: for batch in batches {
        bytes = bytes.saturating_add(batch.source_len());
        group.push(batch);
        if bytes >= left / shares {
            groups.push(replace(&mut group, Vec::new()));
            (left, bytes) = (left.saturating_sub(bytes), 0);
        }
    }
    groups
}
