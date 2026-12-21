// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unmet bounds on the open lifetimes of a returned type. Where those are many, the flows are far
//! more, and most just equate two inferred origins. So the searches go by classes of such origins.

ghost { from Rattle.borrowck.specs.Ids.Rows use Each };
ghost { from Rattle.borrowck.specs.Ids.Tables use HasOrigin, IsFlow, IsReached };
ghost { from Rattle.borrowck.types use signature-Unmet as Unmet };
ghost { from RattleLemmas.Quantifiers use All };

use crate::ids::{OriginId, key};
use crate::origins::{Flow, static_origin};
use crate::range::IdRange;
use crate::regions::Relations;
use crate::signature::{Unmet, is_unmet, passes_bounds_on};
use crate::tables::table::Table;
use base::Id;
use limits::LIFETIMES_TO_SHARE_SEARCHES;
use std::collections::HashSet;

type ByOrigin<V> = Table<key::Origin, V>;

type LinkId = Id<key::Row>;

/// The named lifetimes, and apart from them the open ones if they are many.
pub fn split_open(relations: &Relations) -> (IdRange<key::Origin>, IdRange<key::Origin>)
    ensures {
        (result.0.end ≤ relations.now.tables.origins)
        × (result.1.end ≤ relations.now.tables.origins)
    }
{
    let mut open = relations.tables.named_origins();
    if relations.open_count <= LIFETIMES_TO_SHARE_SEARCHES {
        return (open, IdRange::empty());
    }
    let count = open.len().saturating_sub(relations.open_count);
    let others = open.split_front(count);
    (others, open)
}

/// The bounds that a search from each would find, in another order and with no step.
pub fn add_unmet(relations: &Relations, mut open: IdRange<key::Origin>, out: &mut Vec<Unmet>)
    requires open { open.end ≤ relations.now.tables.origins }
    requires steps { All (λ (it : Unmet). IsReached relations.now.tables it.step) out.old }
    ensures { All (λ (it : Unmet). IsReached relations.now.tables it.step) out.new }
{
    if open.is_empty() {
        return;
    }
    let links = Links::between(relations, &mut classes(relations));
    let mut searched_for = Table::new();
    searched_for.refill(relations.tables.next_origin().index(), static_origin());
    while let Some(shorter) = open.pop_front() {
        if passes_bounds_on(relations, shorter, shorter) {
            links.search(relations, shorter, &mut searched_for, out);
        }
    }
}

/// By origin, an older one of its class, or itself if there is none.
fn classes(relations: &Relations) -> ByOrigin<OriginId>
    ensures len { length result ≡ relations.now.tables.origins }
    ensures valid { Each result (HasOrigin relations.now.tables) }
{
    let (tables, mut older) = (&relations.tables, Table::new());
    'origins: for index in 0..tables.next_origin().index() {
        older.push(Id::new(index));
    }
    'flows: for index in 1..tables.next_flow().index() {
        let (there, back) = (tables.flow(Id::new(index - 1)), tables.flow(Id::new(index)));
        if are_equated(relations, there, back) {
            let (one, other) = (oldest(&mut older, back.from), oldest(&mut older, back.to));
            older.set(one.max(other), one.min(other));
        }
    }
    older
}

/// Whether each flows into the other, and a search goes on from both.
#[inline]
fn are_equated(relations: &Relations, there: Flow, back: Flow) -> bool
    requires { IsFlow relations.now.tables back }
{
    there.from == back.to
        && there.to == back.from
        && passes_bounds_on(relations, back.from, back.to)
        && passes_bounds_on(relations, back.to, back.from)
}

/// The origin that stands for the class. It shortens the way there.
#[inline]
fn oldest(older: &mut ByOrigin<OriginId>, mut origin: OriginId) -> OriginId
    requires { (origin < length older.old) × Each older.old (λ it. it < length older.old) }
    ensures len { length older.new ≡ length older.old }
    ensures valid { (result < length older.old) × Each older.new (λ it. it < length older.old) }
{
    loop {
        let next = older.get(origin);
        if next == origin {
            return origin;
        }
        let after = older.get(next);
        older.set(origin, after);
        origin = after;
    }
}

/// The flows between classes, each once.
#[derive(Drop)]
struct Links {
    /// By class, the last that goes into it. An id past the end stands for none.
    last_into: ByOrigin<LinkId>,
    /// Where each comes from, and the one before it into the same class.
    rows: Table<key::Row, (OriginId, LinkId)>,
}

impl Links {
    fn between(relations: &Relations, older: &mut ByOrigin<OriginId>) -> Self
        requires len { length older.old ≡ relations.now.tables.origins }
        requires valid { Each older.old (HasOrigin relations.now.tables) }
        ensures len { length result.last_into ≡ relations.now.tables.origins }
        ensures valid { Each result.rows (λ it. HasOrigin relations.now.tables it.0) }
    {
        let (mut last_into, mut rows, mut seen) = (Table::new(), Table::new(), HashSet::new());
        last_into.refill(older.len(), Id::new(u32::MAX));
        for index in 0..relations.tables.next_flow().index() {
            let flow = relations.tables.flow(Id::new(index));
            let (from, to) = (oldest(older, flow.from), oldest(older, flow.to));
            if from != to && seen.insert((from.index(), to.index())) {
                let link = rows.push((from, last_into.get(to)));
                last_into.set(to, link);
            }
        }
        Links { last_into, rows }
    }

    /// `searched_for` has, by class, the last lifetime whose search came to it.
    fn search(
        &self,
        relations: &Relations,
        shorter: OriginId,
        searched_for: &mut ByOrigin<OriginId>,
        out: &mut Vec<Unmet>,
    )
        requires shorter { HasOrigin relations.now.tables shorter }
        requires lens {
            (length self.now.last_into ≡ relations.now.tables.origins)
            × (length searched_for.old ≡ relations.now.tables.origins)
        }
        requires valid { Each self.now.rows (λ it. HasOrigin relations.now.tables it.0) }
        requires steps {
            All (λ (it : Unmet). IsReached relations.now.tables it.step) out.old
        }
        ensures len { length searched_for.new ≡ length searched_for.old }
        ensures steps { All (λ (it : Unmet). IsReached relations.now.tables it.step) out.new }
    {
        searched_for.set(shorter, shorter);
        let mut pending = vec![self.last_into.get(shorter)];
        while let Some(link) = pending.pop() {
            let Some((longer, earlier)) = self.rows.find(link) else {
                continue;
            };
            pending.push(earlier);
            if searched_for.get(longer) == shorter {
                continue;
            }
            searched_for.set(longer, shorter);
            if passes_bounds_on(relations, longer, shorter) {
                pending.push(self.last_into.get(longer));
            } else if is_unmet(relations, longer, shorter) {
                let step = Id::new(0);
                out.push(Unmet {
                    longer,
                    shorter,
                    step,
                });
            }
        }
    }
}
