// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lays classes in the frame, over those that are no longer needed, and writes the plan.

ghost { from Rattle.o3_homes.specs.Bounds use AreClasses, AreSlots, IsSlot };

use crate::classes::{Anchor, Class, Classes};
use crate::flow::Meeting;
use crate::rows::{Form, Row};
use crate::{Plan, Spot};
use mir::Local;

/// A class takes no slot that is more than this many times its size.
const SLACK: u64 = 4;

/// Checking a statement takes time for each local that has a value in a slot, so the rest of
/// the classes don't share.
const MOST_SLOTS: usize = 64;

/// The points from a class's first mention to its last.
#[derive(Clone, Copy)]
struct Span {
    first: u64,
    last: u64,
}

#[derive(Clone, Copy)]
struct Slot {
    start: u64,
    size: u64,
    taken_until: u64,
}

#[derive(Drop)]
struct Frame {
    slots: Vec<Slot>,
    size: u64,
}

pub(crate) fn pack(rows: &[Row], classes: &Classes, meetings: Vec<Meeting>) -> Plan
    requires { AreClasses classes.now (length rows.now) }
    ensures { length result.spots ≡ length rows.now }
{
    let spans = spans(rows, classes);
    let mut frame = Frame {
        slots: Vec::new(),
        size: 0,
    };
    let slots = lay(rows, classes, &spans, &mut frame);
    frame.settle();
    let mut spots = Vec::new();
    for row in 0..rows.len() {
        let place = classes.places[row];
        let class = classes.classes[place.class];
        let offset = place.start.wrapping_sub(class.low);
        let start = frame.start_of(slots[place.class]);
        let around = rows[place.class].cut.local;
        spots.push(spot(&rows[row], class, start, offset, around));
    }
    let lasting = lasting(rows, &spots, meetings);
    Plan {
        spots,
        room: frame.size,
        lasting,
    }
}

fn spot(row: &Row, class: Class, start: Option<u64>, offset: u64, around: Local) -> Spot {
    match (row.form, class.anchor) {
        (Form::Scalars, _) => Spot::Registers,
        (Form::Words, _) => Spot::Words,
        (Form::Relay, _) => Spot::Relay,
        (Form::Lent, _) => Spot::Lent,
        _ if row.is_storage && class.members == 1 => Spot::Own,
        (_, Anchor::Result) => Spot::Result(offset),
        (_, Anchor::Parameter) if row.is_parameter => Spot::Parameter,
        (_, Anchor::Parameter) => Spot::Inside(around, offset),
        _ => match start {
            Some(start) if row.is_storage => {
                Spot::Storage(start.saturating_add(offset), row.cut.size)
            }
            Some(start) => Spot::Shared(start.saturating_add(offset)),
            None => Spot::Own,
        },
    }
}

fn lies_in_frame(row: &Row, class: Class) -> bool {
    let is_idle = row.is_storage && class.members == 1;
    row.may_share() && !row.is_parameter && !is_idle && class.anchor == Anchor::Free
}

/// By class.
fn spans(rows: &[Row], classes: &Classes) -> Vec<Span>
    requires { AreClasses classes.now (length rows.now) }
    ensures { length result ≡ length rows.now }
{
    let none = Span {
        first: u64::MAX,
        last: 0,
    };
    let mut spans = vec![none; rows.len()];
    for row in 0..rows.len() {
        let class = classes.places[row].class;
        spans[class] = widened(spans[class], &rows[row]);
    }
    spans
}

fn widened(span: Span, row: &Row) -> Span {
    let Span {
        mut first,
        mut last,
    } = span;
    if let (Some(&start), Some(&end)) = (row.live.first(), row.live.last()) {
        first = first.min(start);
        last = last.max(end);
    }
    // The statement that writes it reads first.
    if let (Some(earliest), Some(latest)) = (row.writes.first(), row.writes.last()) {
        first = first.min(earliest.point.saturating_sub(1));
        last = last.max(latest.point);
    }
    Span { first, last }
}

/// Gives the slot of each class that shares.
fn lay(rows: &[Row], classes: &Classes, spans: &[Span], frame: &mut Frame) -> Vec<Option<usize>>
    requires { AreClasses classes.now (length rows.now) × (length spans.now ≡ length rows.now) }
    ensures count { length result ≡ length rows.now }
    ensures slots { AreSlots result (length frame.new.slots) }
{
    let (mut order, mut starts) = (Vec::new(), Vec::new());
    for row in 0..rows.len() {
        starts.push(None);
        let class = classes.classes[row];
        if class.members > 0 && lies_in_frame(&rows[row], class) {
            order.push((spans[row].first, row));
        }
    }
    order.sort_by_key(|it| it.0);

    for &(_, row) in &order {
        let class = classes.classes[row];
        starts[row] = frame.take(class.high.wrapping_sub(class.low), spans[row]);
    }
    starts
}

impl Frame {
    /// Gives a free slot, which grows if it has to, or a new one.
    fn take(&mut self, bytes: u64, span: Span) -> Option<usize>
        ensures {
            IsSlot result (length self.new.slots) × (length self.old.slots ≤ length self.new.slots)
        }
    {
        let size = bytes.saturating_add(15) / 16 * 16;
        if let Some(best) = self.find(size, span.first) {
            let slot = &mut self.slots[best];
            slot.taken_until = span.last;
            slot.size = slot.size.max(size);
            return Some(best);
        }
        let next = self.slots.len();
        if next >= MOST_SLOTS {
            return None;
        }
        self.slots.push(Slot {
            start: 0,
            size,
            taken_until: span.last,
        });
        Some(next)
    }

    /// Lays the slots one after another, once they have their sizes.
    fn settle(&mut self)
        ensures { length self.new.slots ≡ length self.old.slots }
    {
        for index in 0..self.slots.len() {
            self.slots[index].start = self.size;
            self.size = self.size.saturating_add(self.slots[index].size);
        }
    }

    fn start_of(&self, slot: Option<usize>) -> Option<u64>
        requires { IsSlot slot (length self.now.slots) }
    {
        Some(self.slots[slot?].start)
    }

    /// The smallest free slot that holds so much, or else the largest that doesn't.
    fn find(&self, size: u64, from: u64) -> Option<usize>
        ensures { (it : _) → result ≡ Some it → it < length self.now.slots }
    {
        let roomy = size.saturating_mul(SLACK);
        let (mut best, mut least) = (None, u64::MAX);
        for index in 0..self.slots.len() {
            let slot = self.slots[index];
            let cost = if size <= slot.size {
                slot.size
            } else {
                roomy.saturating_add(size - slot.size)
            };
            if slot.taken_until < from && slot.size <= roomy && cost < least {
                best = Some(index);
                least = cost;
            }
        }
        best
    }
}

fn is_shared(spot: Spot) -> bool {
    matches!(
        spot,
        Spot::Shared(_) | Spot::Result(_) | Spot::Parameter | Spot::Inside(..) | Spot::Lent
    )
}

/// The meetings are in the order of their points.
fn lasting(rows: &[Row], spots: &[Spot], meetings: Vec<Meeting>) -> Vec<Vec<Local>>
    requires { length spots.now ≡ length rows.now }
{
    let mut needed = Vec::new();
    for meeting in &meetings {
        needed.push((meeting.order, Vec::new()));
    }
    for row in 0..rows.len() {
        if is_shared(spots[row]) {
            list(&mut needed, &meetings, &rows[row].live, rows[row].cut.local);
        }
    }

    needed.sort_by_key(|entry| entry.0);
    let mut lasting = Vec::new();
    while let Some((_, locals)) = needed.pop() {
        lasting.push(locals);
    }
    lasting
}

/// Adds the local at each meeting that lies in one of its ranges.
fn list(needed: &mut Vec<(u64, Vec<Local>)>, meetings: &[Meeting], live: &[u64], local: Local)
    requires { length needed.old ≡ length meetings.now }
    ensures { length needed.new ≡ length needed.old }
{
    let (mut first, mut is_start) = (0, true);
    for &bound in live {
        let next = meetings.partition_point(|meeting| meeting.point < bound);
        if !is_start {
            for index in first..next {
                needed[index].1.push(local);
            }
        }
        first = next;
        is_start = !is_start;
    }
}
