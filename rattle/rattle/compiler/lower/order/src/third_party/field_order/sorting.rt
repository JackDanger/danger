// Modified by Anthropic, 2026-12-14

//! Adapted from rustc's ordering of fields.

use crate::sorting::{Extent, Field, numbers};
use layout::Layout;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Start {
    AtZero,
    /// Small fields go first here, in the padding after an enum's tag.
    AfterTag,
}

/// The end of the variant toward which its largest niche is moved.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Bias {
    Front,
    Back,
}

/// How many bytes of a variant lie on each side of its largest niche.
#[derive(Clone, Copy)]
struct Room {
    before: u64,
    after: u64,
}

/// An enum keeps its other variants on one side of a niche, so this leaves the most room there.
pub fn sort(fields: &[Field], start: Start) -> Vec<u32> {
    let front = sorted(fields, start, Bias::Front);
    let room = room_in(&front, start, Bias::Front);
    if room.before == 0 || room.after == 0 {
        return numbers(&front);
    }

    let back = sorted(fields, start, Bias::Back);
    if room_in(&back, start, Bias::Back).before > room.before.max(room.after) {
        return numbers(&back);
    }
    numbers(&front)
}

fn sorted(fields: &[Field], start: Start, bias: Bias) -> Vec<Field> {
    let (mut most_align, mut most_spare) = (1u64, 0u64);
    for field in fields {
        most_align = most_align.max(field.layout.align());
        most_spare = most_spare.max(field.layout.niche_count());
    }

    let mut all = fields.to_vec();
    all.sort_unstable_by_key(|it| {
        let group = group_of(it.layout, most_align, most_spare, bias);
        (key_of(it.layout, group, start, bias), it.position)
    });
    all
}

/// The logarithm of an alignment that the field doesn't disturb. So `[u8; 4]` goes with `u32`, unless
/// that would keep a niche from its end.
fn group_of(layout: Layout, most_align: u64, most_spare: u64, bias: Bias) -> u32 {
    let by_size = layout.size().max(layout.align()).trailing_zeros();
    if most_spare == 0 {
        by_size
    } else if bias == Bias::Front {
        by_size.min(most_align.trailing_zeros())
    } else if layout.niche_count() == most_spare {
        layout.align().trailing_zeros()
    } else {
        by_size
    }
}

fn key_of(layout: Layout, group: u32, start: Start, bias: Bias) -> (u32, u64, u64) {
    let (spare, room) = (layout.niche_count(), room_around(layout));
    match (start, bias) {
        (Start::AfterTag, _) => (group, spare, 0),
        (Start::AtZero, Bias::Front) => (!group, !spare, room.before),
        (Start::AtZero, Bias::Back) => (!group, spare, !room.after),
    }
}

fn room_around(layout: Layout) -> Room {
    if layout.niche_count() == 0 {
        return Room {
            before: 0,
            after: 0,
        };
    }
    let before = layout.niche_offset();
    let after = layout
        .size()
        .saturating_sub(before)
        .saturating_sub(layout.niche_size());
    Room { before, after }
}

fn room_in(fields: &[Field], start: Start, bias: Bias) -> Room {
    let mut extent = Extent::of(if start == Start::AfterTag { 1 } else { 0 });
    let (mut most_spare, mut before, mut end) = (0u64, 0u64, 0u64);
    for field in fields {
        let (layout, spare) = (field.layout, field.layout.niche_count());
        let offset = extent.add(layout.size(), layout.align());
        if spare > most_spare || (spare > 0 && spare == most_spare && bias == Bias::Back) {
            most_spare = spare;
            before = offset.saturating_add(layout.niche_offset());
            end = before.saturating_add(layout.niche_size());
        }
    }

    let after = extent.size().saturating_sub(end);
    Room { before, after }
}
