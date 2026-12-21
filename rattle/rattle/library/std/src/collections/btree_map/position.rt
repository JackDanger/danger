// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The way down to an entry, as one number.

ghost { from Rattle.std.specs.Collections.Nodes.Balance use IsBalanced };
ghost { from Rattle.std.specs.Collections.Nodes use shape_of };

use super::node::Node;
use crate::vec;

const DIGIT_BITS: u32 = 6;

/// The shift of the root's digit. It leaves a spare bit, for a node that is too full.
const TOP: u32 = 57;

const ALL_DIGITS: u64 = 0x7fff_ffff_ffff_ffff;

/// A digit for each level, with the root's first: the index of each child on the way, and then one more than
/// the entry's own index. So positions ascend as keys do. Any number also stands for the gap that follows it.
#[derive(Clone, Copy)]
pub(crate) struct Position(pub(super) u64);

impl Position {
    /// The gap before every entry.
    #[inline]
    pub(super) fn first() -> Position
        ensures { result.field-0 ≡ 0 }
    {
        Position(0)
    }

    /// The gap after every entry.
    #[inline]
    pub(crate) fn last() -> Position
        ensures { result.field-0 ≡ specs.gaps.last }
    {
        Position(ALL_DIGITS)
    }

    #[inline]
    pub(crate) fn is_last(self) -> bool
        ensures { (result ≡ true) ↔ specs.gaps.last ≤ self.field-0 }
    {
        self.0 >= ALL_DIGITS
    }

    /// The gap just before an entry.
    #[inline]
    pub(super) fn before(self) -> Position
        requires { 0 < self.field-0 }
        ensures { result.field-0 + 1 ≡ self.field-0 }
    {
        Position(self.0 - 1)
    }

    /// The inverse of `before`.
    #[inline]
    pub(super) fn after(self) -> Position
        requires { self.field-0 + 1 < 2 ^ 64 }
        ensures { result.field-0 ≡ self.field-0 + 1 }
    {
        Position(self.0 + 1)
    }

    /// Its first digit, and the position that the others make in that child.
    #[inline]
    pub(super) fn split(self) -> (usize, Position)
        ensures digit { result.0 ≡ specs.nodes.first_digit self.field-0 }
        ensures rest { result.1.field-0 ≡ specs.nodes.other_digits self.field-0 }
    {
        (
            (self.0 >> TOP) as usize,
            Position(self.0 << DIGIT_BITS & ALL_DIGITS),
        )
    }

    #[inline]
    pub(super) fn join(digit: usize, rest: Position) -> Position
        ensures { digit ≤ 64 → rest.field-0 < 2 ^ 63 → result.field-0 ≡ digit * 2 ^ 57 + rest.field-0 / 64 }
    {
        Position((digit as u64) << TOP | rest.0 >> DIGIT_BITS)
    }
}

/// The way down to a node.
#[derive(Clone, Copy)]
pub(super) struct Path {
    digits: u64,
    /// The shift of the node's own digit.
    shift: u32,
}

impl Path {
    #[inline]
    pub(super) fn root() -> Path
        ensures digits { result.digits ≡ 0 }
        ensures shift { result.shift ≡ 57 }
    {
        Path {
            digits: 0,
            shift: TOP,
        }
    }

    #[inline]
    pub(super) fn is_longest(self) -> bool
        ensures { result ≡ false → 6 ≤ self.shift }
    {
        self.shift < DIGIT_BITS
    }

    /// The position of the last of the node's first `count` entries.
    #[inline]
    pub(super) fn after(self, count: usize) -> Position
        ensures {
            self.shift ≤ 57 → count < 64 → result.field-0 ≡ specs.nodes.with_digit self.digits self.shift count
        }
    {
        Position(self.digits | (count as u64) << (self.shift & 63))
    }

    /// The gap before the node's tree.
    #[inline]
    pub(super) fn first(self) -> Position
        ensures { result.field-0 ≡ self.digits }
    {
        Position(self.digits)
    }

    /// The gap after it.
    #[inline]
    pub(super) fn last(self) -> Position
        requires { self.shift ≤ 57 × self.digits + 64 * 2 ^ self.shift ≤ 2 ^ 63 }
        ensures { result.field-0 + 1 ≡ self.digits + 64 * 2 ^ self.shift }
    {
        Position(self.digits + (64 << self.shift) - 1)
    }

    /// The node's digit in a gap, which may be past its last child.
    #[inline]
    pub(super) fn digit_of(self, gap: Position) -> u64
        requires { self.shift ≤ 57 × self.digits ≤ gap.field-0 }
        ensures { result ≡ (gap.field-0 - self.digits) / 2 ^ self.shift }
    {
        (gap.0 - self.digits) >> self.shift
    }

    /// How many of the node's `count` entries precede a gap, which may be anywhere in the map.
    #[inline]
    pub(super) fn index_of(self, gap: Position, count: usize) -> usize
        requires { self.shift ≤ 57 }
        ensures { result ≡ specs.gaps.index_in count self.shift (gap.field-0 - self.digits) }
        ensures fits { result ≤ count }
    {
        let digit = gap.0.saturating_sub(self.digits) >> self.shift;
        digit.min(count as u64) as usize
    }

    #[inline]
    pub(super) fn to_child(self, index: usize) -> Path
        requires { 6 ≤ self.shift }
        ensures digits {
            self.shift ≤ 57 → index < 64 → result.digits ≡ specs.nodes.with_digit self.digits self.shift index
        }
        ensures shift { result.shift + 6 ≡ self.shift }
    {
        Path {
            digits: self.after(index).0,
            shift: self.shift - DIGIT_BITS,
        }
    }
}

impl<K, V> Node<K, V> {
    /// A child and its path, given this node's.
    #[inline]
    pub(super) fn child(&self, path: Path, index: usize) -> Option<(&Node<K, V>, Path)>
        ensures some {
            (below : _) → result ≡ Some below
            → (below.1.shift + 6 ≡ path.shift)
              × (specs.vec.get_elem? self.now.below index ≡ Some (shape_of below.0.now))
        }
        ensures none { result ≡ None → length self.now.below ≤ index ⊎ path.shift < 6 }
    {
        if index >= self.children.len() || path.shift < DIGIT_BITS {
            return None;
        }
        Some((vec::at(&self.children, index), path.to_child(index)))
    }

    pub(super) fn first_leaf(&self) -> (&Node<K, V>, Path)
        ensures depth { (height : ℕ) → IsBalanced height (shape_of self.now) → 6 ≤ result.1.shift → height < 9 }
    {
        let (mut node, mut path) = (self, Path::root());
        while let Some(below) = node.child(path, 0) {
            (node, path) = below;
        }
        (node, path)
    }
}
