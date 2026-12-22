// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two shapes tie if they are equal balls, or overlapping blocks that are flush on some side.

use optics::{Color, Point, Shape, Thing};

ghost { use Rattle.ordinary.specs.Flaws as spec };

#[derive(Clone, Copy)]
pub(crate) enum Axis {
    X,
    Y,
    Z,
}

impl Axis {
    fn of(self, point: Point) -> i16
        ensures { result ≡ spec.coordinate self point }
    {
        match self {
            Axis::X => point.x,
            Axis::Y => point.y,
            Axis::Z => point.z
        }
    }

    /// Where a shape starts and ends. A ball counts as one cell at its center.
    pub(crate) fn span(self, shape: Shape) -> (i32, i32)
        ensures { result ≡ spec.span self shape }
    {
        match shape {
            Shape::Ball { center, .. } => (self.of(center) as i32, self.of(center) as i32 + 1),
            Shape::Block { low, high } => (self.of(low) as i32, self.of(high) as i32),
        }
    }

    fn overlap(self, a: Shape, b: Shape) -> bool
        ensures { (result ≡ true) ↔ spec.Overlap (spec.span self a) (spec.span self b) }
    {
        let (a, b) = (self.span(a), self.span(b));
        a.0.max(b.0) < a.1.min(b.1)
    }
}

pub(crate) fn overlap(a: Shape, b: Shape) -> bool
    ensures { (result ≡ true) ↔ spec.ShareACell a b }
{
    Axis::X.overlap(a, b) && Axis::Y.overlap(a, b) && Axis::Z.overlap(a, b)
}

fn are_flush(a: Shape, b: Shape) -> bool
    ensures { spec.AreFlush a b → result ≡ true }
{
    match (a, b) {
        (Shape::Ball { radius: r, .. }, Shape::Ball { radius: s, .. }) => r == s,
        (Shape::Block { low: p, high: q }, Shape::Block { low: r, high: s }) => {
            p.x == r.x || p.y == r.y || p.z == r.z || q.x == s.x || q.y == s.y || q.z == s.z
        }
        _ => false,
    }
}

fn same(a: Color, b: Color) -> bool
    ensures { result ≡ true → spec.Same a b }
{
    a.red == b.red && a.green == b.green && a.blue == b.blue
}

pub(crate) fn fight(a: Thing, b: Thing) -> bool
    ensures { result ≡ false → ¬ spec.Fight a b }
{
    overlap(a.shape, b.shape)
        && are_flush(a.shape, b.shape)
        && !(same(a.color, b.color) && a.gloss == b.gloss && same(a.glow, b.glow))
}
