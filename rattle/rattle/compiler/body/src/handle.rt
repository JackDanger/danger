// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Handles into a function's tables.

use base::Span;
use base::checked::to_u32;

/// A parameter, a `let` or a temporary. They are numbered from zero, with the parameters first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Variable(pub(crate) u32);

impl Variable {
    pub fn from_index(index: u32) -> Self
        ensures { result.field-0 ≡ index }
    {
        Variable(index)
    }

    pub fn index(self) -> u32
        ensures { result ≡ self.field-0 }
    {
        self.0
    }
}

/// A statement's number, counting in the order that they are written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Point(pub(crate) u32);

impl Point {
    pub fn from_index(index: u32) -> Self
        ensures { result.field-0 ≡ index }
    {
        Point(index)
    }

    pub fn index(self) -> u32
        ensures { result ≡ self.field-0 }
    {
        self.0
    }
}

/// A sequence of statements, with all that they contain.
#[derive(Clone, Copy, Debug)]
pub struct Body(pub(crate) Extent);

impl Body {
    pub fn start(self) -> Point
        ensures { result.field-0 ≡ self.field-0.start }
    {
        Point(self.0.start)
    }

    pub(crate) fn rest_from(self, start: Point) -> Body
        ensures { (result.field-0.start ≡ start.field-0) × (result.field-0.end ≡ self.field-0.end) }
    {
        Body(Extent {
            start: start.0,
            end: self.0.end,
        })
    }

    /// The point after its last statement.
    pub fn end(self) -> Point
        ensures { result.field-0 ≡ self.field-0.end }
    {
        Point(self.0.end)
    }

    pub fn is_empty(self) -> bool {
        self.0.start == self.0.end
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Arms(pub(crate) Extent);

#[derive(Clone, Copy, Debug)]
pub struct Arm {
    pub(crate) keys: Extent,
    pub(crate) body: Body,
}

impl Arm {
    pub fn body(self) -> Body
        ensures { result ≡ self.body }
    {
        self.body
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Operands(pub(crate) Extent);

#[derive(Clone, Copy, Debug)]
pub struct Variables(pub(crate) Extent);

#[derive(Clone, Copy, Debug)]
pub struct Types(pub(crate) Extent);

/// An item's lifetimes, and its types, consts and witnesses.
#[derive(Clone, Copy, Debug)]
pub struct Arguments {
    pub(crate) lifetimes: Extent,
    pub(crate) terms: Extent,
}

#[derive(Clone, Copy, Debug)]
pub struct CalleeId(pub(crate) u32);

impl CalleeId {
    pub fn from_index(index: u32) -> Self
        ensures { result.field-0 ≡ index }
    {
        CalleeId(index)
    }

    pub fn index(self) -> u32
        ensures { result ≡ self.field-0 }
    {
        self.0
    }
}

/// Where something is written, and its name if it has one. Errors and the names of goals use it.
#[derive(Clone, Copy, Debug)]
pub struct Site {
    pub(crate) span: Span,
    pub(crate) name: Extent,
}

impl Site {
    /// A site with no name. `Writer::named` makes the others.
    pub fn at(span: Span) -> Self {
        Site {
            span,
            name: Extent::EMPTY,
        }
    }

    pub fn span(self) -> Span {
        self.span
    }

    pub fn has_name(self) -> bool {
        self.name.start < self.name.end
    }
}

/// Adjacent entries of a table.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Extent {
    pub(crate) start: u32,
    pub(crate) end: u32,
}

impl Extent {
    pub(crate) const EMPTY: Extent = Extent { start: 0, end: 0 };

    #[inline]
    pub(crate) fn append<T: Copy>(table: &mut Vec<T>, entries: &[T]) -> Extent
        ensures items { table.new ≡ table.old ++ entries.now }
        ensures start { result.start ≡ length table.old }
        ensures end { result.end ≡ length table.new }
    {
        let start = to_u32(table.len());
        for entry in entries {
            table.push(*entry);
        }
        Extent {
            start,
            end: to_u32(table.len()),
        }
    }
}
