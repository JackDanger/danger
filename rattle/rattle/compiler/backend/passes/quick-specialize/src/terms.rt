// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types, witnesses and instances, each stored once. Equal closed terms have the same id.

ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Ids use
    AreBelow, AreBelowIfSome, ArePlaced, AreStored, HasScalarsFirst, IsLoaded, ListVariants, free
};
ghost {
  from Rattle.specializer.specs.Internal.Terms.Meaning use
    is_reduced, is_type, is_value, is_wrapper, names_item, scalars
};
ghost { from Rattle.std_lemmas.specs.Maps use get };
ghost { from RattleLemmas.Options use MatchOption };
ghost { from native.Bool use eqb as nat_eq };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.Option use some };

pub(crate) mod closed;
pub(crate) mod constants;
mod effort;
pub(crate) mod evaluate;
pub(crate) mod fields;
mod intern;
mod make;
pub(crate) mod output;
pub(crate) mod own;
mod recipes;
mod slots;

use crate::table::{EMPTY, NONE, Span, Table};
use base::ItemId;
pub use effort::Effort;
use effort::{Meter, NO_EFFORT};
pub use fields::Bound;
pub(crate) use intern::find_plain;
pub use intern::mix;
use layout::{Concrete, Layouts};
use mir::{Format, IntTy, Ty};
use slots::Slots;
use std::collections::HashMap;

pub type TermId = u32;

/// An index into `items`.
pub type Item = u32;

/// These are the first terms.
const SCALARS: [Ty; 20] = [
    Ty::Unit,
    Ty::Bool,
    Ty::Usize,
    Ty::Isize,
    Ty::RawPointer,
    Ty::NonNull,
    Ty::Int(IntTy::U8),
    Ty::Int(IntTy::I8),
    Ty::Int(IntTy::U16),
    Ty::Int(IntTy::I16),
    Ty::Int(IntTy::U32),
    Ty::Int(IntTy::I32),
    Ty::Int(IntTy::U64),
    Ty::Int(IntTy::I64),
    Ty::Int(IntTy::U128),
    Ty::Int(IntTy::I128),
    Ty::Float(Format::Binary32),
    Ty::Float(Format::Binary64),
    Ty::MaybeNan(Format::Binary32),
    Ty::MaybeNan(Format::Binary64),
];

pub const UNIT: TermId = 0;

pub const BOOL: TermId = 1;

pub const USIZE: TermId = 2;

pub const POINTER: TermId = 4;

pub const NON_NULL: TermId = 5;

pub const BYTE: TermId = 6;

pub const TAG: TermId = 10;

pub const SCALAR_COUNT: u32 = 20;

/// An array of nothing. It has no value, and stands for a term that an item names and lacks.
pub const NOTHING: TermId = SCALAR_COUNT;

/// How many terms there is room for at first.
const ROOM: usize = 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Scalar,
    /// Its payload and its one argument are the number's halves.
    Const,
    MaybeUninit,
    Array,
    Simd,
    Named,
    Impl,
    /// With its generic arguments, this is an *instance*.
    Function,
    /// A copy of an instance, whose other arguments are the targets of its calls.
    Partial,
    /// Likewise where those are in a cycle. Its second argument is the purchase.
    Private,
    /// The shared code for an instance.
    Shared,

    // Evaluating removes these.
    Parameter,
    Part,
    Method,
    Apply,
}

#[derive(Clone, Copy)]
pub struct Node {
    /// It is the same on every thread and in every crate.
    pub hash: u64,
    pub arguments: Span,
    /// An item, or an index.
    pub payload: u32,
    /// A part's or a method's value, or an instance's number.
    pub memo: u32,
    /// Its value in the environment that is made of the arguments of `stamp`.
    value: TermId,
    stamp: TermId,
    value_effort: Effort,
    memo_effort: Effort,
    pub kind: Kind,
    /// Whether evaluating may change it.
    pub is_open: bool,
    pub depth: u16,
}

/// A declaration's terms, with its parameters left open.
#[derive(Clone, Copy)]
pub(crate) struct Recipe {
    parameter_count: u32,
    /// An impl's parts, or the spans of a type's variants.
    first: Span,
    /// An impl's methods, or all of a type's fields.
    second: Span,
    is_type: bool,
    /// A type that asks nothing of its layout.
    is_plain: bool,
}

#[derive(Drop)]
pub struct Terms<'a> {
    pub(crate) nodes: Table<Node>,
    pub(crate) arguments: Table<TermId>,
    /// A hash table of the nodes, with open addressing.
    slots: Slots,
    /// The arguments of the terms that are being built.
    pending: Table<TermId>,
    meter: Meter,

    pub(crate) items: Table<ItemId>,
    item_numbers: HashMap<ItemId, Item>,
    recipes: Table<Option<Recipe>>,
    variants: Table<Span>,
    /// The terms of the item that is being read.
    own: Table<TermId>,
    aside: Table<TermId>,

    shapes: fields::Shapes,
    layouts: Layouts<'a>,
    /// What each term is called in `layouts`, if it is there.
    handles: Table<Option<Concrete>>,
    /// Those of one term's arguments.
    gathered: Table<Concrete>,
    pub(crate) noted: fields::Noted<'a>,

    output: output::Output,
    laid: fields::Found,

    ghost counted: { (20 < length nodes) × (length nodes < 2 ^ 32 - 1) },
    ghost placed: { ArePlaced arguments items nodes },
    ghost scalars_first: { HasScalarsFirst nodes },
    ghost are_terms: { AreBelow arguments (length nodes) },
    ghost has_slots: { 0 < free slots },
    ghost slotted: { IsLoaded slots (length nodes) },
    ghost numbered: {
        (id item : ℕ) → get nat_eq item_numbers id ≡ Some item → item < length items
    },
    ghost has_recipes: { length recipes ≡ length items },
    ghost stored: { AreStored arguments variants recipes },
    ghost owns_terms: { AreBelow own (length nodes) },
    ghost keeps_terms: { AreBelow aside (length nodes) },
    ghost shaped: { ListVariants variants shapes.all },
    ghost has_shapes: { AreBelowIfSome shapes.numbers (length shapes.all) },
    ghost noted_written: { AreBelow output.written (length output.indices) },
}

/// The parameters stand for the arguments of this term.
#[derive(Clone, Copy)]
pub struct Environment {
    stamp: TermId,
}

pub const CLOSED: Environment = Environment { stamp: UNIT };

#[inline]
#[total]
pub fn scalar(term: TermId) -> Option<Ty>
    ensures { MatchOption result (20 ≤ term) λ ty. get_elem__ scalars term ≡ some (ty_of ty) }
{
    if term < SCALAR_COUNT {
        Some(SCALARS[term as usize])
    } else {
        None
    }
}

#[total]
pub(crate) fn scalar_at(term: TermId) -> Ty
    requires { term < 20 }
    ensures { get_elem__ scalars term ≡ some (ty_of result) }
{
    SCALARS[term as usize]
}

impl Kind {
    #[inline]
    #[total]
    pub fn is_type(self) -> bool
        ensures { result ≡ is_type self }
    {
        matches!(
            self,
            Kind::Scalar | Kind::MaybeUninit | Kind::Array | Kind::Simd | Kind::Named
        )
    }

    #[inline]
    #[total]
    fn is_value(self) -> bool
        ensures { result ≡ is_value self }
    {
        match self {
            Kind::Const | Kind::Impl => true,
            _ => self.is_type(),
        }
    }

    #[inline]
    #[total]
    fn is_reduced(self) -> bool
        ensures { result ≡ is_reduced self }
    {
        matches!(self, Kind::Part | Kind::Method | Kind::Apply)
    }

    #[inline]
    #[total]
    pub(crate) fn is_wrapper(self) -> bool
        ensures { result ≡ is_wrapper self }
    {
        matches!(self, Kind::Partial | Kind::Private | Kind::Shared)
    }

    #[inline]
    #[total]
    fn names_item(self) -> bool
        ensures { result ≡ names_item self }
    {
        matches!(self, Kind::Named | Kind::Impl | Kind::Function)
    }
}
