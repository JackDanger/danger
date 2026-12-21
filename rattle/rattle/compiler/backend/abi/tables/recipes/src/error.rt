// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why an item has no recipe, or a function's table has no place for a call.

#[derive(Clone, Copy, Debug)]
pub enum Error {
    /// The item has more than `MAX_TERMS` generic parameters and terms.
    TooManyTerms,
    /// A function has more than `MAX_TERMS` slots.
    TooManySites,
    /// The recipe is over `MAX_OFFSET` bytes, a number in it doesn't fit in a unit, or scopes nest
    /// deeper than `MAX_NESTED_OPENINGS`.
    TooLarge,
    /// A type has more than `MAX_VARIANTS` variants, or `MAX_FIELDS` fields.
    TooManyMembers,
    /// A type with no parameters is too large, or nests too deeply.
    NoLayout,
    /// The item names a term that it lacks, or a term uses a later one.
    TermOutOfScope,
    /// A generic call or a method takes a table as a generic argument.
    TableArgument,
    /// One of this crate's own checks failed, which is a bug here or in a backend.
    Inconsistent,
    /// A type's tag, discriminants or alignment aren't supported.
    UnsupportedRepr,
    /// Only a struct of one integer has a range of valid values.
    MisplacedRange,
    /// A variant's order doesn't have each field once.
    BadOrder,
    /// Two variants have the same discriminant.
    RepeatedDiscriminant,
}
