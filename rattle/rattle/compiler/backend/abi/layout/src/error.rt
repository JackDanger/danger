// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from RattleLemmas.Results use IfOk, result_ok };

use base::ItemId;

/// Why a term has no known value, or a type no known layout.
///
/// The first three mean that MIR's semantics gives it none. The rest claim nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Such as an index that is out of range, or an argument of the wrong kind.
    Malformed,
    TooDeep,
    TooLarge,
    /// A `repr` has a bad order, alignment or tag, or gives two variants one discriminant.
    BadRepr,
    /// It holds more than `max_held_types` types, or is made from more parts of witnesses than that.
    TooComplex,
    /// It depends on a generic parameter.
    Open,
    /// This type or impl wasn't found.
    Missing(ItemId),
}

/// A type or impl that was needed and wasn't found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Missing(pub ItemId);

/// Forgets every reason but a missing item.
#[inline]
pub(crate) fn unless_missing<T: Copy>(outcome: Result<T, Error>) -> Result<Option<T>, Missing>
    ensures { IfOk result (λ found. found ≡ result_ok outcome) }
{
    match outcome {
        Ok(value) => Ok(Some(value)),
        Err(Error::Missing(id)) => Err(Missing(id)),
        Err(_) => Ok(None),
    }
}
