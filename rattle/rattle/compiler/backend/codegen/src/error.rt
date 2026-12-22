// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why a build can fail.

use base::{ItemId, Name};
use x64_backend::Refusal;

#[derive(Debug, Drop)]
pub enum BuildError {
    /// No crate has this type, impl or generic function.
    Missing(ItemId),
    /// Two items have this id.
    SameId(ItemId),
    /// This static is listed under another id than its own.
    OtherId(Name),
    /// This function uses a type that is too large, or nests too deeply.
    TypeTooLarge(Name),
    /// `main` is missing, or isn't a `fn() -> u8`.
    NoMain,
    /// This static of a library holds a `dyn` or a generic function.
    TableInStatic(Name),
    /// The backend gives no code for this item.
    Refused(Name, Refusal),
    Link(link::Error),
    /// The room for foreign code doesn't fit a signed 32-bit displacement.
    ForeignStackTooLarge,
    /// An input was compiled with other limits.
    OtherLimits,
    /// The `RuntimeConfig` counts another stack reserve than the cache's.
    OtherReserve,

    /// No piece has this item's code.
    NotCompiled(Name),
    /// This item's code was compiled from other MIR.
    OtherMir(Name),
    /// Some code relies on another definition of this type or impl.
    StaleDeclaration(Name),
    /// This function and a caller disagree on how its arguments are passed.
    StaleConvention(Name),
    /// This function has a part of MIR that no backend's proof covers.
    Unproved(Name),
    /// The program needs this item's thunk or recipe, which was left out.
    LeftOut(Name),
    /// The executable has a thread local, or a static with a table, that isn't in the proved MIR.
    UnprovedLocal,
    /// The optimizer read another version of this item.
    StaleRewrite(ItemId),
    /// A recipe leads to this specialized copy, which the link can't vouch for.
    UnusableCopy(ItemId),
}

impl BuildError {
    #[never_panics]
    pub fn refused(name: &Name, refusal: Refusal) -> Self {
        match refusal {
            Refusal::LargeType => BuildError::TypeTooLarge(name.clone()),
            Refusal::Unproved => BuildError::Unproved(name.clone()),
            other => BuildError::Refused(name.clone(), other),
        }
    }
}
