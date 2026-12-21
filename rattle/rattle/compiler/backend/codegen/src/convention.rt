// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a generic function's arguments and result are passed, in a form that can be saved.

ghost {
  from Rattle.codegen.specs.Internal.Index use
    AreRecorded, AssumesMore, IsDeclared, IsKnownTo, Records, byte_for, bytes_for, count_for,
    signature_in, signature_of
};
ghost { from Rattle.x64_backend.specs.Meaning use signature_from };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::Named;
use base::{ItemId, Name};
use layout::Layouts;
use mir::{Function, PackedFunction};
use std::marker::Model;
use x64_backend::{Passing, Signature, Signatures};

/// Two bytes for the result, and then two for each parameter.
#[derive(Drop)]
pub(crate) struct Convention {
    bytes: Vec<u8>,
}

impl Model for Convention {
    ghost Value = { List ℕ };

    ghost Convention = {
        λ bytes. bytes
    };
}

impl Convention {
    #[total]
    pub(crate) fn new(bytes: Vec<u8>) -> Self
        ensures { result ≡ bytes }
    {
        Convention { bytes }
    }

    #[never_panics]
    pub(crate) fn of(signature: &Signature) -> Self
        ensures { signature_in result ≡ signature_from signature.now }
    {
        Convention::new(to_bytes(signature.result(), signature.parameters()))
    }

    #[total]
    pub(crate) fn as_bytes(&self) -> &[u8]
        ensures { result.now ≡ self.now }
    {
        &self.bytes
    }

    #[total]
    pub(crate) fn is_same(&self, other: &Self) -> bool
        ensures { IsTrue result → self.now ≡ other.now }
    {
        self.bytes == other.bytes
    }
}

#[never_panics]
fn to_bytes(first: Passing, rest: &[Passing]) -> Vec<u8>
    ensures { result ≡ bytes_for (first ∷ rest.now) }
{
    let mut bytes = Vec::new();
    push(&first, &mut bytes);
    for passing in rest {
        push(passing, &mut bytes);
    }
    bytes
}

#[never_panics]
fn push(passing: &Passing, out: &mut Vec<u8>)
    ensures { out.new ≡ out.old ++ [ byte_for passing.now, count_for passing.now ] }
{
    out.push(to_byte(*passing));
    out.push(count_of(*passing));
}

#[total]
fn count_of(passing: Passing) -> u8
    ensures { result ≡ count_for passing }
{
    match passing {
        Passing::ManyWords(count) => count,
        _ => 0,
    }
}

#[never_panics]
fn to_byte(passing: Passing) -> u8
    ensures { result ≡ byte_for passing }
{
    match passing {
        Passing::Nothing => 0,
        Passing::Word => 1,
        Passing::TwoWords => 2,
        Passing::Float => 3,
        Passing::Address => 4,
        Passing::ManyWords(_) => 5,
    }
}

#[never_panics]
pub(crate) fn signature(function: &Function<'_>, layouts: &Layouts<'_>) -> Signature
    ensures { signature_from result ≡ signature_of function.now layouts.now }
{
    Signature::new(function.parameters.clone(), function.result, layouts)
}

/// Records a generic function's own convention, for its callers' to be compared with.
#[never_panics]
pub(crate) fn record_own(
    named: &Named<PackedFunction>,
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    conventions: &mut Vec<Named<Convention>>,
)
    ensures keeps { AssumesMore IsKnownTo conventions.old conventions.new }
    ensures declares { IsDeclared conventions.new named.now.id function.now layouts.now }
    ensures longer { length conventions.old ≤ length conventions.new }
{
    if function.generics.parameter_count == 0 {
        return;
    }
    add_convention(
        named.id(),
        named.name(),
        &signature(function, layouts),
        conventions,
    );
}

/// A generic function that a piece calls.
#[derive(Clone, Copy)]
pub(crate) struct Callee<'a> {
    pub(crate) id: ItemId,
    pub(crate) name: &'a Name,
    pub(crate) signature: &'a Signature,
}

#[never_panics]
pub(crate) fn record_callees<'a>(
    callees: &[Callee<'a>],
    conventions: &mut Vec<Named<Convention>>,
) -> Signatures<'a>
    ensures recorded { AreRecorded conventions.new result }
    ensures counted { length callees.now ≤ length conventions.new }
{
    let mut signatures = Signatures::new();
    for callee in callees {
        add_convention(callee.id, callee.name, callee.signature, conventions);
        signatures.insert(callee.id, callee.signature);
    }
    signatures
}

#[never_panics]
fn add_convention(
    id: ItemId,
    name: &Name,
    signature: &Signature,
    conventions: &mut Vec<Named<Convention>>,
)
    ensures keeps { AssumesMore IsKnownTo conventions.old conventions.new }
    ensures records { Records conventions.new id (signature_from signature.now) }
    ensures longer { length conventions.old < length conventions.new }
{
    let entry = Named::new(id, name.clone(), Convention::of(signature));
    conventions.push(entry);
}
