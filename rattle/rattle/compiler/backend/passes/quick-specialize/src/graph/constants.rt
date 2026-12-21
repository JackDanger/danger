// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives the reader of a trait's constant its code at a known impl, which returns the value.

ghost { from Rattle.specializer.specs.Internal.Core use core_of };
ghost { from Rattle.specializer.specs.Internal.Ready use ServesOpen };
ghost { from Rattle.specializer.specs.Internal.Results use IsPlainRecord };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Fixing use
    AddsCode, CanFix, CanSettle, Fetches, Fixes, IsHeldFor, IsToDecode, Makes, OnlyReads, Settles,
    WritesReturn
};
ghost { from RattleLemmas.Options use IfSome };

use super::{Graph, Read, RecordId, template_of};
use crate::Specializer;
use crate::code::{CONSTANT, Code, NO_CODE, Op, Store, instruction};
use crate::lender::Lender;
use crate::table::Span;
use crate::terms::constants::{self, Held, Wanted};
use crate::terms::{TermId, Terms, own};
use mir::{Body, Declaration, Function, Ty};
use mir_library::{Reader, as_reader};
use static_loads::scalar_in;

#[derive(Clone, Copy)]
pub(crate) struct Settled {
    pub is_usable: bool,
    pub is_fixed: bool,
    pub code: u32,
}

#[derive(Clone, Copy)]
pub(crate) struct Value {
    pub ty: Ty,
    pub bits: u64,
}

/// A reader is decoded without its body.
#[never_panics]
pub(super) fn to_decode<'a>(
    written: Function<'a>,
    plain: Function<'a>,
) -> (Function<'a>, Option<Reader>)
    ensures { IsToDecode written plain result.0 result.1 }
{
    match as_reader(&written) {
        Some(reader) if written.generics.parameter_count != 0 => {
            let body = Body::empty();
            (Function { body, ..written }, Some(reader))
        }
        _ => (plain, None),
    }
}

/// A reader whose constant isn't a scalar of up to 64 bits stays shared.
#[never_panics]
pub(super) fn settle<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &Lender<'_, 's, '_>,
    id: RecordId,
    has_values: bool,
    values: Span,
) -> Settled
where
    l >= 1,
    logic l
    requires serves { (id < length s.old.graph.records) × ServesOpen lender.now (core_of s.old) }
    requires can { CanSettle lender.now (core_of s.old) id has_values values }
    ensures goes {
        Makes lender.now
          (core_of s.old)
          (core_of s.new)
          (λ program. has_values ≡ true → CanFix (core_of s.old) program id values)
          (Settles (core_of s.old) (core_of s.new) id has_values result)
    }
    ensures same {
        (s.new.graph.records ≡ s.old.graph.records)
        × (s.new.graph.edges ≡ s.old.graph.edges)
        × (s.new.ledger ≡ s.old.ledger)
    }
    ensures plain { IsPlainRecord (core_of s.old) id → result.is_usable ≡ has_values }
{
    let unchanged = Settled {
        is_usable: has_values,
        is_fixed: false,
        code: s.graph.records.item(id).code,
    };
    if !has_values {
        return unchanged;
    }
    let Some(reader) = template_of(&s.b.terms, &s.graph, id).reader else {
        return unchanged;
    };
    match fix(s, lender, id, reader, values) {
        Some(code) => Settled {
            is_usable: true,
            is_fixed: true,
            code,
        },
        None => Settled {
            is_usable: false,
            ..unchanged
        },
    }
}

#[never_panics]
fn fix<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &Lender<'_, 's, '_>,
    id: RecordId,
    reader: Reader,
    _values: Span,
) -> Option<u32>
where
    l >= 1,
    logic l
    requires serves { (id < length s.old.graph.records) × ServesOpen lender.now (core_of s.old) }
    requires can { CanSettle lender.now (core_of s.old) id true _values }
    ensures goes {
        Makes lender.now
          (core_of s.old)
          (core_of s.new)
          (λ program.
            CanFix (core_of s.old) program id _values × OnlyReads (core_of s.old) id reader)
          (Fixes (core_of s.old) (core_of s.new) id result)
    }
    ensures same {
        (s.new.graph.records ≡ s.old.graph.records)
        × (s.new.graph.edges ≡ s.old.graph.edges)
        × (s.new.ledger ≡ s.old.ledger)
    }
{
    let named = template_of(&s.b.terms, &s.graph, id).code;
    let instance = s.graph.records.item(id).instance;
    let held = held_for(&s.b.terms, instance, reader)?;
    let value = fetch(&mut s.graph, lender, held)?;
    let ty = own::own_type(&s.b.terms, value.ty);
    if !constants::is_scalar_at(&s.b.terms, instance, reader.ty, ty)
        || !constants::is_scalar_at(&s.b.terms, instance, reader.result, ty)
    {
        return None;
    }
    let code = write_return(&mut s.b.store, ty, value.bits)?;
    Some(add_code(&mut s.graph, code, named))
}

#[never_panics]
fn held_for(terms: &Terms<'_>, instance: TermId, reader: Reader) -> Option<Held>
    requires { instance < length terms.now.nodes }
    ensures { IfSome result (IsHeldFor terms.now instance reader) }
{
    let wanted = Wanted {
        witness: constants::argument(terms, instance, reader.witness)?,
        trait_id: reader.trait_id,
        index: reader.index,
    };
    constants::find(terms, wanted)
}

#[never_panics]
fn fetch<'s>(g: &mut Graph<'s>, lender: &Lender<'_, 's, '_>, held: Held) -> Option<Value>
    ensures fetches { Fetches g.old g.new held result }
    ensures same {
        (g.new.records ≡ g.old.records)
        × (g.new.edges ≡ g.old.edges)
        × (g.new.templates ≡ g.old.templates)
        × (g.new.codes ≡ g.old.codes)
    }
{
    let id = match held {
        Held::Number(bits) => {
            let ty = Ty::Usize;
            return Some(Value { ty, bits });
        }
        Held::Static(id) => id,
    };
    let item = lender.declaration(id)?.declaration;
    let Declaration::Static(declared) = item.get() else {
        return None;
    };
    let scalar = scalar_in(&declared)?;
    if declared.id.to_bits() != id.to_bits() || scalar.bits > u64::MAX as u128 {
        return None;
    }
    g.read.push((id, Read::Static(item)));
    Some(Value {
        ty: scalar.ty,
        bits: scalar.bits as u64,
    })
}

/// `None` if there is no room for the constant.
#[never_panics]
fn write_return(store: &mut Store<'_>, ty: TermId, bits: u64) -> Option<Code>
    requires { 0 < ty }
    ensures { WritesReturn store.old store.new ty bits result }
{
    if store.constants.len() >= CONSTANT {
        return None;
    }
    let value = store.constant(ty, bits);
    let start = store
        .instructions
        .push(instruction(Op::Return, 0, value, 0, 0));
    Some(Code {
        instructions: Span { start, len: 1 },
        result: ty,
        size: 1,
        ..NO_CODE
    })
}

/// It has the name of the code at `named`.
#[never_panics]
fn add_code(g: &mut Graph<'_>, code: Code, named: u32) -> u32
    requires { named < length g.old.codes }
    ensures adds { AddsCode g.old g.new code result }
    ensures same { (g.new.records ≡ g.old.records) × (g.new.edges ≡ g.old.edges) }
{
    let name = g.names.item(named);
    g.names.push(name);
    g.codes.push(code)
}
