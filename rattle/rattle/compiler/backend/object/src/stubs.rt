// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code after a function's end, through which its references reach any address.

ghost { from Rattle.object.specs.Code use little_endian, width };
ghost { use Rattle.object.specs.Stubs as spec };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::{Code, Field, Relocation, Symbol, has_near};
use limits::MAX_OFFSET;

const RAX: u8 = 0;

const RSP: u8 = 4;

const LARGEST_STUB: usize = 32;

impl Code {
    /// Gives each near relocation a stub. Code stays as it is if the stubs would make it too long,
    /// if it loads an address into `rsp`, or if its relocations overlap or are out of order.
    pub fn with_stubs(&self) -> Code
        ensures { result ≡ spec.with_stubs self.now }
    {
        if takes_stubs(self) {
            extended(self)
        } else {
            self.clone()
        }
    }
}

fn takes_stubs(code: &Code) -> bool
    ensures { result ≡ spec.takes_stubs code.now }
{
    let (size, relocations) = (code.bytes().len(), code.relocations());
    let most = size as u128 + LARGEST_STUB as u128 * relocations.len() as u128;

    has_near(relocations) && most <= MAX_OFFSET as u128 && suit_stubs(relocations, size as u64)
}

fn suit_stubs(relocations: &[Relocation<Symbol>], size: u64) -> bool
    ensures { result ≡ spec.suit_stubs 0 relocations.now size }
{
    let mut from = 0;
    for relocation in relocations {
        if from > relocation.offset() as u64 || !suits_stub(relocation.field()) {
            return false;
        }
        from = relocation.end();
    }
    from <= size
}

fn suits_stub(field: Field) -> bool
    ensures { result ≡ spec.suits_stub field }
{
    match field {
        Field::Address(r) => r < 16 && r != RSP,
        _ => true,
    }
}

fn extended(code: &Code) -> Code
    requires { IsTrue (spec.takes_stubs code.now) }
    ensures { result ≡ spec.extended code.now }
{
    let count = code.relocations().len();
    let mut bytes = Vec::with_capacity(code.bytes().len() + LARGEST_STUB * count);
    let mut to_stubs = Vec::with_capacity(3 * count);
    let mut in_stubs = Vec::with_capacity(2 * count);

    bytes.extend_from_slice(code.bytes());
    for relocation in code.relocations() {
        let start = bytes.len() as u32;
        to_stubs.push(to_stub(start, relocation));
        push_parts(&mut in_stubs, start, relocation);
        push_stub(&mut bytes, start, relocation);
    }

    to_stubs.append(&mut in_stubs);
    Code::new(bytes, to_stubs)
}

fn to_stub(start: u32, relocation: &Relocation<Symbol>) -> Relocation<Symbol>
    requires { relocation.now.offset + width relocation.now.field ≤ start }
    ensures { result ≡ spec.to_stub start relocation.now }
{
    let offset = relocation.offset();
    let field = match relocation.field() {
        Field::Near => Field::NearOrStub(start - (offset + 4)),
        Field::Address(_) => Field::AddressOrStub(start - (offset + 5)),
        other => other,
    };
    Relocation::new(offset, field, relocation.target())
}

fn push_parts(out: &mut Vec<Relocation<Symbol>>, start: u32, relocation: &Relocation<Symbol>)
    requires { start < 2 ^ 31 }
    ensures { out.new ≡ out.old ++ spec.in_stub start relocation.now }
{
    if relocation.is_near() {
        let target = relocation.target();
        out.push(Relocation::new(start + 3, Field::FarLow, target));
        out.push(Relocation::new(start + 17, Field::FarHigh, target));
    }
}

fn push_stub(out: &mut Vec<u8>, start: u32, relocation: &Relocation<Symbol>)
    requires { IsTrue (spec.suits_stub relocation.now.field) }
    ensures {
        out.new ≡ out.old
          ++ spec.stub relocation.now.field 0 0 (spec.way_back start relocation.now.offset)
    }
{
    match relocation.field() {
        Field::Near => {
            push_far_load(out, RAX);
            out.extend_from_slice(&[0xFF, 0xE0]);
        }
        Field::Address(r) => {
            push_far_load(out, r);
            out.push(0xE9);
            push_four(out, way_back(start, relocation.offset()));
        }
        _ => {}
    }
}

fn way_back(stub: u32, place: u32) -> u32
    ensures { result ≡ spec.way_back stub place }
{
    place.wrapping_add(7).wrapping_sub(stub.wrapping_add(32))
}

fn push_far_load(out: &mut Vec<u8>, r: u8)
    requires { r < 16 }
    ensures { out.new ≡ out.old ++ spec.far_load r 0 0 }
{
    let (high, low) = (r / 8, r % 8);

    out.extend_from_slice(&[0x48 + high * 4, 0x8D, low * 8 + 5]);
    push_four(out, 0);
    push_rotation(out, r, 31);
    out.extend_from_slice(&[0x48 + high * 6, 0x8D, low * 8 + 4, low * 8 + 5]);
    push_four(out, 0);
    push_rotation(out, r, 33);
}

fn push_rotation(out: &mut Vec<u8>, r: u8, count: u8)
    requires { r < 16 }
    ensures { out.new ≡ out.old ++ spec.rotation r count }
{
    out.extend_from_slice(&[
        0xC4,
        0xE3 - r / 8 * 0xA0,
        0xFB,
        0xF0,
        0xC0 + r % 8 * 9,
        count,
    ]);
}

fn push_four(out: &mut Vec<u8>, word: u32)
    ensures { out.new ≡ out.old ++ little_endian 4 word }
{
    out.extend_from_slice(&word.to_le_bytes());
}
