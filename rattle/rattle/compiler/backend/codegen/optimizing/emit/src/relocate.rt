// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Puts the pool after the code, and fills in or lists each reference.

ghost { from Rattle.o3_bytes.specs.Internal use HasRegister };
ghost { use Rattle.o3_bytes.specs.Lines as spec };
ghost { from Rattle.o3_bytes.specs.Lines use pool_byte };
ghost { from Rattle.o3_bytes.specs.Relocated use Relocated };
ghost { from Rattle.o3_emit.specs.Internal use IsEncoded, line_of, referent_of };
ghost { from Rattle.o3_emit.specs.TheConstants use relocate-POOL_HEADER as POOL_HEADER };
ghost { from Rattle.object.specs.Code use AreInside };
ghost { from RattleLemmas.Lists use get_or_zero as slice_index };
ghost { from RattleLemmas.Options use MatchOption };
ghost { from RattleLemmas.Results use IfOk };
ghost { from native.List use length as vec_len };
ghost { from std.List use map };
ghost { from std.Option use none, some };

use crate::Declined;
use crate::encode::Encoded;
use crate::line::{Line, Referent};
use object::{Code, Field, Relocation, Symbol};

/// The code takes the pool's address to be this far before its first constant.
const POOL_HEADER: u32 = 16;

pub fn relocate(lines: &[Line], encoded: Encoded, pool: &[u64]) -> Result<Code, Declined>
    requires { IsEncoded lines.now encoded.bytes encoded.ends }
    ensures relocated { IfOk result λ code. Relocated (map line_of lines.now) pool.now code }
    ensures has_bytes { IfOk result λ code. 0 < length code.bytes }
{
    let Encoded { mut bytes, ends } = encoded;
    let pool_start = append_pool(&mut bytes, pool);
    let mut relocations = Vec::new();

    for position in 0..lines.len() {
        let line = lines[position];
        let Some(referent) = waits_for(line) else {
            continue;
        };
        let end = ends[position];
        match referent {
            Referent::Symbol(symbol) => {
                let field = field_of(line);
                relocations.push(Relocation::new(end - field.width(), field, symbol));
            }
            Referent::Pool => {
                if pool.is_empty() {
                    return Err(Declined::Assemble);
                }
                let target = (pool_start - POOL_HEADER) as u64;
                Relocation::new(end - 4, Field::Near, ()).apply(&mut bytes, 0, target);
            }
        }
    }
    Ok(finish(&bytes, relocations))
}

fn finish(bytes: &[u8], relocations: Vec<Relocation<Symbol>>) -> Code
    requires { AreInside relocations (length bytes.now) }
    ensures value { result ≡ record { bytes = bytes.now; relocations = relocations } }
    ensures are_bytes { (i : ℕ) → slice_index bytes.now i < 256 }
{
    Code::new(bytes.to_vec(), relocations)
}

fn waits_for(line: Line) -> Option<Referent>
    ensures {
        MatchOption result
          (spec.referent_of (line_of line) ≡ none)
          λ it. spec.referent_of (line_of line) ≡ some (referent_of it)
    }
{
    match line {
        Line::Item(_) => None,
        Line::CallTo(it) | Line::JumpTo(it) | Line::BranchTo(_, it) | Line::AddressOf(_, it) =>
            Some(it),
    }
}

fn field_of(line: Line) -> Field
    requires { HasRegister (line_of line) }
    ensures { result ≡ spec.field_of (line_of line) }
{
    match line {
        Line::AddressOf(register, _) => Field::Address(register.n as u8),
        _ => Field::Near,
    }
}

/// Gives where it starts.
fn append_pool(bytes: &mut Vec<u8>, pool: &[u64]) -> u32
    requires { (0 < vec_len bytes.old) × vec_len bytes.old + 15 < 2 ^ 31 }
    ensures follows { vec_len bytes.old ≤ result }
    ensures is_small { result < 2 ^ 31 }
    ensures has_header { 0 < length pool.now → POOL_HEADER ≤ result }
    ensures is_last { vec_len bytes.new ≡ result + 8 * length pool.now }
    ensures keeps {
        (i : ℕ)
        → i < vec_len bytes.old
        → slice_index bytes.new i ≡ slice_index bytes.old i
    }
    ensures has_pool {
        (i : ℕ)
        → i < 8 * length pool.now
        → slice_index bytes.new (result + i) ≡ pool_byte pool.now i
    }
{
    if pool.is_empty() {
        return bytes.len() as u32;
    }

    let start = (bytes.len() + 15) / 16 * 16;
    bytes.resize(start, 0xCC);
    for constant in pool {
        bytes.extend_from_slice(&constant.to_le_bytes());
    }
    start as u32
}
