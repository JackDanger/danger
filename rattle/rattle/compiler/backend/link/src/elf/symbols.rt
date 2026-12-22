// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The symbol table, which names each item for debuggers and profilers.

ghost { from Rattle.limits.specs.TheConstants use MAX_NAME_BYTES };
ghost { from Rattle.link.specs.Internal.Layout use IsAt, IsLayoutOf };
ghost { from Rattle.link.specs.Internal.Measure use definitions_in, in_pieces };
ghost { from Rattle.link.specs.Internal.Names use AreJoined, NamesFitAt, names_size };
ghost { use Rattle.link.specs.Link as spec };
ghost { from Rattle.link.specs.Link use footprint, suffix_size };
ghost { from Rattle.link.specs.TheConstants use elf-format-SYMBOL_BYTES as SYMBOL_BYTES };
ghost { from Rattle.object.specs.Object use symbol_of };
ghost { from RattleLemmas.Lists use sum_by };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk, IsOk, OnErr };
ghost { from std.Bool use true };
ghost { from std.List use map };

use super::format::*;
use super::sections;
use crate::layout::{Layout, Placed};
use crate::section::Section;
use crate::{Error, Rope, contents};
use limits::MAX_NAME_BYTES;
use object::{Contents, Definition, Symbol};
use pool::Pool;

/// A guess, which saves growing the list of names from nothing.
const USUAL_NAME_BYTES: usize = 64;

/// The sections `.symtab` and `.strtab`.
#[derive(Drop)]
pub struct SymbolTable {
    pub(super) entries: Rope,
    pub(super) names: Rope,
    ghost fits: { (length entries < 2 ^ 45) × (length names < 2 ^ 32) },
}

impl SymbolTable {
    #[partial]
    pub fn new(layout: &Layout<'_>, pool: &Pool) -> Result<Self, Error>
        requires { IsLayoutOf layout.now (definitions_in layout.now.items) }
        ensures {
            IsOk result ↔ (names_size (definitions_in layout.now.items) < MAX_NAME_BYTES)
        }
    {
        SymbolTable::of_pieces(contents::pieces(layout.items()).as_slice(), layout, pool)
    }

    #[partial]
    fn of_pieces(pieces: &[&[Placed<'_>]], layout: &Layout<'_>, pool: &Pool) -> Result<Self, Error>
        requires laid_out { IsLayoutOf layout.now (in_pieces pieces.now) }
        requires slots { All (λ piece. All (IsAt layout.now) piece.now) pieces.now }
        ensures { IsOk result ↔ (names_size (in_pieces pieces.now) < MAX_NAME_BYTES) }
    {
        let (names, placed) = join_names(names_by_piece(pieces, pool))?;

        // The first entry is the null one.
        let mut entries = Rope::new();
        entries.push(vec![0; SYMBOL_BYTES as usize]);
        entries.append(join_entries(&placed, layout, pool));
        Ok(SymbolTable { entries, names })
    }
}

#[partial]
fn names_by_piece<'a>(pieces: &[&'a [Placed<'a>]], pool: &Pool) -> Vec<(&'a [Placed<'a>], Vec<u8>)>
    ensures pieces { map (λ it. it.0) result ≡ pieces.now }
    ensures sizes {
        All (λ it. length it.1 ≡ names_size (definitions_in it.0.now)) result
    }
{
    pool.map(
        pieces,
        |piece|
            ensures piece { result.0 ≡ piece.now }
            ensures size { length result.1 ≡ names_size (definitions_in result.0.now) }
        { (*piece, names_of(piece)) },
    )
}

/// `.strtab`, which begins with an empty name, and where each piece's names begin in it.
fn join_names<'a>(
    pieces: Vec<(&'a [Placed<'a>], Vec<u8>)>,
) -> Result<(Rope, Vec<(&'a [Placed<'a>], u32)>), Error>
    requires { All (λ it. length it.1 ≡ names_size (definitions_in it.0.now)) pieces }
    ensures ok { IfOk result λ it. AreJoined (map (λ it. it.0) pieces) it.0 it.1 }
    ensures err {
        OnErr result (MAX_NAME_BYTES ≤ names_size (in_pieces (map (λ it. it.0) pieces)))
    }
{
    let mut names = Rope::new();
    names.push(vec![0]);

    let mut placed = Vec::with_capacity(pieces.len());
    for (piece, own_names) in pieces {
        if own_names.len() > MAX_NAME_BYTES as usize - names.len() {
            return Err(Error::NamesTooLong);
        }
        placed.push((piece, names.len() as u32));
        names.push(own_names);
    }
    Ok((names, placed))
}

#[partial]
fn join_entries(placed: &[(&[Placed<'_>], u32)], layout: &Layout<'_>, pool: &Pool) -> Rope
    requires laid_out { IsLayoutOf layout.now (in_pieces (map (λ it. it.0) placed.now)) }
    requires slots { All (λ it. All (IsAt layout.now) it.0.now) placed.now }
    requires named { All (λ it. NamesFitAt it.1 (definitions_in it.0.now)) placed.now }
    ensures { length result ≤ 2 ^ 44 }
{
    Rope::from_chunks(pool.map(
        placed,
        |it: &(&[Placed<'_>], u32)| -> Vec<u8>
            requires slots { All (IsAt layout.now) it.now.0.now }
            requires named { NamesFitAt it.now.1 (definitions_in it.now.0.now) }
            ensures {
                length result
                ≤ 2 * sum_by (λ item. footprint item.contents) (definitions_in it.now.0.now)
            }
        { entries_of(it.0, it.1, layout) },
    ))
}

/// An empty item may have the next one's address, which tools would then misname.
pub fn is_listed(definition: &Definition) -> bool
    ensures { result ≡ spec.is_listed definition.now }
{
    let contents = definition.contents();
    (contents.size() > 0) & is_named(definition.symbol(), contents, name_of(definition))
}

/// Literals and tables are most of the items, and nobody looks them up.
fn is_named(symbol: Symbol, contents: &Contents, name: &[u8]) -> bool
    ensures { result ≡ spec.is_named symbol contents.now name.now }
{
    match (symbol, contents) {
        (Symbol::Recipe(_) | Symbol::Descriptors(_), _) => false,
        (Symbol::Static(_), Contents::Constant(_)) => !is_literal(name),
        _ => true,
    }
}

fn is_literal(name: &[u8]) -> bool
    ensures { result ≡ spec.is_literal name.now (length name.now) }
{
    let mut end = name.len();
    while end > 0 {
        end -= 1;
        if name[end] == b'-' {
            return true;
        }
        if name[end] == b':' {
            return false;
        }
    }
    false
}

fn name_of(definition: &Definition) -> &[u8]
    ensures { result.now ≡ definition.now.declaration.name }
{
    definition.declaration().name().as_str().as_bytes()
}

/// What tells a function's helpers apart from it, since they have its name.
fn suffix_of(definition: &Definition) -> &'static [u8]
    ensures { length result.now ≡ suffix_size (symbol_of definition.now) }
{
    match definition.symbol() {
        Symbol::Thunk(_) => b".thunk",
        Symbol::Shortcut(_) => b".shortcut",
        _ => b"",
    }
}

fn kind_of(definition: &Definition) -> u8 {
    match definition.contents() {
        Contents::Code(_) => STT_FUNC,
        _ => STT_OBJECT,
    }
}

pub fn write_name(out: &mut Vec<u8>, definition: &Definition)
    ensures {
        spec.is_listed definition.now ≡ true
        → length out.new ≡ length out.old + spec.name_size definition.now
    }
{
    out.extend_from_slice(name_of(definition));
    out.extend_from_slice(suffix_of(definition));
    out.push(0);
}

pub fn name_size(definition: &Definition) -> usize
    ensures { spec.is_listed definition.now ≡ true → result ≡ spec.name_size definition.now }
{
    name_of(definition).len() + suffix_of(definition).len() + 1
}

fn names_of(piece: &[Placed<'_>]) -> Vec<u8>
    ensures { length result ≡ names_size (definitions_in piece.now) }
{
    let mut names = Vec::with_capacity(piece.len().saturating_mul(USUAL_NAME_BYTES));
    for item in piece {
        if is_listed(item.definition) {
            write_name(&mut names, item.definition);
        }
    }
    names
}

/// The entries of a piece whose names begin at `name_offset` in `.strtab`.
fn entries_of(piece: &[Placed<'_>], mut name_offset: u32, layout: &Layout<'_>) -> Vec<u8>
    requires named { NamesFitAt name_offset (definitions_in piece.now) }
    requires slots { All (IsAt layout.now) piece.now }
    ensures {
        length result ≤ 2 * sum_by (λ it. footprint it.contents) (definitions_in piece.now)
    }
{
    let mut out = Vec::with_capacity(piece.len().saturating_mul(SYMBOL_BYTES as usize));
    for &item in piece {
        if is_listed(item.definition) {
            let address = layout.site(item).address;
            write_entry(&mut out, item.definition, name_offset, address);
            name_offset += name_size(item.definition) as u32;
        }
    }
    out
}

pub fn write_entry(out: &mut Vec<u8>, definition: &Definition, name: u32, address: u64)
    ensures { length out.new ≡ length out.old + SYMBOL_BYTES }
{
    let contents = definition.contents();

    put_u32s(out, &[name]);
    out.extend_from_slice(&[STB_GLOBAL << 4 | kind_of(definition), 0]);
    put_u16s(out, &[sections::index_of(Section::of(contents))]);
    put_u64s(out, &[address, contents.size() as u64]);
}
