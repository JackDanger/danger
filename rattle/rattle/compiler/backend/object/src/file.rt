// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An object's file. The two public contracts here are the round trip.

ghost { from Rattle.encoding.specs.File use read_file };
ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { use Rattle.object.specs.File as spec };
ghost { from Rattle.object.specs.File use all_but_last, cut, join, last, read_blocks, read_object };
ghost { from Rattle.object.specs.Formats.Batch use format as format_of_Batch };
ghost { from Rattle.object.specs.Formats.FileIndex use format as format_of_Index };
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Quantifiers use StartsWith };
ghost { from RattleLemmas.Results use IfOk };
ghost { from std.List use map };
ghost { from std.Option use map as option_map };

use crate::{Batch, Contents, Declaration, Definition, Group, Object, groups};
use encoding::{DecodeError, Decoder, Encode, Encoder, SharedBytes, Words};
use limits::FUNCTIONS_PER_LINK_BATCH;
use pool::Pool;
use std::marker::Model;

/// The index's length, and that number's checksum.
const FOOTER_BYTES: usize = 12;

#[derive(Drop)]
pub struct Index {
    pub(crate) imports: Vec<Declaration>,
    pub(crate) lengths: Words,
    pub(crate) checksums: SharedBytes,
}

impl Model for Index {
    ghost Value = { spec.Index };

    ghost Index = {
        λ imports lengths checksums. record {
          imports = imports;
          lengths = lengths;
          checksums = checksums;
        }
    };
}

impl Index {
    #[inline]
    pub(crate) fn imports(&self) -> &[Declaration]
        ensures { result.now ≡ self.now.imports }
    {
        &self.imports
    }

    #[inline]
    pub(crate) fn lengths(&self) -> &Words
        ensures { result.now ≡ self.now.lengths }
    {
        &self.lengths
    }

    #[inline]
    pub(crate) fn checksums(&self) -> &[u8]
        ensures { result.now ≡ self.now.checksums }
    {
        self.checksums.as_slice()
    }
}

impl Encode for Index {
    ghost format = { format_of_Index };

    fn encode(&self, out: &mut Encoder) {
        out.write_list(&self.imports);
        self.lengths.encode(out);
        self.checksums.encode(out);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let imports = input.read_list()?;
        let lengths = Words::decode(input)?;
        let checksums = SharedBytes::decode(input)?;
        Ok(Index {
            imports,
            lengths,
            checksums,
        })
    }
}

/// The index takes more than `MAX_BLOCK_BYTES` bytes in the file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockTooLarge;

impl Object {
    /// The contents of its file, in the buffers that the threads filled.
    #[partial]
    pub fn to_chunks(&self, pool: &Pool) -> Result<Vec<Vec<u8>>, BlockTooLarge>
        ensures {
            IfOk result λ chunks.
              read_object
                format_of_Index
                format_of_Batch
                (flat_map (λ list. list) chunks)
              ≡ Some self.now
        }
    {
        self.with_index(encode_groups(groups_in(self.batches()).as_slice(), pool))
    }

    /// These blocks have its definitions.
    pub(crate) fn with_index(&self, blocks: Vec<Vec<u8>>) -> Result<Vec<Vec<u8>>, BlockTooLarge>
        requires { join (map (read_file format_of_Batch) blocks) ≡ Some self.now.definitions }
        ensures reads {
            IfOk result λ chunks.
              read_object
                format_of_Index
                format_of_Batch
                (flat_map (λ list. list) chunks)
              ≡ Some self.now
        }
        ensures starts {
            IfOk result λ chunks.
              StartsWith (flat_map (λ list. list) chunks) (flat_map (λ list. list) blocks)
        }
    {
        let mut chunks = blocks;
        let index = index_of(chunks.as_slice(), copy_imports(self.imports()));
        let encoded = encoding::to_bytes(&index);
        let footer = encoding::to_bytes(&length_of(encoded.as_slice())?);

        chunks.push(encoded);
        chunks.push(footer);
        Ok(chunks)
    }

    /// Gives `None` if the file is damaged, or isn't an object's.
    #[partial]
    pub fn from_bytes(file: &[u8], pool: &Pool) -> Option<Self>
        ensures {
            result ≡ read_object format_of_Index format_of_Batch file.now
        }
    {
        let (rest, footer) = split_last(file, FOOTER_BYTES);
        let index_len = decode::<u32>(footer)?;
        let (blocks, encoded) = split_last(rest, index_len as usize);
        let index = decode::<Index>(encoded)?;
        read_blocks(blocks, index, pool)
    }
}

pub(crate) fn groups_in(batches: &[Batch]) -> Vec<Group<'_>>
    ensures {
        flat_map (λ group. group.definitions.now) result
        ≡ flat_map (λ batch. batch) batches.now
    }
{
    let mut all = Vec::new();
    for batch in batches {
        all.append(&mut groups(batch.definitions()));
    }
    all
}

#[partial]
pub(crate) fn encode_groups(groups: &[Group<'_>], pool: &Pool) -> Vec<Vec<u8>>
    ensures {
        map (read_file format_of_Batch) (result)
        ≡ map Some (map (λ group. group.definitions.now) groups.now)
    }
{
    pool.map(
        groups,
        |group: &Group<'_>| -> Vec<u8>
            ensures { read_file format_of_Batch result ≡ Some group.now.definitions.now }
        { encoding::list_to_bytes(group.definitions(), room_for(group.definitions())) },
    )
}

/// About as many bytes as their block takes.
fn room_for(definitions: &[Definition]) -> usize {
    let mut room = 16usize;
    for it in definitions {
        let (declaration, contents) = (it.declaration(), it.contents());
        let code = match contents {
            Contents::Code(code) => code.bytes().len(),
            _ => 64,
        };
        room = room
            .saturating_add(declaration.name().as_str().len())
            .saturating_add(declaration.interface().len())
            .saturating_add(code)
            .saturating_add(contents.relocations().len().saturating_mul(15))
            .saturating_add(contents.pointers().len().saturating_mul(25))
            .saturating_add(32);
    }
    room
}

fn copy_imports(imports: &[Declaration]) -> Vec<Declaration>
    ensures { result ≡ imports.now }
{
    let mut copy = Vec::with_capacity(imports.len());
    for import in imports {
        copy.push(import.clone());
    }
    copy
}

fn index_of(blocks: &[Vec<u8>], imports: Vec<Declaration>) -> Index
    ensures imports { result.imports ≡ imports }
    ensures lengths { result.lengths ≡ map length (blocks.now) }
    ensures checksums { result.checksums ≡ flat_map (last 8) (blocks.now) }
{
    let mut lengths = Vec::new();
    let mut checksums = Vec::new();
    for block in blocks {
        lengths.push(block.len() as u64);
        checksums.extend_from_slice(split_last(block, 8).1);
    }

    Index {
        imports,
        lengths: Words::of(&lengths),
        checksums: SharedBytes::from_vec(checksums),
    }
}

fn length_of(bytes: &[u8]) -> Result<u32, BlockTooLarge>
    ensures { IfOk result λ it. it ≡ length bytes.now }
{
    if bytes.len() > limits::MAX_BLOCK_BYTES as usize {
        return Err(BlockTooLarge);
    }
    Ok(bytes.len() as u32)
}

pub(crate) fn split_last(bytes: &[u8], len: usize) -> (&[u8], &[u8])
    ensures front { result.0.now ≡ all_but_last len bytes.now }
    ensures back { result.1.now ≡ last len bytes.now }
{
    bytes.split_at(bytes.len().saturating_sub(len))
}

pub(crate) fn decode<T: Encode>(bytes: &[u8]) -> Option<T>
    ensures { result ≡ read_file T-Encode.format bytes.now }
{
    encoding::from_bytes::<T>(bytes).ok()
}

#[partial]
fn read_blocks(bytes: &[u8], index: Index, pool: &Pool) -> Option<Object>
    ensures { result ≡ read_blocks format_of_Batch bytes.now index }
{
    let Index {
        imports,
        lengths,
        checksums,
        ..
    } = index;
    let blocks = cut(&lengths.to_vec(), bytes);
    let found = checksums_of(blocks.as_slice());
    if checksums.as_slice() != found.as_slice() {
        return None;
    }

    let batches = decode_batches(blocks.as_slice(), pool)?;
    Some(Object::from_batches(batches, imports))
}

/// If the bytes run out, the last blocks are short, and so fail their checksums.
fn cut<'a>(lengths: &[u64], bytes: &'a [u8]) -> Vec<&'a [u8]>
    ensures { map (λ block. block.now) result ≡ cut lengths.now bytes.now }
{
    let mut blocks = Vec::with_capacity(lengths.len());
    let mut rest = bytes;
    for len in lengths {
        let (block, after) = split_first(rest, *len as usize);
        blocks.push(block);
        rest = after;
    }
    blocks
}

pub(crate) fn split_first(bytes: &[u8], len: usize) -> (&[u8], &[u8])
    ensures front { result.0.now ≡ take len bytes.now }
    ensures back { result.1.now ≡ drop len bytes.now }
{
    bytes.split_at(len.min(bytes.len()))
}

fn checksums_of(blocks: &[&[u8]]) -> Vec<u8>
    ensures { result ≡ flat_map (last 8) (map (λ block. block.now) blocks.now) }
{
    let mut checksums = Vec::new();
    for block in blocks {
        checksums.extend_from_slice(split_last(*block, 8).1);
    }
    checksums
}

#[partial]
fn decode_batches(blocks: &[&[u8]], pool: &Pool) -> Option<Vec<Batch>>
    ensures {
        option_map (λ batches. flat_map (λ batch. batch) batches) result
        ≡ join (map (read_file format_of_Batch) (map (λ block. block.now) blocks.now))
    }
{
    all_or_none(pool.map(
        blocks,
        |block: &&[u8]| -> Option<Vec<Definition>>
            ensures { result ≡ read_file format_of_Batch block.now.now }
        { decode_block(*block) },
    ))
}

pub(crate) fn decode_block(block: &[u8]) -> Option<Vec<Definition>>
    ensures { result ≡ read_file format_of_Batch block.now }
{
    encoding::list_from_bytes(block).ok()
}

/// Blocks are small, so a batch has several.
fn all_or_none(parts: Vec<Option<Vec<Definition>>>) -> Option<Vec<Batch>>
    ensures {
        option_map (λ batches. flat_map (λ batch. batch) batches) result
        ≡ join (parts)
    }
{
    let (mut batches, mut last) = (Vec::new(), Vec::new());
    for part in parts {
        last.append(&mut part?);
        if last.len() >= FUNCTIONS_PER_LINK_BATCH {
            batches.push(Batch::new(std::mem::replace(&mut last, Vec::new())));
        }
    }
    batches.push(Batch::new(last));
    Some(batches)
}
