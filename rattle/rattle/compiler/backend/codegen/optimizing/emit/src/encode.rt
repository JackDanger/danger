// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Assembles lines, and says where each ends.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.o3_bytes.specs.Lines use item_of };
ghost { from Rattle.o3_emit.specs.Internal use IsEncoded, line_of };
ghost { from Rattle.x64_asm.specs.Fine use Below, Fine, items_of };
ghost { from Rattle.x64_asm.specs.TheConstants use ITEMS };
ghost { from Rattle.x64_assemble.specs.View use sizes_below };
ghost { from RattleLemmas.Lists use get_or_zero as slice_index };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use length as vec_len };
ghost { from std.List use map };

use crate::line::Line;
use crate::{Declined, is_ok};
use ids::FnId;
use image::Image;
use x64_asm::{Code, ITEMS, Item, LABELS};
use x64_assemble::places::Places;

/// No item is longer.
const LONGEST_ITEM: usize = 80;

#[derive(Drop)]
pub struct Encoded {
    pub bytes: Vec<u8>,
    /// Where each line ends.
    pub ends: Vec<u32>,
}

pub fn encode(
    lines: &[Line],
    laid_out: &Code,
    code: &mut Code,
    places: &mut Places,
    image: &mut Image,
) -> Result<Encoded, Declined>
    ensures { IfOk result λ it. IsEncoded lines.now it.bytes it.ends }
{
    if !load(code, laid_out, lines) {
        return Err(Declined::Assemble);
    }

    let mut bytes: Vec<u8> = vec![0; (code.nitems + 1) * LONGEST_ITEM];
    image.len = 0;
    let id = FnId { id: 0 };
    if !is_ok(x64_assemble::assemble(code, id, places, &mut bytes, image)) {
        return Err(Declined::Assemble);
    }

    Ok(Encoded {
        bytes: bytes[image.placed[0].at as usize..image.len].to_vec(),
        ends: ends(places, lines.len()),
    })
}

/// Returns whether the items fit, and name only labels that exist.
fn load(code: &mut Code, laid_out: &Code, lines: &[Line]) -> bool
    ensures {
        IsTrue result
        → Fine code.new
          × (code.new.nitems ≡ length lines.now)
          × (items_of code.new ≡ map item_of (map line_of lines.now))
    }
{
    if lines.len() > ITEMS || laid_out.nlabels > LABELS {
        return false;
    }

    for position in 0..lines.len() {
        let item = lines[position].item();
        if !names_exist(&item, laid_out.nlabels) {
            return false;
        }
        code.items[position] = item;
    }
    code.nitems = lines.len();
    code.nlabels = laid_out.nlabels;
    code.frame = laid_out.frame;
    true
}

fn names_exist(item: &Item, labels: usize) -> bool
    ensures { IsTrue result → Below labels item.now }
{
    match item {
        Item::Inst { .. } => true,
        Item::Here { label } => (label.id as usize) < labels,
        Item::AddrOf { label, .. } => (label.id as usize) < labels,
        Item::Jmp { to } => (to.id as usize) < labels,
        Item::Jcc { to, .. } => (to.id as usize) < labels,
        Item::Entry { table, to } => (table.id as usize) < labels && (to.id as usize) < labels,
        // Rewriting leaves none of these.
        Item::Address { .. } | Item::Call { .. } | Item::CallVia { .. } | Item::Tail { .. } => {
            false
        }
    }
}

/// Of the first `count` items.
fn ends(places: &Places, count: usize) -> Vec<u32>
    requires { count ≤ ITEMS }
    ensures one_each { vec_len result ≡ count }
    ensures sums {
        (i : ℕ) → i < count → slice_index result i ≡ sizes_below places.now (suc i)
    }
{
    let mut ends = Vec::with_capacity(count);
    let mut next: u32 = 0;

    for position in 0..count {
        next += places.sizes[position].len as u32;
        ends.push(next);
    }
    ends
}
