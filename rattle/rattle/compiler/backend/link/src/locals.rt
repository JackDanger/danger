// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists the thread locals.

ghost { from Rattle.link.specs.Link use definitions_of, local_id, local_ids };
ghost { from RattleLemmas.Lists use flat_map };

use crate::contents;
use base::ItemId;
use object::{Definition, Object, Symbol};

pub fn thread_locals(objects: &[Object]) -> Vec<ItemId>
    ensures { result ≡ local_ids (definitions_of objects.now) }
{
    let batches = contents::batches(objects);
    in_batches(batches.as_slice())
}

fn in_batches(batches: &[&[Definition]]) -> Vec<ItemId>
    ensures { result ≡ local_ids (flat_map (λ batch. batch.now) batches.now) }
{
    let mut out = Vec::new();
    for batch in batches {
        out.append(&mut in_batch(*batch));
    }
    out
}

fn in_batch(batch: &[Definition]) -> Vec<ItemId>
    ensures { result ≡ local_ids batch.now }
{
    let mut out = Vec::new();
    for definition in batch {
        add(definition.symbol(), &mut out);
    }
    out
}

fn add(symbol: Symbol, out: &mut Vec<ItemId>)
    ensures { out.new ≡ out.old ++ local_id symbol }
{
    if let Symbol::ThreadLocal(id) = symbol {
        out.push(id);
    }
}
