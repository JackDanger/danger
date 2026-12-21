// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What stands BESIDE an item's messages, under no digest (`docs/export-format.md`, section 5): names
//! that the kernel does not hash, what the item mentions, and the parts of a data declaration's
//! signature that its digest covers only through the types derived from them. Copied from the
//! kernel's public fields. A reader can hold the signature's parts to the digest by deriving the
//! formation, constructor and eliminator types from them and comparing with the hashed streams.

use crate::stream::{Bytes, root};
use antt_terms::Globals;
use antt_terms::data::{DataDecl, FieldKind};
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{Args, Fields};
use std::sync::Arc;

fn names(ns: &[Arc<str>], out: &mut Vec<u8>) {
    out.count(ns.len());
    for n in ns {
        out.str(n);
    }
}

/// A telescope: the number of entries, and for each its name and its type's stream.
fn telescope(g: &Globals, fs: Fields, out: &mut Vec<u8>) {
    out.count(fs.len());
    for k in 0..fs.len() {
        let (f, a) = g.terms().field(fs, k);
        out.str(&g.terms().name_str(f));
        root(g.terms(), g, a, out);
    }
}

fn terms(g: &Globals, run: Args, out: &mut Vec<u8>) {
    out.count(run.len());
    for k in 0..run.len() {
        root(g.terms(), g, g.terms().arg(run, k), out);
    }
}

fn signature(g: &Globals, d: &DataDecl, out: &mut Vec<u8>) {
    telescope(g, d.params, out);
    out.count(d.cons.len());
    for c in &d.cons {
        telescope(g, c.fields, out);
        for kind in &c.kinds {
            match *kind {
                FieldKind::Ext => out.u8(0),
                FieldKind::Rec {
                    sort,
                    arity,
                    indices,
                } => {
                    out.u8(1);
                    out.u32(sort);
                    out.u32(arity);
                    terms(g, indices, out);
                }
            }
        }
        terms(g, c.target_indices, out);
        if let Some(p) = &c.path {
            out.count(p.dims.len());
            for &i in &p.dims {
                out.str(&g.terms().name_str(i));
            }
            root(g.terms(), g, p.sort_tm, out);
            root(g.terms(), g, p.fn_ty, out);
        }
    }
}

/// Append what stands beside `item`'s messages. `mentions`: the places in the file of the items that it mentions.
pub fn write(g: &Globals, item: ItemRef, mentions: &[u32], out: &mut Vec<u8>) {
    let held = "the lister lists what the session holds";
    let level_names = match item {
        ItemRef::Def(d) => &g.def(d).expect(held).level_names,
        ItemRef::Data(x) => &g.data(x).expect(held).level_names,
        ItemRef::Record(r) => &g.record(r).expect(held).level_names,
    };
    names(level_names, out);
    out.count(mentions.len());
    for &m in mentions {
        out.u32(m);
    }
    if let ItemRef::Data(x) = item {
        signature(g, g.data(x).expect(held), out);
    }
}
