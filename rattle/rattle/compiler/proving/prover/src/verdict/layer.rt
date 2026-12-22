// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a verdict quotes and hands on.

use crate::Theorem;
use base::{ItemPath, Name};
use codegen::{Named, Unit};

#[derive(Drop)]
pub struct Layer {
    pub name: Name,
    /// The library that has the code that was proved.
    pub proved: ItemPath,
    /// The one in which the verdict writes out the MIR.
    pub quoted: ItemPath,
    pub mir: Unit,
}

/// An `asm fn`'s machine code, and the definition that says what it does.
#[derive(Drop)]
pub struct Assembled {
    pub code: Named<Vec<u8>>,
    pub needs_avx512: bool,
    pub library: ItemPath,
    pub routine: Name,
}

#[never_panics]
pub fn layers_of(stacked: &[&Theorem]) -> Vec<Layer> {
    let mut layers = Vec::new();
    for it in stacked {
        let of_crate = ItemPath::root("Quoted").child(it.krate.as_str());
        layers.push(Layer {
            name: Name::from_string(it.place().name()),
            proved: it.place().path(it.code_library()),
            quoted: it.place().within(of_crate),
            mir: Unit::new(it.mir.functions().to_vec(), it.mir.declarations().to_vec()),
        });
    }
    layers
}
