// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The room that a whole link leaves for patches. Nothing refers to it.

use crate::contents::PADDING;
use base::{ItemId, Name};
use limits::{
    SPARE_CODE_BYTES, SPARE_DATA_BYTES, SPARE_NAME_BYTES, SPARE_POINTERS, SPARE_SLOT_BYTES,
    SPARE_SYMBOLS, SPARE_ZEROED_BYTES,
};
use object::{Code, Contents, Data, Declaration, Definition, Object, Pointer, Symbol};

pub const CODE: u64 = 0;

pub const DATA: u64 = 1;

pub const ZEROS: u64 = 2;

pub const SLOTS: u64 = 3;

/// Its pointers reserve entries in the list of pointers. Every entry that isn't in use fills its first word.
pub const POINTERS: u64 = 4;

/// Each item from here on reserves an entry and a name in the symbol table.
pub const FIRST_SYMBOL: u64 = 5;

pub fn symbol(index: u64) -> Symbol {
    Symbol::Static(ItemId::from_bits(ItemId::root("-spare").to_bits().wrapping_add(index)))
}

pub fn object() -> Object {
    let (name, unused) = (Name::new("_spare"), Pointer::new(0, symbol(POINTERS), 0));
    let mut all = vec![
        define(
            CODE,
            &name,
            Contents::Code(Code::new(vec![PADDING; SPARE_CODE_BYTES], Vec::new()))
        ),
        define(
            DATA,
            &name,
            Contents::Variable(Data::new(vec![0; SPARE_DATA_BYTES], Vec::new(), 1))
        ),
        define(ZEROS, &name, Contents::Zeroed(SPARE_ZEROED_BYTES, 1)),
        define(SLOTS, &name, Contents::Cache(SPARE_SLOT_BYTES, 1)),
        define(
            POINTERS,
            &name,
            Contents::Variable(Data::new(vec![0; 8], vec![unused; SPARE_POINTERS], 8))
        ),
    ];

    // Tools end a name at its first zero.
    let long_name = Name::new(&format!("_spare{}", "\0".repeat(SPARE_NAME_BYTES)));
    for index in FIRST_SYMBOL..FIRST_SYMBOL + SPARE_SYMBOLS {
        all.push(define(index, &long_name, Contents::Zeroed(1, 1)));
    }
    Object::new(all, Vec::new())
}

fn define(index: u64, name: &Name, contents: Contents) -> Definition {
    Definition::new(
        Declaration::new(symbol(index), name.clone(), Vec::new()),
        contents,
    )
}
