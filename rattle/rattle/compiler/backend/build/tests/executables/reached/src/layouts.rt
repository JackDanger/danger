// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads a codegen interface whose items are decoded on first use.

use crate::damage::damage_named;
use codegen::{Named, Unit};
use mir_library::{Layouts, StoredUnit};
use std::sync::Arc;
use whole_programs::Program;

pub fn report(program: &Program) {
    let mut declarations = Vec::new();
    for export in program.bodies.iter().skip(1) {
        for it in export.declarations() {
            declarations.push(Named::new(it.id, it.name.clone(), it.declaration.clone()));
        }
    }
    declarations.sort_by_key(|it| it.id());
    declarations.dedup_by_key(|it| it.id());
    let unit = Unit::new(Vec::new(), declarations);
    let file = mir_library::layouts_to_bytes(&unit, false);
    let sound = stored(&file);
    println!(
        "  stored layouts are the same: {}",
        sound.to_unit().is_same(&unit) && !sound.is_damaged()
    );

    let (first, second) = (&unit.declarations()[0], &unit.declarations()[1]);
    let damaged = stored(&damage_named(file, first.name()));
    let passes = damaged.declaration(second.id()).is_some() && !damaged.is_damaged();
    println!(
        "  their damage shows on first use: {}",
        passes
            && damaged.declaration(first.id()).is_none()
            && damaged.is_damaged()
            && survives_forging(&unit)
    );
}

/// A forged byte makes ids out of order, places past the end, or short columns.
fn survives_forging(unit: &Unit) -> bool {
    let few = Unit::new(Vec::new(), unit.declarations()[..3].to_vec());
    let file = mir_library::layouts_to_bytes(&few, false);
    let (payload, mut refused) = (&file[..file.len() - 8], 0usize);
    for at in 0..payload.len() {
        let mut forged = payload.to_vec();
        forged[at] = forged[at].wrapping_add(0x81);
        let Some(read) = StoredUnit::from_vec(encoding::with_checksum(forged), 0, &[]) else {
            refused += 1;
            continue;
        };
        let read = Layouts::Stored(Arc::new(read));
        for it in few.declarations() {
            assert!(read.declaration(it.id()).is_none() || read.has(it.id()));
            read.names_of(it.id());
        }
        read.to_unit();
    }
    0 < refused && refused < payload.len()
}

fn stored(file: &[u8]) -> Layouts {
    let unit = StoredUnit::from_vec(file.to_vec(), 0, &[]);
    Layouts::Stored(Arc::new(unit.expect("whole framing")))
}
