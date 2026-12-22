// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which mappings rule out huge pages. The compiler's theorem allows either choice.

use crate::declare;
use object::{Contents, Runtime, Symbol};
use runtime::{Calls, RuntimeConfig};

/// Whether the routine's code has these flags as an immediate.
fn has_flags(routine: Runtime, flags: u32) -> bool {
    let wanted = flags.to_le_bytes();
    let object = runtime::object(
        declare("main"),
        &Calls::all(),
        &runtime::Fills::new(),
        RuntimeConfig::new(0),
        0,
    );

    for batch in object.batches() {
        for definition in batch.definitions() {
            if definition.symbol() != Symbol::Runtime(routine) {
                continue;
            }
            if let Contents::Code(code) = definition.contents() {
                for bytes in code.bytes().windows(4) {
                    if bytes == wanted.as_slice() {
                        return true;
                    }
                }
            }
        }
    }
    false
}

#[test]
fn a_stack_has_no_huge_pages() {
    assert!(has_flags(Runtime::Spawn, 0x2_0022));
}

#[test]
fn the_heap_may_have_them() {
    assert!(has_flags(Runtime::MapPages, 0x22));
}
