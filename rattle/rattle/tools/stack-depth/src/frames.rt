// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An upper bound on the stack that one call takes, in the unoptimized backend's code.

use crate::graph::Error;
use crate::owned;
use base::ItemId;
use layout::{Environment, Types, View};
use mir::Ty;
use object::{Contents, Object, Symbol};
use std::collections::{HashMap, HashSet};

/// A call may pass through a thunk. So this is two return addresses with their saved `rbp`, and
/// the rest of the thunk's frame, with its room for a result of several words.
const CALL_BYTES: u64 = 112;

/// For each parameter, the caller's slots and the thunk's.
const PARAMETER_BYTES: u64 = 48;

const STACK_ALIGN: u64 = 16;

/// `mov [rsp - 8], rbp; lea rbp, [rsp - 8]`, and the start of the next `lea`.
const PROLOGUE: [u8; 12] = [
    0x48, 0x89, 0x6C, 0x24, 0xF8, 0x48, 0x8D, 0x6C, 0x24, 0xF8, 0x48, 0x8D,
];

#[derive(Drop)]
pub struct Frames {
    fixed: HashMap<ItemId, u64>,
    foreign: HashSet<ItemId>,
}

impl Frames {
    pub fn new(objects: &[Object]) -> Self {
        let (mut fixed, mut foreign) = (HashMap::new(), HashSet::new());

        for object in objects {
            for batch in object.batches() {
                for it in batch.definitions() {
                    if let (Symbol::Function(id), Contents::Code(code)) = (
                        it.symbol(),
                        it.contents(),
                    )
                        && let Some(bytes) = opened_by(code.bytes())
                    {
                        fixed.insert(id, bytes);
                    }
                }
            }
            for it in object.imports() {
                if let Symbol::Function(id) = it.symbol()
                    && it.is_foreign()
                {
                    foreign.insert(id);
                }
            }
        }
        Frames { fixed, foreign }
    }

    pub fn is_foreign(&self, id: ItemId) -> bool {
        self.foreign.contains(&id)
    }

    /// The bytes that every call of the function takes, whatever its generic arguments.
    pub fn fixed_bytes(&self, id: ItemId, parameters: usize) -> Result<u64, Error> {
        let own = *self.fixed.get(&id).ok_or(Error::UnknownFrame)?;
        let passed = PARAMETER_BYTES.saturating_mul(parameters as u64);
        Ok(own.saturating_add(passed).saturating_add(CALL_BYTES))
    }
}

/// The bytes that a local or storage takes if it is below the fixed frame. A scalar never is.
pub fn open_bytes(ty: Ty, environment: &Environment, types: &mut Types<'_>) -> Result<u64, Error> {
    let Ty::Term(term) = ty else {
        return Ok(0);
    };
    let value = environment.lookup(term)?;
    let layout = owned::layout(types, value)?;
    let padding = layout.align().max(STACK_ALIGN);
    let bytes = layout.size().saturating_add(padding);

    // A vector local may get a second buffer, where statements gather its lanes.
    if let Some(View::Simd(..)) = types.try_view(value) {
        return Ok(bytes.saturating_mul(2));
    }
    Ok(bytes)
}

/// The size in the prologue's `lea rsp, [rbp - size]`.
fn opened_by(code: &[u8]) -> Option<u64> {
    if !code.starts_with(&PROLOGUE) {
        return None;
    }
    let size = match code.get(PROLOGUE.len()..)? {
        [0x45, a, ..] => u32::from(a.wrapping_neg()),
        [0x85, a, b, c, d, ..] => u32::from_le_bytes([*a, *b, *c, *d]).wrapping_neg(),
        _ => return None,
    };
    Some(u64::from(size))
}
