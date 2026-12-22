// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where each convention puts each word of a call.
//!
//! | Value | Rattle | C |
//! | --- | --- | --- |
//! | A float | A float register, or else the next word | A float register, or else the stack |
//! | Up to 16 bytes | The next one or two words | Registers of its classes, or else all on the stack |
//! | More | Its address, in the next word | A copy on the stack |
//! | A result of up to 56 bytes | `rax`, `rdx`, `rcx`, `rsi`, `rdi`, `r8` and `r9` | As a larger one, past 16 bytes |
//! | A larger result | Its address, in `r11` | Its address, as a first argument and in `rax` |

use crate::classes::{Class, Value};
use foreign::{Crossing, Role};
use layout::{Concrete, Environment, Types};
use mir::{Generics, Ty};

pub const WORD_REGISTERS: u8 = 6;

pub const FLOAT_REGISTERS: u8 = 8;

/// Registers are numbered in the order that they are handed out.
#[derive(Clone, Copy)]
pub enum Slot {
    Word(u8),
    Float(u8),
    /// This many bytes into the arguments on the stack.
    Stack(u64),
}

/// One word of a value, or the whole of a large one.
#[derive(Clone, Copy)]
pub struct Piece {
    pub(crate) value: Value,
    pub(crate) ours: Slot,
    pub(crate) theirs: Slot,
}

#[derive(Drop)]
pub struct Plan {
    pub(crate) arguments: Pieces,
    /// It is empty for a large result.
    pub(crate) results: Pieces,
    pub(crate) returned: Value,
}

impl Plan {
    #[partial]
    pub fn new(types: &mut Types<'_>, crossing: &Crossing) -> Option<Plan> {
        let (parameters, returned) = values(types, crossing)?;

        let (mut arguments, mut results) = (Pieces::new(), Pieces::new());
        if returned.is_large() {
            arguments.theirs.next_word();
        } else {
            results.add(returned);
        }

        for index in 0..parameters.len() {
            if index == 0 && matches!(crossing.role(), Role::CallOfPointer) {
                arguments.ours.next_word();
                continue;
            }
            arguments.add(parameters[index]);
            if parameters[index].starts_slice {
                arguments.add(Value::word());
            }
        }
        Some(Plan {
            arguments,
            results,
            returned,
        })
    }
}

/// The parameters and the result. Only a slice's elements can depend on a generic argument, and they
/// don't matter, so any arguments will do.
#[partial]
fn values(types: &mut Types<'_>, crossing: &Crossing) -> Option<(Vec<Value>, Value)> {
    let header = crossing.header().get();
    let generic_args = vec![Concrete::scalar(Ty::Unit); header.generics.parameter_count as usize];
    let environment = instantiate(types, &header.generics, &generic_args)?;

    let mut parameters = Vec::new();
    for ty in header.parameters.clone() {
        let value = if crossing.is_slice(parameters.len()) {
            Value {
                starts_slice: true,
                ..Value::word()
            }
        } else {
            Value::of(types, environment.resolve(ty).ok()?)?
        };
        parameters.push(value);
    }
    Some((
        parameters,
        Value::of(types, environment.resolve(header.result).ok()?)?,
    ))
}

#[partial]
fn instantiate(
    types: &mut Types<'_>,
    generics: &Generics<'_>,
    arguments: &[Concrete],
) -> Option<Environment> {
    if types.owns_all(arguments) {
        types.instantiate(generics, arguments).ok()
    } else {
        None
    }
}

#[derive(Drop)]
pub struct Pieces {
    all: Vec<Piece>,
    ours: Slots,
    theirs: Slots,
}

impl Pieces {
    fn new() -> Pieces {
        Pieces {
            all: Vec::new(),
            ours: Slots::new(),
            theirs: Slots::new(),
        }
    }

    pub fn as_slice(&self) -> &[Piece] {
        &self.all
    }

    /// In our convention, and in C's. They saturate.
    pub fn stack_bytes(&self) -> (u64, u64) {
        (self.ours.stack, self.theirs.stack)
    }

    fn add(&mut self, value: Value) {
        if value.size == 0 {
            return;
        }

        let on_stack = value.is_large() || !self.theirs.has_registers(value.classes);
        if on_stack && value.align == 16 {
            self.theirs.stack = aligned(self.theirs.stack);
        }

        if value.is_large() {
            let (ours, theirs) = (self.ours.next_word(), self.theirs.next_stack(value.size));
            return self.all.push(Piece {
                value,
                ours,
                theirs,
            });
        }

        self.add_word(value, value.classes.0, on_stack);
        if value.size > 8 {
            self.add_word(value, value.classes.1, on_stack);
        }
    }

    fn add_word(&mut self, value: Value, class: Class, on_stack: bool) {
        let ours = if value.is_float {
            self.ours.next_float()
        } else {
            self.ours.next_word()
        };
        let theirs = match class {
            _ if on_stack => self.theirs.next_stack(8),
            Class::Integer => self.theirs.next_word(),
            Class::Float => self.theirs.next_float(),
            Class::Padding => return,
        };
        self.all.push(Piece {
            value,
            ours,
            theirs,
        });
    }
}

/// How many slots of each kind are taken.
#[derive(Clone, Copy)]
struct Slots {
    words: u8,
    floats: u8,
    stack: u64,
}

impl Slots {
    fn new() -> Slots {
        Slots {
            words: 0,
            floats: 0,
            stack: 0,
        }
    }

    fn has_registers(mut self, classes: (Class, Class)) -> bool {
        for class in [classes.0, classes.1] {
            match class {
                Class::Integer => self.words = self.words.saturating_add(1),
                Class::Float => self.floats = self.floats.saturating_add(1),
                Class::Padding => {}
            }
        }
        self.words <= WORD_REGISTERS && self.floats <= FLOAT_REGISTERS
    }

    fn next_float(&mut self) -> Slot {
        let index = self.floats;
        if index >= FLOAT_REGISTERS {
            return self.next_word();
        }
        self.floats = index + 1;
        Slot::Float(index)
    }

    fn next_word(&mut self) -> Slot {
        let index = self.words;
        if index >= WORD_REGISTERS {
            return self.next_stack(8);
        }
        self.words = index + 1;
        Slot::Word(index)
    }

    fn next_stack(&mut self, size: u64) -> Slot {
        let offset = self.stack;
        self.stack = offset.saturating_add(size.saturating_add(7) & !7);
        Slot::Stack(offset)
    }
}

/// Rounds up to the stack's alignment.
pub fn aligned(bytes: u64) -> u64 {
    bytes.saturating_add(15) & !15
}
