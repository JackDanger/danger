// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moves a function's first instructions, to make room for a jump.

#![dialect(Rust)]

use super::code::{Code, Condition, JUMP_BYTES};
use crate::format::read;

const LEA: u8 = 0x8d;

#[derive(Clone, Copy)]
enum Form {
    /// It means the same anywhere.
    Plain,
    /// It has a distance to its operand, at this offset.
    Relative(usize),
    /// These end with a distance of this many bytes.
    Jump(usize),
    JumpIf(Condition, usize),
    Call,
}

#[derive(Clone, Copy)]
struct Instruction {
    len: usize,
    form: Form,
}

/// Writes code that does what the function at `address` does, once a jump has replaced its start.
pub fn move_start(code: &mut Code, body: &[u8], address: usize) -> Result<(), &'static str> {
    let (mut moved, mut len) = (Vec::new(), 0);
    while len < JUMP_BYTES {
        let instruction = decode(body, len).ok_or("it starts with an unknown instruction")?;
        moved.push((len, instruction));
        len += instruction.len;
    }
    if may_jump_before(body, len) {
        return Err("it may jump to its first bytes");
    }

    for (at, instruction) in moved {
        let end = at + instruction.len;
        match instruction.form {
            Form::Plain => code.raw(&body[at..end]),
            Form::Relative(offset) => {
                let rest = at + offset + 4;
                code.raw(&body[at..at + offset]);
                code.distance(
                    target(body, rest, 4).wrapping_add(address + end - rest),
                    end - rest,
                );
                code.raw(&body[rest..end]);
            }
            Form::Jump(width) => code.jump(target(body, end, width).wrapping_add(address)),
            Form::JumpIf(condition, width) => code.jump_if(
                condition,
                target(body, end, width).wrapping_add(address),
            ),
            Form::Call => code.call(target(body, end, 4).wrapping_add(address)),
        }
    }
    code.jump(address + len);
    Ok(())
}

/// The `target`, if the bytes before `end` look like a call or a long jump.
pub fn callee(body: &[u8], end: usize) -> Option<usize> {
    if matches!(body[end - JUMP_BYTES], 0xe8 | 0xe9) {
        Some(target(body, end, 4))
    } else {
        None
    }
}

/// Where the distance that ends at `end` leads, as an offset into `body` that may have wrapped.
fn target(body: &[u8], end: usize, width: usize) -> usize {
    let distance = read(body, end - width, width).unwrap_or(0);
    end.wrapping_add(if width == 1 {
        distance as i8 as usize
    } else {
        distance as i32 as usize
    })
}

/// After an unknown instruction, or once a table may lie ahead, any byte may start a jump.
fn may_jump_before(body: &[u8], limit: usize) -> bool {
    let (mut at, mut is_lost) = (0, false);
    while at < body.len() {
        let Some(instruction) = decode(body, at) else {
            is_lost = true;
            at += 1;
            continue;
        };
        if let Form::Jump(width) | Form::JumpIf(_, width) = instruction.form
            && target(body, at + instruction.len, width) < limit
        {
            return true;
        }
        if let Form::Relative(offset) = instruction.form
            && body[at + offset - 2] == LEA
        {
            let table = target(body, at + offset + 4, 4);
            if may_list_before(body, table, limit) {
                return true;
            }
            is_lost |= table < body.len();
        }
        at += if is_lost { 1 } else { instruction.len };
    }
    false
}

/// A `match` may have a table in its function, of distances from the table. Nothing marks its end,
/// so this reads on until one leads outside.
fn may_list_before(body: &[u8], table: usize, limit: usize) -> bool {
    let mut at = table;
    while let Some(distance) = read(body, at, 4) {
        let arm = table.wrapping_add(distance as i32 as usize);
        if arm < limit || arm >= body.len() {
            return arm < limit;
        }
        at += 4;
    }
    false
}

/// It knows the usual instructions of Rattle's code generators.
fn decode(body: &[u8], start: usize) -> Option<Instruction> {
    let bytes = body.get(start..)?;
    let (mut at, mut number, mut is_wide) = (0, 4, false);
    while matches!(*bytes.get(at)?, 0x2e | 0x3e | 0x66 | 0xf0 | 0xf2 | 0xf3) {
        if bytes[at] == 0x66 {
            number = 2;
        }
        at += 1;
    }
    if bytes[at] & 0xf0 == 0x40 {
        is_wide = bytes[at] & 8 != 0;
        at += 1;
    }
    if is_wide {
        number = 4;
    }

    let (opcode, next) = (*bytes.get(at)?, at + 1);
    let instruction = match opcode {
        0x0f => decode_escaped(bytes, next)?,
        0x00..=0x3f if opcode & 7 < 4 => with_operand(bytes, next, 0)?,
        0x00..=0x3f if opcode & 7 == 4 => plain(next + 1),
        0x00..=0x3f if opcode & 7 == 5 => plain(next + number),
        0x50..=0x5f | 0x90 | 0x98 | 0x99 | 0xc3 | 0xcc => plain(next),
        0x63 | 0x84..=0x8b | 0x8d | 0xd0..=0xd3 | 0xfe | 0xff => with_operand(bytes, next, 0)?,
        0x6b | 0x80 | 0x83 | 0xc0 | 0xc1 | 0xc6 => with_operand(bytes, next, 1)?,
        0x69 | 0x81 | 0xc7 => with_operand(bytes, next, number)?,
        0x70..=0x7f => Instruction {
            len: next + 1,
            form: Form::JumpIf(Condition(opcode & 15), 1),
        },
        0xa8 | 0xb0..=0xb7 => plain(next + 1),
        0xa9 => plain(next + number),
        0xb8..=0xbf => plain(next + if is_wide { 8 } else { number }),
        0xc4 => match *bytes.get(next)? & 31 {
            1 => decode_escaped(bytes, next + 2)?,
            2 => with_operand(bytes, next + 3, 0)?,
            3 => with_operand(bytes, next + 3, 1)?,
            _ => return None,
        },
        0xc5 => decode_escaped(bytes, next + 1)?,
        0xe8 => Instruction {
            len: next + 4,
            form: Form::Call,
        },
        0xe9 => Instruction {
            len: next + 4,
            form: Form::Jump(4),
        },
        0xeb => Instruction {
            len: next + 1,
            form: Form::Jump(1),
        },
        // Of these groups, only `test` takes a number.
        0xf6 | 0xf7 if *bytes.get(next)? & 0x38 != 0 => with_operand(bytes, next, 0)?,
        0xf6 => with_operand(bytes, next, 1)?,
        0xf7 => with_operand(bytes, next, number)?,
        _ => return None,
    };
    if instruction.len <= bytes.len() {
        Some(instruction)
    } else {
        None
    }
}

/// The opcodes that follow `0x0f`, or a VEX prefix that stands for it.
fn decode_escaped(bytes: &[u8], at: usize) -> Option<Instruction> {
    let (opcode, next) = (*bytes.get(at)?, at + 1);
    match opcode {
        0x05 | 0x0b | 0x77 | 0xc8..=0xcf => Some(plain(next)),
        0x70..=0x73 | 0xa4 | 0xac | 0xba | 0xc2 | 0xc4..=0xc6 => with_operand(bytes, next, 1),
        0x80..=0x8f => Some(Instruction {
            len: next + 4,
            form: Form::JumpIf(Condition(opcode & 15), 4),
        }),
        0x10..=0x1f | 0x28..=0x2f | 0x40..=0x6f | 0x74..=0x76 | 0x7e | 0x7f | 0x90..=0x9f =>
            with_operand(bytes, next, 0),
        0xa3 | 0xaf..=0xb1 | 0xb6..=0xb8 | 0xbc..=0xc1 | 0xd1..=0xfe => with_operand(
            bytes, next, 0,
        ),
        _ => None,
    }
}

fn plain(len: usize) -> Instruction {
    Instruction {
        len,
        form: Form::Plain,
    }
}

/// An instruction whose ModR/M byte is at `at`, and which ends with a number of this many bytes.
fn with_operand(bytes: &[u8], at: usize, number: usize) -> Option<Instruction> {
    let (mode, base) = (*bytes.get(at)? >> 6, bytes[at] & 7);
    let rest = match (mode, base) {
        (0, 5) => return Some(Instruction {
            len: at + 5 + number,
            form: Form::Relative(at + 1),
        }),
        (0, 4) if *bytes.get(at + 1)? & 7 == 5 => 5,
        (0, 4) => 1,
        (1, 4) => 2,
        (2, 4) => 5,
        (1, _) => 1,
        (2, _) => 4,
        _ => 0,
    };
    Some(plain(at + 1 + rest + number))
}
