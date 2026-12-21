// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an executable's symbol table and code show. Thunks and the runtime don't count.
//!
//! All but the first two measures are of the functions that `main` reaches by direct calls. The
//! standard library's functions are measured apart from the program's.

use std::collections::{HashMap, HashSet};

const FUNCTION: u8 = 2;

/// `mov [rsp - 8], rbp; lea rbp, [rsp - 8]`, with which the one-pass backends and wrappers open a
/// frame.
const SAVES_FRAME_POINTER: [u8; 10] = [0x48, 0x89, 0x6C, 0x24, 0xF8, 0x48, 0x8D, 0x6C, 0x24, 0xF8];

#[derive(Clone, Copy, Debug)]
pub struct Measures {
    pub functions: u64,
    pub framed: u64,
    pub reached: u64,
    pub bytes: u64,
    /// Direct calls and tail calls of other functions, and calls of the routines for tables.
    pub calls: u64,
    pub table_calls: u64,
}

#[derive(Clone, Copy)]
pub struct Split {
    pub own: Measures,
    pub library: Measures,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Main,
    Function,
    TableRoutine,
    Other,
}

#[derive(Clone, Copy)]
struct Symbol {
    kind: Kind,
    is_standard: bool,
    address: u64,
    start: usize,
    size: usize,
}

impl Measures {
    pub const NONE: Measures = Measures {
        functions: 0,
        reached: 0,
        bytes: 0,
        framed: 0,
        calls: 0,
        table_calls: 0,
    };

    fn add(&mut self, file: &[u8], library: &[&str], is_standard: bool) {
        let (mut symbols, mut pending) = (HashMap::new(), Vec::new());
        for symbol in symbols_in(file, library) {
            symbols.insert(symbol.address, symbol);
            if symbol.kind == Kind::Main {
                pending.push(symbol);
            }
            if symbol.is_standard == is_standard
                && (symbol.kind == Kind::Main || symbol.kind == Kind::Function)
            {
                self.functions += 1;
                self.framed += code_of(file, symbol).starts_with(&SAVES_FRAME_POINTER) as u64;
            }
        }

        let (mut reached, mut ignored) = (HashSet::new(), Measures::NONE);
        while let Some(symbol) = pending.pop() {
            if reached.insert(symbol.address) {
                let to = if symbol.is_standard == is_standard {
                    &mut *self
                } else {
                    &mut ignored
                };
                to.reached += 1;
                to.bytes += symbol.size as u64;
                to.add_calls(
                    code_of(file, symbol),
                    symbol.address,
                    &symbols,
                    &mut pending,
                );
            }
        }
    }

    /// Other bytes hardly ever look like a jump to a symbol.
    fn add_calls(
        &mut self,
        code: &[u8],
        address: u64,
        symbols: &HashMap<u64, Symbol>,
        callees: &mut Vec<Symbol>,
    ) {
        for at in 0..code.len().saturating_sub(4) {
            if code[at] != 0xE8 && code[at] != 0xE9 {
                continue;
            }
            // It is signed.
            let distance = (number(code, at + 1, 4) ^ 0x8000_0000).wrapping_sub(0x8000_0000);
            let Some(&target) = symbols.get(&(address + at as u64 + 5).wrapping_add(distance))
            else {
                continue;
            };
            self.table_calls += (target.kind == Kind::TableRoutine) as u64;
            if target.kind == Kind::Function {
                self.calls += 1;
                callees.push(target);
            }
        }
    }
}

impl Split {
    pub const NONE: Split = Split {
        own: Measures::NONE,
        library: Measures::NONE,
    };

    /// `library` says how the names of the library's functions begin.
    pub fn add(&mut self, file: &[u8], library: &[&str]) {
        self.own.add(file, library, false);
        self.library.add(file, library, true);
    }
}

fn code_of(file: &[u8], symbol: Symbol) -> &[u8] {
    file.get(symbol.start..symbol.start + symbol.size)
        .expect("the code is in the file")
}

fn number(file: &[u8], at: usize, size: usize) -> u64 {
    let mut value = 0u64;
    for &byte in file
        .get(at..at + size)
        .expect("the number is there")
        .iter()
        .rev()
    {
        value = value << 8 | byte as u64;
    }
    value
}

/// Where a section's header is.
fn section(file: &[u8], index: usize) -> usize {
    number(file, 0x28, 8) as usize + 64 * index
}

fn symbols_in(file: &[u8], library: &[&str]) -> Vec<Symbol> {
    let mut symbols = Vec::new();
    for index in 0..number(file, 0x3C, 2) as usize {
        let header = section(file, index);
        if number(file, header + 4, 4) == 2 {
            add_symbols(file, header, library, &mut symbols);
        }
    }
    symbols
}

fn add_symbols(file: &[u8], table: usize, library: &[&str], out: &mut Vec<Symbol>) {
    let names = section(file, number(file, table + 0x28, 4) as usize);
    let names = number(file, names + 0x18, 8) as usize;
    let (first, size) = (number(file, table + 0x18, 8), number(file, table + 0x20, 8));

    for index in 1..size / 24 {
        let entry = (first + 24 * index) as usize;
        if number(file, entry + 4, 1) as u8 & 15 == FUNCTION {
            let home = section(file, number(file, entry + 6, 2) as usize);
            let address = number(file, entry + 8, 8);
            let start = address - number(file, home + 0x10, 8) + number(file, home + 0x18, 8);
            let name = name_at(file, names + number(file, entry, 4) as usize);
            out.push(Symbol {
                kind: kind_of(name),
                is_standard: library.iter().any(|it| name.starts_with(it.as_bytes())),
                address,
                start: start as usize,
                size: number(file, entry + 16, 8) as usize,
            });
        }
    }
}

fn name_at(file: &[u8], start: usize) -> &[u8] {
    let mut end = start;
    while number(file, end, 1) != 0 {
        end += 1;
    }
    file.get(start..end).expect("the name is there")
}

fn kind_of(name: &[u8]) -> Kind {
    if name == b"app::main" {
        Kind::Main
    } else if name.starts_with(b"_table") {
        Kind::TableRoutine
    } else if name.starts_with(b"_") || name.starts_with(b"rattle_") || name.ends_with(b".thunk") {
        Kind::Other
    } else {
        Kind::Function
    }
}
