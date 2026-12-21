// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sizes of whole programs' executables.

use o3_worker::Worker;
use backend::Scope;
use pool::Pool;
use program_corpus::{CORE, Program, STANDARD, Way, build, fixed, larger, worker, written};

/// How the names of this function's instances begin. They have two callers and are only called
/// directly, and each needs a thunk if it is pointed to.
const CALLED_DIRECTLY: &str = "app::count#";

/// What the executables have between them.
#[derive(Clone, Copy)]
struct Sizes {
    built: u64,
    /// The bytes of code, with the runtime's, and all the others.
    code: u64,
    rest: u64,
    symbols: u64,
    own: Functions,
    library: Functions,
    /// Whether `CALLED_DIRECTLY` has an instance, and whether one has a thunk.
    has_instance: bool,
    has_thunk: bool,
}

#[derive(Clone, Copy)]
struct Functions {
    count: u64,
    /// Those that are longer than a method which was emptied.
    filled: u64,
    bytes: u64,
    thunks: u64,
}

/// The most that the fixed programs may have of some measures, each with its place among them.
const CEILINGS: [(&str, usize, u64); 3] = [
    ("own bytes", 0, 77300),
    ("own thunks", 1, 19),
    ("runtime bytes a file", 4, 40000),
];

/// The most of `core`'s functions with code that they may keep. It is about twice what is usual.
const CORE_FUNCTIONS: u64 = 22;

/// The same with the emptied methods, of which `NonZero`'s constants bring 36 to each program.
const ALL_CORE_FUNCTIONS: u64 = 210;

const EMPTY_BYTES: u64 = 2;

const IS_CODE: usize = 4;

const SYMBOL_TABLE: usize = 2;

const FUNCTION: usize = 2;

impl Functions {
    const NONE: Functions = Functions {
        count: 0,
        filled: 0,
        bytes: 0,
        thunks: 0,
    };
}

impl Sizes {
    const NONE: Sizes = Sizes {
        built: 0,
        code: 0,
        rest: 0,
        symbols: 0,
        own: Functions::NONE,
        library: Functions::NONE,
        has_instance: false,
        has_thunk: false,
    };

    /// The symbol table's names end in a zero byte, and nothing else looks like them.
    fn add(&mut self, file: &[u8], library: &[&str]) {
        self.built += 1;
        let code = code_bytes(file);
        self.code += code;
        self.rest += file.len() as u64 - code;
        self.add_symbols(file, library);
        for name in file.split(|byte| *byte == 0) {
            let is_thunk = name.ends_with(b".thunk");
            let is_instance = name.starts_with(CALLED_DIRECTLY.as_bytes());
            self.has_instance |= is_instance && !is_thunk;
            self.has_thunk |= is_instance && is_thunk;
        }
    }

    fn add_symbols(&mut self, file: &[u8], library: &[&str]) {
        let sections = number(file, 0x28, 8);
        for index in 0..number(file, 0x3C, 2) {
            let header = sections + 64 * index;
            if number(file, header + 4, 4) != SYMBOL_TABLE {
                continue;
            }
            let names = number(
                file,
                sections + 64 * number(file, header + 0x28, 4) + 0x18,
                8,
            );
            for entry in 1..number(file, header + 0x20, 8) / 24 {
                let at = number(file, header + 0x18, 8) + 24 * entry;
                let name = name_at(file, names + number(file, at, 4));
                self.symbols += 1;
                if number(file, at + 4, 1) & 15 == FUNCTION && !is_runtime(name) {
                    let to = if library.iter().any(|it| name.starts_with(it.as_bytes())) {
                        &mut self.library
                    } else {
                        &mut self.own
                    };
                    let bytes = number(file, at + 16, 8) as u64;
                    to.count += 1;
                    to.filled += (bytes > EMPTY_BYTES) as u64;
                    to.bytes += bytes;
                    to.thunks += name.ends_with(b".thunk") as u64;
                }
            }
        }
    }

    /// The own functions' bytes and thunks, the library's bytes for each function and thunks for
    /// each thousand, the runtime's bytes in each file, and other bytes for each symbol.
    fn measures(self) -> [u64; 6] {
        let each = |part: u64, whole: u64| part.checked_div(whole).unwrap_or(0);
        let runtime = self.code - self.own.bytes - self.library.bytes;
        [
            self.own.bytes,
            self.own.thunks,
            each(self.library.bytes, self.library.count),
            each(1000 * self.library.thunks, self.library.count),
            each(runtime, self.built),
            each(self.rest, self.symbols),
        ]
    }

    fn show(self, name: &str) {
        eprintln!(
            "{}: built {} code {} rest {} measures {:?}",
            name,
            self.built,
            self.code,
            self.rest,
            self.measures()
        );
    }
}

/// The size of the sections that can be run.
fn code_bytes(file: &[u8]) -> u64 {
    let mut bytes = 0;
    for index in 0..number(file, 0x3C, 2) {
        let header = number(file, 0x28, 8) + 64 * index;
        if number(file, header + 8, 8) & IS_CODE != 0 {
            bytes += number(file, header + 0x20, 8) as u64;
        }
    }
    bytes
}

fn number(file: &[u8], at: usize, size: usize) -> usize {
    let mut value = 0;
    for index in 0..size {
        value |= (file[at + index] as usize) << (8 * index);
    }
    value
}

fn name_at(file: &[u8], start: usize) -> &[u8] {
    let mut end = start;
    while file[end] != 0 {
        end += 1;
    }
    &file[start..end]
}

fn is_runtime(name: &[u8]) -> bool {
    name.starts_with(b"_") || name.starts_with(b"rattle_")
}

pub fn check(pool: &Pool) {
    let mut workers = vec![worker()];
    let whole = Way::AtOnce(Scope::WholeProgram);
    let sizes = measure(&fixed(pool), &CORE, whole, &mut workers, pool);
    sizes.show("fixed");
    println!("fixed: built {}", sizes.built);
    let found = sizes.measures();
    for (what, index, bound) in CEILINGS {
        let holds = found[index] <= bound;
        println!("fixed: {} at most {}: {}", what, bound, holds);
    }
    let count = sizes.library.filled;
    eprintln!("fixed: core has {} functions", count);
    let holds = count <= CORE_FUNCTIONS;
    println!(
        "fixed: functions of core at most {}: {}",
        CORE_FUNCTIONS, holds
    );
    let holds = sizes.library.count <= ALL_CORE_FUNCTIONS;
    println!(
        "fixed: with the emptied ones at most {}: {}",
        ALL_CORE_FUNCTIONS, holds
    );

    // These change with the standard library, so their sizes are only shown.
    let mut programs = written(pool);
    programs.append(&mut larger(pool));
    for (name, way) in [("whole", whole), ("separate", Way::Separately)] {
        let sizes = measure(&programs, &STANDARD, way, &mut workers, pool);
        sizes.show(name);
        println!("{}: built {}", name, sizes.built);
        show_function(name, sizes);
    }
}

fn show_function(name: &str, sizes: Sizes) {
    println!(
        "{}: {} code {}, thunk {}",
        name, CALLED_DIRECTLY, sizes.has_instance, sizes.has_thunk
    );
}

fn measure(
    programs: &[Program],
    library: &[&str],
    way: Way,
    workers: &mut Vec<Worker>,
    pool: &Pool,
) -> Sizes {
    let mut sizes = Sizes::NONE;
    for program in programs {
        if let Some(file) = build(program, way, workers, pool) {
            sizes.add(&file, library);
        }
    }
    sizes
}
