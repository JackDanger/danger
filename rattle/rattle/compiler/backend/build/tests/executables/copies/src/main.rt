// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declaring no copy meets every contract, so this checks that O3's proved link declares some. Its
//! executables go in the folder that the argument names.

mod pointers;

use backend::{Config, Scope};
use pool::Pool;
use program_corpus::{Way, build, exposed, input_of, with_many_parts, worker};

const SLOTS: &str = "_declare_copy.shortcut";

fn main() {
    let Some(folder) = std::env::args().nth(1) else {
        return;
    };
    let (pool, mut workers) = (Pool::new(1), vec![worker()]);
    let program = exposed(&pool).expect("it compiles");

    let way = Way::AtOnce(Scope::WholeProgram);
    let bytes = build(&program, way, &mut workers, &pool).expect("it builds");
    println!("copies: {}", occurrences(&bytes, SLOTS.as_bytes()));

    let is_written = std::fs::write(&format!("{folder}/exposed"), &bytes).is_ok();
    println!("written: {is_written}");

    pointers::check(&folder, &mut workers, &pool);

    for program in with_many_parts(&pool) {
        let o3 = Config::o3(Scope::WholeProgram);
        let built = backend::build(input_of(&program), o3, &mut workers, &pool).expect("it builds");
        let (name, bytes) = (&program.name, built.bytes.to_vec());
        let by_link = built
            .fallbacks
            .iter()
            .filter(|it| it.cause.pass == "the link");
        let copies = occurrences(&bytes, SLOTS.as_bytes());
        let is_written = std::fs::write(&format!("{folder}/{name}"), &bytes).is_ok();
        println!("{name}: copies {copies}, notes {}, written {is_written}", by_link.count());
    }
}

fn occurrences(bytes: &[u8], part: &[u8]) -> usize {
    let mut count = 0;
    for start in 0..bytes.len() {
        count += bytes[start..].starts_with(part) as usize;
    }
    count
}
