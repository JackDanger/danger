// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a large program with generics, closures and borrows, for benchmarks.
//!
//! Each module has the same types and generic functions, which makes a compiler's branches easier to
//! predict than in real code. The other half of a module is statements in a random order.

#![targets("x86_64-linux")]
#![total]

mod templates;

use std::process::ExitCode;
use templates::{MODULE, ROOT, STATEMENTS};

const USAGE: &str = "usage: generate FOLDER MODULES ROUNDS";

const FUNCTIONS_PER_MODULE: u64 = 8;

#[unconfined]
#[partial]
fn main() -> ExitCode {
    let words: Vec<String> = std::env::args().collect();
    if generate(&words).is_none() {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

#[unconfined]
#[partial]
fn generate(words: &[String]) -> Option<()> {
    let [_, folder, modules, rounds] = words else {
        return None;
    };
    let modules = u64::from(modules.parse::<u16>().ok()?).max(2);
    let rounds = rounds.parse::<u32>().ok()?;

    let mut random = Random { state: 1 };
    for index in 0..modules {
        let other = index
            .wrapping_add(1)
            .wrapping_add(random.below(modules.saturating_sub(1)))
            .checked_rem(modules)?;
        let text = fill(&module(&mut random), other, &mut random);
        write(&format!("{folder}/module{index}.rt"), &text);
    }
    write(&format!("{folder}/main.rt"), &root(modules, rounds));
    Some(())
}

/// `main` calls every module, `rounds` times.
#[unconfined]
#[partial]
fn root(modules: u64, rounds: u32) -> String {
    let mut declarations = String::new();
    let mut calls = String::new();
    for index in 0..modules {
        declarations.push_str(&format!("mod module{index};\n"));
        calls.push_str(&format!("        total = module{index}::run(total);\n"));
    }

    format!(
        "{declarations}\n{ROOT}\nfn main() -> u8 {{\n    let mut total = 1;\n    let mut round: u32 = 0;\n    \
         while round < {rounds} {{\n{calls}        round += 1;\n    }}\n    (total % 100) as u8\n}}\n"
    )
}

#[partial]
fn module(random: &mut Random) -> String {
    let mut text = String::from(MODULE);
    let mut calls = String::new();

    for index in 0..FUNCTIONS_PER_MODULE {
        text.push_str(&format!(
            "\nfn scenario{index}(seed: u32) -> u32 {{\n    let mut total = mix(seed, $N);\n"
        ));
        for _ in 0..random.below(5).wrapping_add(2) {
            let choice = random.below(STATEMENTS.len() as u64);
            text.push_str(
                STATEMENTS
                    .get(choice as usize)
                    .expect("the choice is in range"),
            );
        }
        text.push_str("    total\n}\n");
        calls.push_str(&format!(
            "    total = mix(total, scenario{index}(total));\n"
        ));
    }

    format!("{text}\npub fn run(mut total: u32) -> u32 {{\n{calls}    total\n}}\n")
}

#[partial]
fn fill(template: &str, other: u64, random: &mut Random) -> String {
    let named = template.replace("$OTHER", &format!("module{other}"));
    let mut text = String::new();
    for part in named.split("$N") {
        if !text.is_empty() {
            text.push_str(&random.below(98).wrapping_add(2).to_string());
        }
        text.push_str(part);
    }
    text
}

#[unconfined]
#[partial]
fn write(path: &str, text: &str) {
    std::fs::write(path, text.as_bytes()).expect("can't write a file");
}

/// A linear congruential generator, with the constants of Knuth's MMIX.
#[derive(Drop)]
struct Random {
    state: u64,
}

impl Random {
    #[partial]
    fn below(&mut self, bound: u64) -> u64 {
        self.state = self
            .state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.state >> 33).checked_rem(bound).unwrap_or(0)
    }
}
