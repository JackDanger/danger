// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A dev build over the optimized library. The executable goes in the folder that the argument names.

use pool::Pool;
use program_corpus::{Way, build, worker, written};

fn main() {
    let Some(folder) = std::env::args().nth(1) else {
        return;
    };
    let (pool, mut workers) = (Pool::new(1), vec![worker()]);

    for program in &written(&pool) {
        if program.name.as_str() != "queue" {
            continue;
        }
        let with = build(program, Way::OverOptimizedLibrary, &mut workers, &pool);
        let is_written = match &with {
            Some(bytes) => std::fs::write(&format!("{}/queue-dev", folder), bytes).is_ok(),
            None => false,
        };
        println!("queue-dev: {}", is_written);

        let without = build(program, Way::OverOptimizedLibrary, &mut Vec::new(), &pool);
        let differs = without.is_some() && with != without;
        println!("with no worker for the library: other code {}", differs);
    }
}
