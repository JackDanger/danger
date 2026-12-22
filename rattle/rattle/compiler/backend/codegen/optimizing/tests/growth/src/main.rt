// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No pass gives up on a function of each kind at these sizes. A change that lifts a limit raises
//! its bound here, as far as the test stays quick.

mod kinds;

use o3_sources::Builder;

const BOUNDS: [(&str, fn(usize) -> String, usize); 10] = [
    ("branches", kinds::branches, 16000),
    ("branches before a loop", kinds::branches_and_loop, 8000),
    ("checked indexes", kinds::indexes, 4000),
    ("values live across branches", kinds::live_values, 3000),
    ("nested merges", kinds::nested_merges, 400),
    ("loops", kinds::loops, 800),
    ("match arms", kinds::arms, 16000),
    ("nested enums", kinds::nested_enums, 24),
    ("variants", kinds::variants, 8000),
    ("instances behind a dyn", kinds::exposed, 16000),
];

fn main() {
    let mut builder = Builder::new(2);
    for (name, kind, bound) in BOUNDS {
        let notes = builder.whole(&kind(bound));
        assert!(notes.is_empty(), "{}: {}", name, notes.join("; "));
        println!("ok: {bound} {name}");
    }
}
