// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `simplify` keeps of a function when a step fails doesn't depend on earlier functions.

use o3_sources::Builder;
use simplify::PHIS;

const START: &str = "#![dialect(Rust)]
#[inline(never)] fn g(k: u64) -> u64 { k.rotate_left(3) }
fn main() -> u8 { f(g(1)) as u8 }
#[inline(never)] fn f(x: u64) -> u64 {
";

const LOOP: &str = "let (mut i, mut a, mut b, mut c) = (0u64, x, x, x);
while i < x { a = g(b); b = g(c); c = g(a); i += 1; }
";

const VARIABLES: usize = 64;

fn main() {
    let most = PHIS / VARIABLES;
    let samples = [
        ("room to spare", merges(most / 4)),
        ("no room", merges(most + 1)),
        ("short", merges(3)),
    ];
    let (mut forward, mut backward) = (Builder::new(1), Builder::new(1));
    let (mut first, mut second) = (Vec::new(), Vec::new());
    for index in 0..samples.len() {
        first.push(forward.executable(&samples[index].1));
        second.push(backward.executable(&samples[samples.len() - 1 - index].1));
    }
    second.reverse();
    assert!(first == second, "both orders give the same code");

    for ((name, _), (_, notes)) in samples.iter().zip(&first) {
        println!("{name}:");
        for note in notes.iter().filter(|it| it.contains("simplif")) {
            println!("  {note}");
        }
    }
}

/// After each branch, all variables merge.
fn merges(branches: usize) -> String {
    let mut text = String::from(START);
    for v in 0..VARIABLES {
        text.push_str(&format!("let mut v{v} = g({v});"));
    }
    for branch in 0..branches {
        add_branch(&mut text, branch);
    }
    text.push_str(LOOP);
    text.push_str("a ^ b ^ c");
    for v in 0..VARIABLES {
        text.push_str(&format!(" ^ v{v}"));
    }
    text.push_str(" }");
    text
}

fn add_branch(text: &mut String, branch: usize) {
    text.push_str(&format!("if g({branch}) == x {{ v0 = g(v0);"));
    for v in 0..VARIABLES {
        let next = (v + 1) % VARIABLES;
        text.push_str(&format!("v{v} ^= v{next};"));
    }
    text.push_str("}");
}
