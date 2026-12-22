// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a program for each way in which source can nest or chain, to the given depth.

#![targets("x86_64-linux")]
#![total]

mod shapes;

use shapes::{BODIES, CRATES, IN_FUNCTION, REFUSED, SUPPORT};
use std::process::ExitCode;

const USAGE: &str = "usage: deep FOLDER DEPTH";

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
    let [_, folder, depth] = words else {
        return None;
    };
    let depth = depth.parse::<u32>().ok()?;

    let accepted = format!("{folder}/accepted");
    write_all(&accepted, BODIES, IN_FUNCTION, depth)?;
    write_all(&accepted, CRATES, "$SHAPE", depth)?;
    write_all(&format!("{folder}/refused"), REFUSED, "$SHAPE", depth)
}

#[unconfined]
#[partial]
fn write_all(prefix: &str, shapes: &str, around: &str, depth: u32) -> Option<()> {
    for line in shapes.lines() {
        let (marked, shape) = line.split_once(": ")?;
        let (name, depth) = match marked.strip_suffix("*") {
            Some(name) => (name, depth / 4),
            None => (marked, depth),
        };

        let text = format!(
            "{SUPPORT}{}\n",
            around.replace("$SHAPE", &expand(shape, depth))
        );
        std::fs::write(&format!("{prefix}_{name}.rt"), text.as_bytes()).ok()?;
    }
    Some(())
}

#[partial]
fn expand(shape: &str, depth: u32) -> String {
    let mut text = String::new();
    for part in shape.replace("$N", &depth.to_string()).split("»") {
        let (once, repeated) = part.split_once("«").unwrap_or((part, ""));
        text.push_str(once);
        repeat(repeated, depth, &mut text);
    }
    text
}

#[partial]
fn repeat(part: &str, count: u32, text: &mut String) {
    for index in 0..count {
        let numbered = part.replace("$I", &index.to_string());
        text.push_str(&numbered.replace("$J", &(index + 1).to_string()));
    }
}
