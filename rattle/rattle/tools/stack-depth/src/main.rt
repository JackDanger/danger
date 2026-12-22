// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `stack_depth CRATE BYTES LIST MIR.. -- OBJECT..` checks that a program's stack is bounded.
//!
//! `README.md` says what that means.

#![targets("x86_64-linux")]
#![total(derives)]

mod components;
mod depth;
mod frames;
mod graph;
mod owned;

use base::ItemId;
use codegen::Unit;
use depth::{Cycle, Measured};
use frames::Frames;
use graph::Error;
use limits::CompilationConfig;
use mir_library::Foreign;
use object::Object;
use pool::Pool;
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Write};
use std::process::ExitCode;

const USAGE: &str = "usage: stack_depth CRATE BYTES LIST MIR.. -- OBJECT..";

#[unconfined]
fn main() -> ExitCode {
    let Ok(mut arguments) = std::env::try_args() else {
        print("error: can't read the arguments as UTF-8");
        return ExitCode::FAILURE;
    };
    arguments.next();
    let words: Vec<String> = arguments.collect();

    match run(&words) {
        Ok(()) => ExitCode::SUCCESS,
        Err(errors) => {
            print(&errors);
            ExitCode::FAILURE
        }
    }
}

#[unconfined]
fn print(text: &str) {
    // If this can't be written, the status still says how the check went.
    let _ = io::stderr().write_all(format!("{text}\n").as_bytes());
}

#[unconfined]
fn run(words: &[String]) -> Result<(), String> {
    let [name, limit, list, files @ ..] = words else {
        return Err(String::from(USAGE));
    };
    let limit: u64 = limit
        .parse()
        .map_err(|_| format!("error: {limit} isn't a number of bytes"))?;
    let text = String::from_utf8(read(list)?).map_err(|_| damaged(list))?;

    let (mut units, mut objects, mut are_objects) = (Vec::new(), Vec::new(), false);
    let (pool, mut limits) = (Pool::new(1), CompilationConfig::default());
    for path in files {
        if path.as_str() == "--" {
            are_objects = true;
            continue;
        }
        let file = read(path)?;
        let (found, rest) = limits_and_contents(&file).ok_or_else(|| damaged(path))?;
        if !units.is_empty() && !found.is_same(limits) {
            return Err(format!(
                "error: {path} was built with other limits than the files before it"
            ));
        }
        limits = found;

        if are_objects {
            let rest = object::without_listing(rest).ok_or_else(|| damaged(path))?;
            objects.push(Object::from_bytes(rest, &pool).ok_or_else(|| damaged(path))?);
        } else {
            let (unit, _): (Unit, Foreign) = encoding::from_bytes(rest).map_err(|_| damaged(path))?;
            units.push(unit);
        }
    }

    let main = ItemId::root(name).child("main");
    check(&units, limits, &Frames::new(&objects), main, &text, limit)
}

fn limits_and_contents(file: &[u8]) -> Option<(CompilationConfig, &[u8])> {
    let (_, rest) = file_header::Header::split(file)?;
    let (_, rest) = file_header::split_versions(rest)?;
    codegen::split_limits(rest)
}

#[unconfined]
fn check<'a>(
    units: &'a [Unit],
    limits: CompilationConfig,
    frames: &Frames,
    main: ItemId,
    list: &'a str,
    limit: u64,
) -> Result<(), String> {
    let turns = parse_list(list)?;
    let nodes = graph::build(units, limits, frames, main).map_err(explain)?;
    let measured = depth::measure(&nodes, &turns);
    report(&measured, &turns, limit)
}

#[unconfined]
fn read(path: &str) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|error| format!("error: can't read {path}: {error}"))
}

fn damaged(path: &str) -> String {
    format!("error: {path} is damaged, or is the wrong kind of file")
}

fn explain(error: Error) -> String {
    let reason = match error {
        Error::MissingFunction => String::from("a function has no MIR and isn't foreign"),
        Error::UnknownFrame => String::from("a function has no unoptimized code in the objects"),
        Error::BadType(error) => format!("a type or an impl can't be worked out ({error:?})"),
        Error::Unsupported => String::from("the MIR opens a `dyn`"),
        Error::TooManyInstances => String::from("there are too many instances"),
    };
    format!("error: can't follow the program's calls, since {reason}")
}

fn parse_list(text: &str) -> Result<BTreeMap<Cycle<'_>, u64>, String> {
    let mut turns = BTreeMap::new();

    for line in text.lines() {
        if line.is_empty() || line.starts_with("#") {
            continue;
        }
        let mut fields = line.split_whitespace();
        let Some(Ok(count)) = fields.next().map(|it| it.parse()) else {
            return Err(format!(
                "error: this line of the list doesn't start with a number: {line}"
            ));
        };
        let mut cycle: Cycle<'_> = fields.collect();
        cycle.sort();
        turns.insert(cycle, count);
    }
    Ok(turns)
}

#[unconfined]
fn report(
    measured: &Measured<'_>,
    turns: &BTreeMap<Cycle<'_>, u64>,
    limit: u64,
) -> Result<(), String> {
    let mut errors = Vec::new();
    for cycle in &measured.cycles {
        if !turns.contains_key(cycle) {
            errors.push(format!(
                "error: make this recursion a loop, or list it with its bound: {}",
                cycle.join(" ")
            ));
        }
    }
    for cycle in turns.keys() {
        if !measured.cycles.contains(cycle) {
            errors.push(format!(
                "error: remove this line of the list, which is no cycle: {}",
                cycle.join(" ")
            ));
        }
    }

    let mut path = String::from("note: the deepest stack, with the bytes from each call down:");
    for (name, bytes) in &measured.deepest {
        path.push_str(&format!("\n  {bytes} {name}"));
    }
    print(&path);

    if measured.deepest.first().is_some_and(|it| it.1 > limit) {
        errors.push(format!("error: the deepest stack is over {limit} bytes"));
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}
