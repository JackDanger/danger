// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `frames EXECUTABLE RECORDS > COPY` prints a copy of an executable that describes its inlined frames.

#![targets("x86_64-linux")]
#![dialect(Rust)]

mod bytes;
mod dwarf;
mod elf;

use dwarf::Dwarf;
use elf::Elf;
use frame_records::Record;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let outcome = match &arguments[..] {
        [executable, records] => run(executable, records),
        _ => Err(String::from("usage: frames EXECUTABLE RECORDS > COPY")),
    };

    match outcome {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("error: {message}");
            ExitCode::FAILURE
        }
    }
}

fn run(executable: &str, records: &str) -> Result<(), String> {
    let file = read(executable)?;
    let Some(elf) = Elf::read(&file) else {
        return Err(format!("{executable} isn't an ELF file with symbols"));
    };
    if elf.has_section(".debug_info") {
        return Err(format!("{executable} already has DWARF"));
    }

    let Some(all) = Record::all_in(&read(records)?) else {
        return Err(format!("{records} has a damaged record"));
    };
    let Some(dwarf) = describe(&elf, &all) else {
        return Err(format!("{records} has no record of code in {executable}"));
    };

    let (copy, mut out) = (elf.with_sections(&dwarf.sections()), io::stdout());
    out.write_all(&copy)
        .and_then(|_| out.flush())
        .map_err(|error| format!("can't print the copy: {error}"))
}

/// `None` if no function has a record.
fn describe<'a>(elf: &Elf<'_>, records: &'a [Record]) -> Option<Dwarf<'a>> {
    // Each crate makes its own instances, so several functions may have one name.
    let mut by_name: BTreeMap<&str, Vec<&'a Record>> = BTreeMap::new();
    for record in records {
        let name = record.frames[0].function.as_str();
        by_name.entry(name).or_default().push(record);
    }

    let (mut dwarf, mut named, mut described) = (Dwarf::new(), BTreeSet::new(), BTreeSet::new());
    for function in &elf.functions {
        let Some(candidates) = by_name.get(&function.name) else {
            continue;
        };
        named.insert(function.name);

        let found = candidates
            .iter()
            .find(|it| it.code.is_at_start_of(function.code));
        if let Some(record) = found {
            dwarf.add(function.address, record);
            described.insert(function.name);
        }
    }

    if described.len() < named.len() {
        let count = named.len() - described.len();
        eprintln!("warning: {count} functions are left out, since their code isn't what was recorded");
    }
    (!described.is_empty()).then_some(dwarf)
}

fn read(path: &str) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|error| format!("can't read {path}: {error}"))
}
