// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `realign ALIGNMENT INPUT OUTPUT` copies an object, with larger alignments than source can ask for.

#![targets("x86_64-linux")]
#![total]

use base::ItemIndex;
use file_header::Header;
use limits::CompilationConfig;
use object::{Contents, Data, Definition, Object};
use pool::Pool;
use std::process::ExitCode;

const WIDE: u64 = 8192;

#[unconfined]
#[partial]
fn main() -> ExitCode {
    match run() {
        Some(()) => ExitCode::SUCCESS,
        None => ExitCode::FAILURE,
    }
}

#[unconfined]
#[partial]
fn run() -> Option<()> {
    let mut arguments = std::env::args().skip(1);
    let widest = arguments.next()?.parse().ok()?;
    let file = std::fs::read(&arguments.next()?).ok()?;

    let pool = Pool::new(1);
    let (header, rest) = Header::split(&file)?;
    let (versions, contents) = file_header::split_versions(rest)?;
    let size = encoding::to_bytes(&CompilationConfig::default()).len();
    let (limits, rest) = contents.split_at_checked(size)?;
    let object = Object::from_bytes(object::without_listing(rest)?, &pool)?;

    let mut definitions = Vec::new();
    for batch in object.batches() {
        for definition in batch.definitions() {
            definitions.push(realigned(definition, widest));
        }
    }

    let object = Object::new(definitions, object.imports().to_vec());
    let mut out = header.to_bytes();
    file_header::push_versions(&mut out, versions);
    out.extend_from_slice(limits);
    out.append(&mut object.to_file(&ItemIndex::new(), &pool).ok()?.concat());
    std::fs::write(&arguments.next()?, out.as_slice()).ok()
}

fn realigned(definition: &Definition, widest: u64) -> Definition
    total_if { bounds-end }
    panics_only_if { ⊤ }
{
    let name = definition.declaration().name().as_str();
    let align = if name.contains("WIDEST_") {
        widest
    } else if name.contains("WIDE_") {
        WIDE
    } else {
        return definition.clone();
    };

    let data = |it: &Data| Data::from_rope(it.bytes().clone(), it.pointers().to_vec(), align);
    let contents = match definition.contents() {
        Contents::Constant(value) => Contents::Constant(data(value)),
        Contents::Variable(value) => Contents::Variable(data(value)),
        Contents::Zeroed(size, _) => Contents::Zeroed(*size, align),
        Contents::ThreadLocal(size, _) => Contents::ThreadLocal(*size, align),
        other => other.clone(),
    };
    Definition::new(definition.declaration().clone(), contents)
}
