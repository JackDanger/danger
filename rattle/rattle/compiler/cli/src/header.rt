// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses a file that another compiler wrote, or one of another kind.

use crate::disk::damaged;
use crate::source_hash::SOURCE_HASH;
use file_header::Header;
use link_versions::Versions;

#[derive(Clone, Copy)]
pub enum Kind {
    Interface,
    CodegenInterface,
    Mir,
    /// A crate's bodies, or those that it exports.
    Bodies,
    Object,
    /// Contracts, a theorem, or a file beside them.
    Proof,
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Interface => "interface",
            Kind::CodegenInterface => "codegen-interface",
            Kind::Mir => "mir",
            Kind::Bodies => "bodies",
            Kind::Object => "object",
            Kind::Proof => "proof",
        }
    }
}

pub fn new(kind: Kind, versions: Versions) -> Vec<u8> {
    let header = Header {
        compiler: SOURCE_HASH,
        kind: kind.name().as_bytes(),
    };
    let mut file = header.to_bytes();
    file_header::push_versions(&mut file, &versions.into_bytes());
    file
}

/// Returns the file's versions, and what follows its header.
pub fn check<'a>(path: &str, file: &'a [u8], kind: Kind) -> Result<(Versions, &'a [u8]), String> {
    let Some((header, rest)) = Header::split(file) else {
        return Err(damaged(path));
    };
    if header.compiler != SOURCE_HASH {
        return Err(format!(
            "error: {path} was written by another version of the compiler; build it again"
        ));
    }
    if header.kind != kind.name().as_bytes() {
        return Err(wrong_kind(path, header.kind, kind));
    }

    split_versions(rest).ok_or_else(|| damaged(path))
}

fn split_versions(bytes: &[u8]) -> Option<(Versions, &[u8])> {
    let (encoded, rest) = file_header::split_versions(bytes)?;
    Some((Versions::from_bytes(encoded)?, rest))
}

fn wrong_kind(path: &str, found: &[u8], expected: Kind) -> String {
    match std::str::from_utf8(found) {
        Ok(found) => format!(
            "error: {path} is the wrong kind of file: expected `{}`, found `{found}`",
            expected.name()
        ),
        Err(_) => damaged(path),
    }
}
