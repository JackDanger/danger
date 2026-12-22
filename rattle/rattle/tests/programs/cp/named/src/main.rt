// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies the file that its first argument names to the one that its second names. It claims only that it opens
//! no others, even if it is killed.

use std::env::{self, Args};
use std::fs::File;
use std::fs::logged::Logged;
use std::io;

fn is_path(text: &[u8]) -> bool
    ensures { result ≡ true → specs.IsPath text.now }
{
    let mut rest = text;
    while let [first, others @ ..] = rest {
        if *first == 0 {
            return false;
        }
        rest = others;
    }
    text.len() < 4096
}

fn next_path(arguments: &mut Args) -> Option<String>
    ensures { specs.TakesPath arguments.old result arguments.new }
{
    let bytes = arguments.next_bytes()?;
    if !is_path(bytes) {
        return None;
    }
    let Ok(path) = String::from_utf8(bytes.to_vec()) else {
        return None;
    };
    Some(path)
}

/// A `File`'s ghost can depend on this function's ghosts, but not on its arguments.
fn copy(source: String, target: String) -> io::Result<()>
    ghost paths: { specs.Paths }
    requires { specs.ArePaths paths source target }
    always io { specs.Kept (specs.OpensOnly paths) io.log }
{
    let mut from = File::open(source)?;
    let mut to = File::create(target)?;
    let mut buffer = [0; 4096];
    loop {
        let count = from.read(&mut buffer)?;
        if count == 0 {
            to.close()?;
            return Ok(());
        }

        let mut bytes = buffer.split_at(count).0;
        while bytes.len() > 0 {
            let written = to.write(bytes)?;
            bytes = bytes.split_at(written).1;
        }
    }
}

/// Its proof picks `paths`.
fn copy_between(source: String, target: String) -> io::Result<()>
    requires { specs.IsPath source × specs.IsPath target }
    always io { specs.Kept (specs.OpensOnly (source, target)) io.log }
{
    copy(source, target)
}

fn main() -> u8
    always io { specs.Kept (specs.OpensOnly (specs.paths_in this-call.inputs.arguments)) io.log }
{
    let mut arguments = env::args();
    let Some(_program) = arguments.next_bytes() else {
        return 2;
    };
    let Some(source) = next_path(&mut arguments) else {
        return 2;
    };
    let Some(target) = next_path(&mut arguments) else {
        return 2;
    };
    match copy_between(source, target) {
        Ok(()) => 0,
        Err(_) => 1,
    }
}
