// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `rattle_format FILE..` formats each file in place.

#![targets("x86_64-linux")]
#![total(derives)]

use base::SourceFile;
use format::Error;
use std::fs;
use std::io::{self, Write};
use std::process::ExitCode;

#[unconfined]
fn main() -> ExitCode {
    let Ok(mut arguments) = std::env::try_args() else {
        return fail("can't read the arguments as UTF-8");
    };
    arguments.next();
    let paths: Vec<String> = arguments.collect();
    if paths.is_empty() || paths[0].starts_with("--") {
        return fail("usage: rattle_format FILE..");
    }
    format_all(&paths)
}

#[unconfined]
fn format_all(paths: &[String]) -> ExitCode {
    let mut status = ExitCode::SUCCESS;
    for path in paths {
        if let Err(reason) = format_file(path) {
            status = fail(&format!("{path}: {reason}"));
        }
    }
    status
}

#[unconfined]
fn format_file(path: &str) -> Result<(), String> {
    let text = fs::read_to_string(path).map_err(|error| format!("{error}"))?;
    let source = SourceFile::new(text).map_err(|_| String::from("it is too large"))?;

    match format::format(&source) {
        Ok(output) if output.as_str() == source.as_str() => Ok(()),
        Ok(output) => fs::write(path, output.as_str().as_bytes()).map_err(
            |error| format!("{error}"),
        ),
        Err(
            Error::Syntax {
                origin,
                span,
                error,
            },
        ) => Err(format!(
            "line {}: syntax error ({error:?})",
            source.line(origin, span)
        )),
        Err(Error::OutputTooLarge) => Err(String::from("it would become too large")),
        Err(Error::WouldChangeProgram) => Err(String::from("formatting would change the program")),
    }
}

#[unconfined]
fn fail(message: &str) -> ExitCode {
    // If this can't be written, the status still says that something failed.
    let _ = io::stderr().write_all(format!("error: {message}\n").as_bytes());
    ExitCode::FAILURE
}
