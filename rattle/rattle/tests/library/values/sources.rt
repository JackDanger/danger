// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::error::Error;
use std::fmt::{self, Display, Formatter};
use std::num::ParseIntError;

#[derive(Debug)]
enum Failure {
    Port(ParseIntError),
    Startup(Box<dyn Error>),
}

impl Display for Failure {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Failure::Port(_) => "bad port",
            Failure::Startup(_) => "can't start",
        })
    }
}

impl Error for Failure {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Failure::Port(error) => Some(error),
            Failure::Startup(error) => Some(error.as_ref()),
        }
    }
}

fn has_source<E: Error>(error: E) -> bool {
    error.source().is_some()
}

fn main() {
    let port = Failure::Port("x".parse::<u16>().unwrap_err());
    let failure = Failure::Startup(Box::new(Box::new(port)));

    let mut next: Option<&dyn Error> = Some(&failure);
    while let Some(error) = next {
        println!("{error}: {error:?} {}", has_source(error));
        next = error.source();
    }
}
