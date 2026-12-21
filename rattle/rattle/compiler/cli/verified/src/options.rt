// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The command line.

ghost { from Rattle.verified.specs.Streams use IsMirStep, mir };

use backend::{Config, DEFAULT_FUEL, Scope};
use std::env::Args;

pub const USAGE: &str = "\
usage: verified mir [OPTION]... NAME=ROOT[,DEPENDENCY]... < SOURCES > MIR
       verified compile --unproved [OPTION]... < MIR > EXECUTABLE

SOURCES is an archive in the ustar format. List each crate after its dependencies. The last has main.

options:
  --library-crates NAME,... the crates that may declare intrinsics, system calls and lang items
  --unproved                required, since this checks no proof of the program that it compiles
  --fuel COUNT              how many times its size a function may have specialized in a dev build
  -O3                       make the fastest code, in place of a dev build
  --whole-program           with -O3, optimize all the crates as one
  --baseline                optimize nothing; this is for testing the compiler
  --threads COUNT           how many threads to use (default: 1)
";

#[derive(Drop)]
pub struct Options {
    pub is_mir: bool,
    pub threads: usize,
    pub config: Config,
    pub library_crates: &'static str,
    pub crates: Vec<&'static str>,
}

impl Options {
    pub fn parse(mut words: Args) -> Option<Self>
        ensures { (it : _) → result ≡ Some it → it.is_mir ≡ true → IsMirStep words }
    {
        let _program = words.next_bytes();
        let step = words.next_bytes()?;
        let mut options = after_step(words, std::str::from_utf8(step).ok()?)?;
        options.is_mir = is_mir(step);
        Some(options)
    }
}

fn is_mir(step: &[u8]) -> bool
    ensures { result ≡ true → step.now ≡ mir }
{
    step.len() == 3 && step[0] == b'm' && step[1] == b'i' && step[2] == b'r'
}

fn after_step(mut words: Args, step: &str) -> Option<Options> {
    let mut options = Options {
        is_mir: false,
        threads: 1,
        config: Config::dev(DEFAULT_FUEL),
        library_crates: "",
        crates: Vec::new(),
    };
    let mut allows_unproved = false;
    let (mut is_o3, mut is_baseline) = (false, false);
    let (mut fuel, mut scope) = (None, Scope::EachCrate);
    while let Some(word) = words.next_bytes() {
        match std::str::from_utf8(word).ok()? {
            "--library-crates" => options.library_crates = std::str::from_utf8(
                words.next_bytes()?,
            ).ok()?,
            "--unproved" => allows_unproved = true,
            "-O3" => is_o3 = true,
            "--baseline" => is_baseline = true,
            "--fuel" => fuel = Some(number(words.next_bytes()?)?),
            "--whole-program" => scope = Scope::WholeProgram,
            "--threads" => options.threads = number(words.next_bytes()?)? as usize,
            other => options.crates.push(other),
        }
    }

    options.config = match (is_o3, is_baseline, fuel, scope) {
        (false, false, _, Scope::EachCrate) => Config::dev(fuel.unwrap_or(DEFAULT_FUEL)),
        (true, false, None, _) => Config::o3(scope),
        (false, true, None, Scope::EachCrate) => Config::baseline(),
        _ => return None,
    };

    let fits = match step {
        "mir" => !options.crates.is_empty(),
        "compile" => allows_unproved && options.crates.is_empty(),
        _ => false,
    };
    if fits && options.threads > 0 {
        Some(options)
    } else {
        None
    }
}

fn number(word: &[u8]) -> Option<u32> {
    std::str::from_utf8(word).ok()?.parse().ok()
}
