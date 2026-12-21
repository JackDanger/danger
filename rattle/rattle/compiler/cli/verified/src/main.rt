// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The compiler without its prover, as a filter. It has no foreign code, so it can have a verdict.
//!
//!     verified mir NAME=ROOT[,DEPENDENCY]... < sources | verified compile --unproved > program
//!
//! The steps are apart so that the MIR is in the claim. Nothing else says what the source means.

#![targets("x86_64-linux")]
#![never_panics]

ghost { from Rattle.std.specs.System.Io use Own, all_calls };
ghost { from Rattle.verified.specs.Compiling use Compiles };
ghost { from Rattle.verified.specs.Streams use UsesOnlyStreams };

mod back;
mod front;
mod options;
mod streams;

use options::Options;
use pool::Pool;
use std::env;

fn main<level l>() -> u8
    logic l
    always io { Own UsesOnlyStreams io.log }
    ensures io { specs.Exits {l} this-call.inputs.arguments result (all_calls io.log) }
{
    let Some(options) = Options::parse(env::args()) else {
        streams::report(options::USAGE.as_bytes());
        return 2;
    };

    let Some(input) = streams::read_input() else {
        return 1
    };
    let input = input.as_slice();

    match run(&options, input) {
        Ok(output) => return streams::write_output(input, output.as_slice()),
        Err(mut message) => {
            message.push('\n');
            streams::report(message.as_bytes());
            return 1;
        }
    }
}

fn run<level l>(options: &Options, input: &[u8]) -> Result<Vec<u8>, String>
    logic l
    ensures { (output : _) → result ≡ Ok output → (options.now.is_mir ≡ true) ⊎ Compiles {l} input.now output }
{
    let pool = Pool::new(options.threads);
    if options.is_mir {
        return front::run(options, input, &pool);
    }
    back::run(options.config, input, &pool)
}
