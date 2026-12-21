// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `env!` and `option_env!` find what the build gives, and nothing else.

const GREETING: &str = env!("GREETING");

macro_rules! or_none {
    ($name:literal) => {
        option_env!($name).unwrap_or("none")
    };
}

#[unconfined]
fn main() {
    println!("{GREETING}");
    println!(concat!("[", env!("EMPTY", "it is set"), "]"));
    println!("{:?} {:?}", option_env!("EMPTY"), option_env!("PATH"));
    println!("{} {}", or_none!("GREETING"), or_none!("HOME"));
    println!("{}", env!(concat!("GREE", "TING")));
}
