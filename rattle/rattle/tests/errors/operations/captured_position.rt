// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A name that a format string captures has no position among its arguments.

#![dialect(Rust)]

fn next(first: u8, name: u8) -> String {
    format!("{name} {} {}", first)
}

fn numbered_width(first: u8, name: usize) -> String {
    format!("{name} {0:1$}", first)
}

fn after_precision(first: usize, name: f64) -> String {
    format!("{name} {:.*}", first)
}
