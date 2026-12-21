// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Opaque;

fn missing_argument() -> String {
    format!("{0} {2}", 1, 2)
}

fn unused_argument() -> String {
    format!("{}", 1, b = 2)
}

fn unclosed_hole() -> String {
    format!("{")
}

fn unopened_hole() -> String {
    format!("}")
}

fn expression_in_hole() -> String {
    format!("{a.b}")
}

fn unknown_name() -> String {
    format!("{a}")
}

fn repeated_name() -> String {
    format!("{a}", a = 1, a = 2)
}

fn positional_after_named() -> String {
    format!("{a} {}", a = 1, 2)
}

fn narrow_width() -> String {
    format!("{:width$}", 1, width = 2u8)
}

fn no_impl() -> String {
    format!("{:?}", Opaque)
}

fn exponent() -> String {
    format!("{:e}", 1.0)
}
