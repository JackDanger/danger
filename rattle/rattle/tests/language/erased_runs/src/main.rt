// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each item of a run is erased, so none hides an outer one.

fn status() -> u8 {
    0
}

fn main() -> u8 {
    #[cfg(test)]
    fn first() {}
    #[cfg(test)]
    fn status() -> u8 {
        1
    }
    status()
}
