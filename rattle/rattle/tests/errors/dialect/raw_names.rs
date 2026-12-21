// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A name has one spelling, so `r#` goes only before a word that is a keyword in every file.

fn plain() {
    let r#other = 1;
}

fn of_contracts() {
    let ghost = 1;
    let r#ghost = ghost;
}

fn of_paths() {
    let r#self = 1;
}
