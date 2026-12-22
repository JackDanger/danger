// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// By its braces alone, this body ends only after `swallowed`.
#[test]
fn first() { prove!{ {- { -} ⊤ }; }

pub fn swallowed() {}

#[test]
fn second() { prove!{ {- } -} ⊤ }; }

// These aren't tokens that the parser knows.
#[test]
fn third() { call!(k"a"); }

pub fn also_swallowed() {}

#[test]
fn fourth() { call!(k#"""#"); }

// And here, within an item in a body.
#[test]
fn fifth() { fn inner() { prove!{ {- { -} ⊤ }; } }

pub fn swallowed_too() {}

#[test]
fn sixth() { fn inner() { prove!{ {- } -} ⊤ }; } }
