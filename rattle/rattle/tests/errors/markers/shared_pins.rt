// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&pin const` pins its place, as a `&pin mut` does.

use core::marker::PinRef;

#[derive(Drop)]
struct Fixed(u8);

impl !Unpin for Fixed {}

impl Fixed {
    fn look(&pin const self) {}

    fn step(&pin mut self) {}
}

struct Both {
    pin held: Fixed,
    loose: Fixed,
}

fn moved(fixed: Fixed) -> Fixed {
    fixed.look();
    fixed
}

fn pinned_by_a_guard(fixed: Fixed, is_wanted: bool) {
    match fixed {
        ref pin const _pinned if is_wanted => {}
        other => drop(other),
    }
}

fn captured(fixed: Fixed) -> Fixed {
    (|| fixed.look())();
    fixed
}

fn behind_a_plain_reference(fixed: &Fixed) {
    fixed.look();
}

fn coerced(fixed: &mut Fixed) -> &pin const Fixed {
    fixed
}

fn plain_field(both: &pin const Both) {
    both.loose.look();
}

fn plain_binding(both: &pin const Both) {
    let Both { loose, .. } = both;
    loose.look();
}

fn strengthened(fixed: &pin const Fixed) {
    fixed.step();
}

fn forged(reference: &Fixed) -> &pin const Fixed {
    PinRef { reference }
}

fn redirected<'a>(mut pinned: &'a pin const Fixed, plain: &'a Fixed) {
    pinned.reference = plain;
}
