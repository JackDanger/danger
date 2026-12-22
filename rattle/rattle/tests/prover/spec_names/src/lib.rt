// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function of the specs may have a variant's name. This is a library, whose theorem step lacks `specs/`.

ghost { from Rattle.spec_names.specs use ◌orelse◌ };

pub enum Shape {
    Oblong { width: u8, height: u8 },
}

pub fn half_perimeter(across: u8, down: u8) -> u16
    ensures { result ≡ specs.Oblong across down }
{
    across as u16 + down as u16
}

/// Its limit only starts as that of `#[never_panics]` does.
pub fn does_anything()
    spec { λ run. partial (λ call. panics_only_if (bounds-panic call) orelse any_effects) requires run ensures }
{}
