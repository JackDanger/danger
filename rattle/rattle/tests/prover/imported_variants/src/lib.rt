// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an import brings from elsewhere may have the name of one of the crate's variants.

ghost { from Rattle.imported_variants.specs.Sums use Oblong };
ghost { from Rattle.imported_variants.types use Key as Sizes };
ghost { use Rattle.spec_names.types as below };
ghost { from Rattle.spec_names.types use Shape };

use spec_names::Shape;

pub enum Step {
    Oblong { long: u8, short: u8 },
}

pub enum Key {
    Oblong(u8, u8),
}

pub fn of_another_crate(across: u8, down: u8) -> Shape
    ensures { result ≡ Shape.Oblong across down }
    ensures by_module { result ≡ below.Shape.Oblong across down }
{
    Shape::Oblong {
        width: across,
        height: down,
    }
}

pub fn of_another_type(across: u8, down: u8) -> Key
    ensures { result ≡ Sizes.Oblong across down }
{
    Key::Oblong(across, down)
}

pub fn of_the_specs(across: u8, down: u8) -> u16
    ensures { result ≡ Oblong across down }
{
    across as u16 + down as u16
}
