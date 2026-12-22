// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An enum and a struct with their encodings. In `proofs/`, `grind formats` proves each goal.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.encoding_tests.specs.Formats.ExampleDrawing use format as format_of_Drawing };
ghost { from Rattle.encoding_tests.specs.Formats.ExampleShape use format as format_of_Shape };

use base::{IdVec, Name};
use encoding::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};

#[derive(Clone, Copy)]
pub enum Shape {
    Point,
    Circle(u32),
}

impl Encode for Shape {
    ghost format = { format_of_Shape };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        match self {
            Shape::Point => 0u8.encode(out),
            Shape::Circle(radius) => {
                1u8.encode(out);
                radius.encode(out);
            }
        }
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            0 => Ok(Shape::Point),
            1 => Ok(Shape::Circle(u32::decode(input)?)),
            // A range tells the proof that the tag is too large, where `_` wouldn't.
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

// It holds a `Name` and an `IdVec` because `String` and `Vec` don't implement `Encode`.
#[derive(Drop)]
pub struct Drawing {
    pub title: Name,
    pub shapes: IdVec<(), Shape>,
}

impl Encode for Drawing {
    ghost format = { format_of_Drawing };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.title.encode(out);
        self.shapes.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let title = Name::decode(input)?;
        let shapes = IdVec::decode(input)?;
        Ok(Drawing { title, shapes })
    }
}
