// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why the backend gives no code.

ghost { from Rattle.x64_backend.specs.Formats.Refusal use format as format_of_Refusal };

use encoding::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    IllTyped,
    /// The caller didn't list the signature of a generic function that is called.
    MissingSignature,
    /// Only proved code is wanted, and the proof doesn't cover this part of MIR yet.
    Unproved,
    /// The backend has no code for this part of MIR yet.
    Unsupported,
    /// Over `MAX_OFFSET`.
    LargeFrame,
    /// A type is too large, or nests too deeply.
    LargeType,
    /// Over `MAX_OFFSET`.
    LargeCode,
    /// Over `MAX_IMAGE_BYTES`.
    LargeStatic,
    /// There are too many terms, generic arguments or methods.
    LargeTable,
    /// A type's `repr` has a tag, a range, an order or discriminants that no layout follows.
    BadRepr,
    /// A count or position in its recipe is over `MAX_RECIPE_UNIT`.
    LargeRecipe,
    /// A type has more than `MAX_VARIANTS` variants, or `MAX_FIELDS` fields.
    TooManyMembers,
}

impl From<recipes::Error> for Refusal {
    #[total]
    fn from(error: recipes::Error) -> Refusal {
        match error {
            recipes::Error::TooManyTerms | recipes::Error::TooManySites => Refusal::LargeTable,
            recipes::Error::TooLarge => Refusal::LargeRecipe,
            recipes::Error::TooManyMembers => Refusal::TooManyMembers,
            recipes::Error::NoLayout => Refusal::LargeType,
            recipes::Error::TermOutOfScope | recipes::Error::Inconsistent => Refusal::IllTyped,
            recipes::Error::TableArgument => Refusal::Unsupported,
            recipes::Error::UnsupportedRepr
            | recipes::Error::MisplacedRange
            | recipes::Error::BadOrder
            | recipes::Error::RepeatedDiscriminant => Refusal::BadRepr,
        }
    }
}

/// The tags start at 2, so that a `bool` doesn't read as a refusal.
impl Encode for Refusal {
    ghost format = { format_of_Refusal };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        match self {
            Refusal::IllTyped => 2u8.encode(out),
            Refusal::MissingSignature => 3u8.encode(out),
            Refusal::Unproved => 4u8.encode(out),
            Refusal::Unsupported => 5u8.encode(out),
            Refusal::LargeFrame => 6u8.encode(out),
            Refusal::LargeType => 7u8.encode(out),
            Refusal::LargeCode => 8u8.encode(out),
            Refusal::LargeStatic => 9u8.encode(out),
            Refusal::LargeRecipe => 10u8.encode(out),
            Refusal::LargeTable => 11u8.encode(out),
            Refusal::TooManyMembers => 12u8.encode(out),
            Refusal::BadRepr => 13u8.encode(out),
        }
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            2 => Ok(Refusal::IllTyped),
            3 => Ok(Refusal::MissingSignature),
            4 => Ok(Refusal::Unproved),
            5 => Ok(Refusal::Unsupported),
            6 => Ok(Refusal::LargeFrame),
            7 => Ok(Refusal::LargeType),
            8 => Ok(Refusal::LargeCode),
            9 => Ok(Refusal::LargeStatic),
            10 => Ok(Refusal::LargeRecipe),
            11 => Ok(Refusal::LargeTable),
            12 => Ok(Refusal::TooManyMembers),
            13 => Ok(Refusal::BadRepr),
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}
