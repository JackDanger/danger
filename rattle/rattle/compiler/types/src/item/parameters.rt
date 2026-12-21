// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item's parameters and bounds.

ghost {
  from Rattle.types.specs.Formats.Items.ItemParametersOutlives use format as format_of_Outlives
};
ghost {
  from Rattle.types.specs.Formats.Items.ItemParametersParameter use format as format_of_Parameter
};

use crate::{Lifetime, Ty};
use base::Name;
use encoding::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};

#[derive(Drop, PartialEq)]
pub enum Parameter {
    Type(Name),
    Const(Name),
    /// A witness that this bound holds.
    Witness(Ty),
}

impl Clone for Parameter {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ it clone. clone ≡ it };
    ghost exact = { always };

    #[total]
    fn clone(&self) -> Self {
        match self {
            Parameter::Type(name) => Parameter::Type(name.clone()),
            Parameter::Const(name) => Parameter::Const(name.clone()),
            Parameter::Witness(bound) => Parameter::Witness(*bound),
        }
    }
}

impl Parameter {
    /// Whether it was written as `impl Trait`, so that no path can give it an argument.
    pub fn is_impl_trait(&self) -> bool {
        matches!(self, Parameter::Type(name) if name.as_str().starts_with("impl-"))
    }
}

impl Encode for Parameter {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Parameter };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        match self {
            Parameter::Type(it) => {
                0u8.encode(out);
                it.encode(out);
            }
            Parameter::Const(it) => {
                1u8.encode(out);
                it.encode(out);
            }
            Parameter::Witness(it) => {
                2u8.encode(out);
                it.encode(out);
            }
        }
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            0 => Ok(Parameter::Type(Name::decode(input)?)),
            1 => Ok(Parameter::Const(Name::decode(input)?)),
            2 => Ok(Parameter::Witness(Ty::decode(input)?)),
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Outlives {
    Lifetime { longer: Lifetime, shorter: Lifetime },
    Type(Ty, Lifetime),
}

impl Encode for Outlives {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Outlives };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        match self {
            Outlives::Lifetime { longer, shorter } => {
                0u8.encode(out);
                longer.encode(out);
                shorter.encode(out);
            }
            Outlives::Type(first, second) => {
                1u8.encode(out);
                first.encode(out);
                second.encode(out);
            }
        }
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            0 => Ok(Outlives::Lifetime {
                longer: Lifetime::decode(input)?,
                shorter: Lifetime::decode(input)?,
            }),
            1 => Ok(Outlives::Type(Ty::decode(input)?, Lifetime::decode(input)?)),
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}
