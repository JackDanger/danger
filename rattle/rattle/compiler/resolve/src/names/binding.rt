// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What one name means.

ghost { from Rattle.resolve.specs.Formats.NamesBinding use format as format_of_Binding };
ghost { from Rattle.resolve.specs.Formats.NamesBindingNamespace use format as format_of_Namespace };
ghost { from Rattle.resolve.specs.Formats.NamesBindingTarget use format as format_of_Target };

use base::{ItemId, Name};
use encoding::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder, compact};
use types::Visibility;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Namespace {
    /// Also modules, traits and every variant.
    Types,
    Values,
    /// The macros that a path or an import can name.
    Macros,
    /// A module's own `macro_rules!`, which the modules inside it see too.
    Rules,
}

impl Namespace {
    /// Makes a name's key differ from one namespace to another.
    pub(super) fn mark(self, key: ItemId) -> ItemId {
        match self {
            Namespace::Types => key,
            Namespace::Values => ItemId::from_bits(!key.to_bits()),
            Namespace::Macros => ItemId::from_bits(key.to_bits() ^ 1),
            Namespace::Rules => ItemId::from_bits(key.to_bits() ^ 2),
        }
    }

    /// Orders an interface's bindings of one name. Only the top two bits are used.
    pub(crate) fn rank(self) -> u64 {
        match self {
            Namespace::Types => 0,
            Namespace::Values => 0x4000_0000_0000_0000,
            Namespace::Macros => 0x8000_0000_0000_0000,
            Namespace::Rules => 0xc000_0000_0000_0000,
        }
    }
}

impl Encode for Namespace {
    ghost format = { format_of_Namespace };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        match self {
            Namespace::Types => 0u8.encode(out),
            Namespace::Values => 1u8.encode(out),
            Namespace::Macros => 2u8.encode(out),
            Namespace::Rules => 3u8.encode(out),
        }
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            0 => Ok(Namespace::Types),
            1 => Ok(Namespace::Values),
            2 => Ok(Namespace::Macros),
            3 => Ok(Namespace::Rules),
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

/// What a name refers to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Target {
    Module(ItemId),
    Item(ItemId),
    Variant(ItemId, u32),
}

impl Target {
    pub(crate) fn id(self) -> ItemId {
        match self {
            Target::Module(id) | Target::Item(id) | Target::Variant(id, _) => id,
        }
    }
}

impl Encode for Target {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Target };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        match self {
            Target::Module(it) => {
                0u8.encode(out);
                it.encode(out);
            }
            Target::Item(it) => {
                1u8.encode(out);
                it.encode(out);
            }
            Target::Variant(first, second) => {
                2u8.encode(out);
                first.encode(out);
                compact::encode(*second, out);
            }
        }
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        match u8::decode(input)? {
            0 => Ok(Target::Module(ItemId::decode(input)?)),
            1 => Ok(Target::Item(ItemId::decode(input)?)),
            2 => Ok(Target::Variant(ItemId::decode(input)?, compact::decode(input)?)),
            _ => Err(input.error(DecodeErrorKind::InvalidValue)),
        }
    }
}

/// A name in a module or an enum.
#[derive(Clone, Drop, PartialEq)]
pub(crate) struct Binding {
    pub(crate) parent: ItemId,
    pub(crate) name: Name,
    pub(crate) namespace: Namespace,
    pub(crate) target: Target,
    pub(crate) visibility: Visibility,
}

impl Binding {
    pub(crate) fn key(&self) -> ItemId {
        self.parent.child(self.name.as_str())
    }

    pub(crate) fn has_name_of(&self, other: &Binding) -> bool {
        self.parent == other.parent && self.namespace == other.namespace && self.name == other.name
    }

    pub(super) fn is_module_or_macro(&self) -> bool {
        matches!(self.target, Target::Module(_))
            || matches!(self.namespace, Namespace::Macros | Namespace::Rules)
    }
}

impl Encode for Binding {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_Binding };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.parent.encode(out);
        self.name.encode(out);
        self.namespace.encode(out);
        self.target.encode(out);
        self.visibility.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(Binding {
            parent: ItemId::decode(input)?,
            name: Name::decode(input)?,
            namespace: Namespace::decode(input)?,
            target: Target::decode(input)?,
            visibility: Visibility::decode(input)?,
        })
    }
}
