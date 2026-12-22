// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a struct's, enum's, array's or vector's parts lie.

ghost { from Rattle.layout.specs.Errors use to_maybe };
ghost { from Rattle.layout.specs.Internal.Repeated use Repeated };
ghost { from Rattle.layout.specs.Internal.Tags use Bytes, IsNarrow };
ghost {
  from Rattle.layout.specs.Shape use
    at_field, bytes_of, field_count_of, first_of_pair, multiples, offsets_in, second_of_pair,
    tags_in, types_in
};
ghost { from Rattle.layout.types use shape-Parts as Parts_variants_ };
ghost { from RattleLanguage.Layout.Shapes use index_of_tag, is_number };
ghost { from RattleLanguage.Options use bind };
ghost { from native.List use get_elem? as get_elem__ };

use crate::concrete::Concrete;
use crate::variant::Variant;
use base::{Id, IdVec};
use std::marker::Model;

/// A struct, an array or a vector has the one variant 0.
#[derive(Drop, PartialEq, Eq)]
pub struct Shape {
    pub(crate) tag: Tag,
    pub(crate) untagged: Option<u32>,
    pub(crate) parts: Parts,
}

#[derive(Drop, PartialEq, Eq)]
pub(crate) enum Parts {
    Elements(Elements),
    Variants(IdVec<Variant, Variant>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Elements {
    ty: Concrete,
    size: u64,
    count: u64,
    ghost invariant: {
        count * size < 2 ^ 64
    },
}

impl Model for Elements {
    ghost Value = { Repeated };

    ghost Elements = {
        λ ty size count. record { ty = ty; size = size; count = count }
    };
}

/// The bytes that tell variants apart. A struct has none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tag {
    offset: u64,
    size: u64,
    ghost invariant: {
        IsNarrow size
    },
}

impl Model for Tag {
    ghost Value = { Bytes };

    ghost Tag = {
        λ offset size. record { offset = offset; size = size }
    };

    ghost facts = { λ it. IsNarrow it.size };
}

impl Tag {
    #[inline]
    pub(crate) fn new(offset: u64, size: u64) -> Self
        requires { IsNarrow size }
        ensures { result ≡ record { offset = offset; size = size } }
    {
        Tag { offset, size }
    }

    #[inline]
    pub fn offset(self) -> u64
        ensures { result ≡ (bytes_of self).start }
    {
        self.offset
    }

    #[inline]
    pub fn size(self) -> u64
        ensures { result ≡ (bytes_of self).size }
    {
        self.size
    }
}

impl Elements {
    #[inline]
    pub(crate) fn new(ty: Concrete, size: u64, count: u64) -> Self
        requires { count * size < 2 ^ 64 }
        ensures { result ≡ record { ty = ty; size = size; count = count } }
    {
        Elements { ty, size, count }
    }

    #[inline]
    pub(crate) fn ty(self) -> Concrete
        ensures { result ≡ self.ty }
    {
        self.ty
    }

    #[inline]
    pub(crate) fn count(self) -> u64
        ensures { result ≡ self.count }
    {
        self.count
    }

    #[inline]
    fn field(self, variant: u32, index: u64) -> Option<(u64, Concrete)>
        ensures offset {
            first_of_pair result ≡ at_field (offsets_in (Parts_variants_.Elements self)) variant index
        }
        ensures ty {
            second_of_pair result ≡ at_field (types_in (Parts_variants_.Elements self)) variant index
        }
    {
        if variant != 0 {
            return None;
        }
        if index >= self.count {
            return None;
        }
        let offset = index * self.size;
        Some((offset, self.ty))
    }
}

impl Shape {
    #[inline]
    pub fn variant_count(&self) -> u32
        ensures { result ≡ length (offsets_in self.now.parts) }
    {
        match &self.parts {
            Parts::Elements(_) => 1,
            Parts::Variants(variants) => variants.len(),
        }
    }

    /// Whether it is an array or a vector of this many elements of this size.
    pub fn has_elements(&self, size: u64, count: u64) -> bool
        ensures { result ≡ true → offsets_in self.now.parts ≡ multiples size 0 count ∷ [] }
    {
        match &self.parts {
            Parts::Elements(elements) => elements.size == size && elements.count == count,
            Parts::Variants(_) => false,
        }
    }

    #[inline]
    pub fn field_count(&self, variant: u32) -> Option<u64>
        ensures { to_maybe result ≡ field_count_of (offsets_in self.now.parts) variant }
    {
        match &self.parts {
            Parts::Elements(elements) => {
                if variant == 0 {
                    Some(elements.count())
                } else {
                    None
                }
            }
            Parts::Variants(variants) => Some(variants.get(Id::new(variant))?.fields.len() as u64),
        }
    }

    #[inline]
    pub fn offset(&self, variant: u32, index: u64) -> Option<u64>
        ensures { to_maybe result ≡ at_field (offsets_in self.now.parts) variant index }
    {
        Some(self.field(variant, index)?.0)
    }

    /// A field's offset and type.
    #[inline]
    pub fn field(&self, variant: u32, index: u64) -> Option<(u64, Concrete)>
        ensures offset { first_of_pair result ≡ at_field (offsets_in self.now.parts) variant index }
        ensures ty { second_of_pair result ≡ at_field (types_in self.now.parts) variant index }
    {
        match &self.parts {
            Parts::Elements(elements) => elements.field(variant, index),
            Parts::Variants(variants) => variants.get(Id::new(variant))?.field(index),
        }
    }

    #[inline]
    pub fn tag(&self) -> Tag
        ensures { result ≡ self.now.tag }
    {
        self.tag
    }

    /// The number that a variant puts in the tag, if any.
    #[inline]
    pub fn tag_of_variant(&self, variant: u32) -> Option<u64>
        ensures { to_maybe result ≡ bind (get_elem__ (tags_in self.now.parts) variant) (λ tag. tag) }
    {
        match &self.parts {
            Parts::Elements(_) => None,
            Parts::Variants(variants) => variants.get(Id::new(variant))?.tag,
        }
    }

    /// The variant that every other number stands for.
    #[inline]
    pub fn untagged(&self) -> Option<u32>
        ensures { result ≡ self.now.untagged }
    {
        self.untagged
    }

    pub fn variant_of_tag(&self, number: u64) -> Option<u32>
        ensures {
            to_maybe result
            ≡ index_of_tag number 0 (tags_in self.now.parts) (to_maybe self.now.untagged)
        }
    {
        match &self.parts {
            Parts::Elements(_) => self.untagged,
            Parts::Variants(variants) => find_tag(variants, number, self.untagged),
        }
    }
}

fn find_tag(variants: &IdVec<Variant, Variant>, number: u64, untagged: Option<u32>) -> Option<u32>
    ensures {
        to_maybe result
        ≡ index_of_tag number 0 (tags_in (Parts_variants_.Variants variants.now)) (to_maybe untagged)
    }
{
    for index in 0..variants.len() {
        let tag = variants.at(Id::new(index)).tag;
        if is_tag(number, tag) {
            return Some(index);
        }
    }
    untagged
}

#[inline]
fn is_tag(number: u64, tag: Option<u64>) -> bool
    ensures { result ≡ is_number number (to_maybe tag) }
{
    match tag {
        Some(own) => own == number,
        None => false,
    }
}
