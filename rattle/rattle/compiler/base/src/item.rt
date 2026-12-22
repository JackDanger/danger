// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What names an item, in every crate and every build.

ghost {
  from Rattle.base.specs.Item use
    Path as ThePath, child_id, input_bounds_id, input_bytes_id, input_pointers_id, item_id, mix
};
ghost { from Rattle.core.specs.Lemmas.Traits.Cmp use list_equal as lists_equiv };
ghost {
  from Rattle.core.specs.Lemmas.Traits.PartialCmp use of_equivalence as partial_equiv_from_equiv
};
ghost { from Rattle.core.specs.Traits.Cmp use list_eq as pointwise };
ghost { from Rattle.std_lemmas.specs.Comparisons use bytes_eq };
ghost {
  from Rattle.std_lemmas.specs.Lemmas.Comparisons use IsEquivalence-bytes_eq as nat_list_eq_equiv
};

mod claims;

pub use claims::{Claim, NoClaims, claims, start_claims};
use crate::Name;
use std::fmt;
use std::marker::Model;

/// The hash of an item's path. Any thread can compute it, with no table.
///
/// An author can pick a name with any hash, so a crate is refused if it can see two paths with one id.
/// A path that names nothing can still have another's id, so a lookup also compares the last name. That
/// is enough, since [`Self::child`] gives different ids for different parents.
///
/// A verdict doesn't rest on each pass doing that. Its steps check the [`claims`] of all the ids that they make.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ItemId {
    hash: u64,
}

impl Model for ItemId {
    ghost Value = { ℕ };

    ghost ItemId = {
        λ hash. hash
    };
}

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;

const FNV_PRIME: u64 = 0x100_0000_01b3;

#[inline]
fn hash_byte(hash: u64, byte: u8) -> u64
    ensures { result ≡ mix hash byte }
{
    (hash ^ byte as u64).wrapping_mul(FNV_PRIME)
}

/// Hashes as [`ItemId::child`] does, but claims nothing. Use it only where a collision is harmless.
#[inline]
pub fn hash_with(hash: u64, bytes: &[u8]) -> u64
    ensures { result ≡ child_id hash bytes.now }
{
    let hash = bytes.iter().fold(hash, |hash, byte| hash_byte(hash, *byte));
    hash_byte(hash, 0xff)
}

impl ItemId {
    /// The id of a crate's root module.
    pub fn root(crate_name: &str) -> Self
        ensures { result ≡ item_id (crate_name.now ∷ []) }
    {
        Self::from_bits(FNV_OFFSET_BASIS).child(crate_name)
    }

    /// The id of the item `name` inside this one.
    pub fn child(self, name: &str) -> Self
        ensures { result ≡ child_id self name.now }
    {
        self.child_by_bytes(name.as_bytes())
    }

    pub fn child_by_bytes(self, name: &[u8]) -> Self
        ensures { result ≡ child_id self name.now }
    {
        let id = Self::from_bits(hash_with(self.hash, name));
        claims::claim(id, self, name);
        id
    }

    /// The static that points to a program's arguments and environment. The runtime defines it.
    pub fn input_bounds() -> Self
        ensures { result ≡ input_bounds_id }
    {
        Self::from_bits(2001)
    }

    /// The static that holds them. It lies on Linux's stack, so no object may define it.
    pub fn input_bytes() -> Self
        ensures { result ≡ input_bytes_id }
    {
        Self::from_bits(2000)
    }

    /// The static that lists their addresses. It lies there too.
    pub fn input_pointers() -> Self
        ensures { result ≡ input_pointers_id }
    {
        Self::from_bits(2002)
    }

    #[inline]
    pub fn from_bits(hash: u64) -> Self
        ensures { result ≡ hash }
    {
        ItemId { hash }
    }

    #[inline]
    pub fn to_bits(self) -> u64
        ensures { result ≡ self }
    {
        self.hash
    }
}

/// The path to an item, such as `geometry::area`.
#[derive(Debug, Drop)]
pub struct ItemPath {
    names: Vec<Name>,
    id: ItemId,
    ghost invariant: {
        id ≡ item_id names
    },
}

impl Model for ItemPath {
    ghost Value = { ThePath };

    ghost ItemPath = {
        λ names id. names
    };
}

impl ItemPath {
    pub fn new(names: Vec<Name>) -> Self
        ensures { result ≡ names }
    {
        let empty = ItemId::from_bits(FNV_OFFSET_BASIS);
        let id = names.iter().fold(empty, |id, name| id.child(name.as_str()));
        ItemPath { names, id }
    }

    /// The path to a crate's root module.
    pub fn root(crate_name: &str) -> Self
        ensures { result ≡ crate_name.now ∷ [] }
    {
        Self::new(vec![Name::new(crate_name)])
    }

    /// The path to the item `name` inside this one.
    pub fn child(&self, name: &str) -> Self
        ensures { result ≡ self.now ++ name.now ∷ [] }
    {
        let mut path = self.clone();
        path.names.push(Name::new(name));
        path.id = path.id.child(name);
        path
    }

    #[inline]
    pub fn id(&self) -> ItemId
        ensures { result ≡ item_id self.now }
    {
        self.id
    }

    #[inline]
    pub fn names(&self) -> &[Name]
        ensures { result.now ≡ self.now }
    {
        self.names.as_slice()
    }
}

impl fmt::Display for ItemPath {
    ghost shows = { λ _. Some λ _. ⊤ };

    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, name) in self.names.iter().enumerate() {
            if i > 0 {
                f.write_str("::")?;
            }
            f.write_str(name.as_str())?;
        }
        Ok(())
    }
}

impl Clone for ItemPath {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ path clone. clone ≡ path };
    ghost exact = { always };

    fn clone(&self) -> Self {
        ItemPath {
            names: self.names.clone(),
            id: self.id,
        }
    }
}

impl PartialEq for ItemPath {
    ghost eq = { pointwise bytes_eq };

    ghost laws = {
        record {
          symm = (partial_equiv_from_equiv (lists_equiv nat_list_eq_equiv)).symm;
          trans = (partial_equiv_from_equiv (lists_equiv nat_list_eq_equiv)).trans; }
    };

    fn eq(&self, other: &Self) -> bool {
        self.names == other.names
    }
}

impl Eq for ItemPath {
    ghost laws = {
        record {
          refl = (lists_equiv nat_list_eq_equiv).refl;
          symm = (lists_equiv nat_list_eq_equiv).symm;
          congr = (lists_equiv nat_list_eq_equiv).congr; }
    };
}
