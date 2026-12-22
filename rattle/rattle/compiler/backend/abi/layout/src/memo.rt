// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The layouts that have been worked out.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.layout.specs.Handles use Meaning, value_of };
ghost { from Rattle.layout.specs.Internal.Arrays use array_extent, shape_of_elements };
ghost { from Rattle.layout.specs.Internal.Composite use IsAligned, extents_in };
ghost { from Rattle.layout.specs.Internal.Ends use end_of_contents };
ghost { from Rattle.layout.specs.Internal.Measure use Measure };
ghost { from Rattle.layout.specs.Internal.Nodes use first_node };
ghost { from Rattle.layout.specs.Internal.Ranges use IsMaybeUninitNode };
ghost { from Rattle.layout.specs.Shape use as_extent, types_in };
ghost {
  from Rattle.layout.types use
    concrete-Node as Node, shape-Parts as Parts_variants_, variant-Variant as Variant
};
ghost { from Rattle.mir.specs.Items use type_definition_of };
ghost { from Rattle.mir.types use ty-Ty as Ty };
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from RattleLanguage.Layout use is_vector };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLanguage.Target use max_type_size, x86_64 };
ghost { use RattleLanguage.Types };
ghost {
  from RattleLanguage.Types use
    GenericArgs, array_of, instance_of, maybe_uninit_of, simd_of, variants_of
};
ghost { from RattleLemmas.Options use IfSome, MatchOption, OnNone };
ghost { from RattleLemmas.Results use IfOk, MatchResult };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleUsable.Conditions use Each, IsPowerOfTwo, IsProper };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::composite::lay_out_variants;
use crate::concrete::Concrete;
use crate::error::Error;
use crate::layout::{Layout, NO_NICHE};
use crate::shape::{Elements, Parts, Shape, Tag};
use crate::spares::Spares;
use crate::variant::Variant;
use base::{Id, IdVec, ItemId};
use limits::MAX_TYPE_BYTES;
use mir::TypeDefinition;
use std::marker::Model;
use std::mem;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Measured {
    layout: Layout,
    /// How deeply the type nests. A scalar's is 1.
    height: u64,
    ghost invariant: {
        IsProper (as_extent layout) × IsAligned (as_extent layout) × (0 < height)
    },
}

impl Model for Measured {
    ghost Value = { Measure };

    ghost Measured = {
        λ layout height. record { layout = layout; height = height }
    };
}

#[derive(Drop, PartialEq, Eq)]
pub(crate) struct Entry {
    pub(crate) ty: Concrete,
    pub(crate) measured: Measured,
    pub(crate) contents: Contents,
    ghost is_node: { first_node ≤ ty.index },
    ghost is_inside: { end_of_contents contents ≤ measured.layout.size },
}

#[derive(Drop, PartialEq, Eq)]
pub(crate) enum Contents {
    Array(Shape),
    Simd(Shape),
    MaybeUninit,
    Instance(Shape),
    /// An instance whose shape is kept in its item, and that item's place in the table's `shared`.
    Shared(ItemId, u32),
}

#[derive(Drop)]
pub(crate) struct Memo {
    entries: IdVec<Entry, Entry>,
    /// Where to look for each node's entry.
    positions: IdVec<Concrete, u32>,
}

impl Measured {
    ghost { from Rattle.layout.specs.Internal.Lookups use scalar_at, scalar_extent };
    ghost { from Rattle.layout.specs.Internal.Memos use HasLayout };

    #[inline]
    pub(crate) fn scalar(ty: Concrete) -> Self
        requires { is_some (scalar_at ty) ≡ true }
        ensures height { result.height ≡ 1 }
        ensures extent {
            (own : Ty) → scalar_at ty ≡ Some own → as_extent result.layout ≡ scalar_extent own
        }
        ensures layout { (m : Meaning) → HasLayout m.program (value_of m ty) result }
    {
        Measured {
            layout: Layout::scalar(ty.as_scalar().unwrap()),
            height: 1,
        }
    }

    /// For a type whose fields have at most this height.
    fn around(height: u64, layout: Layout) -> Self
        requires shallow { height ≤ 2 ^ 32 }
        requires proper { IsProper (as_extent layout) }
        requires aligned { IsAligned (as_extent layout) }
        ensures layout { result.layout ≡ layout }
        ensures height { result.height ≡ suc height }
    {
        Measured {
            layout,
            height: height + 1,
        }
    }

    #[inline]
    pub(crate) fn layout(self) -> Layout
        ensures value { result ≡ self.layout }
        ensures proper { IsProper (as_extent result) }
        ensures aligned { IsAligned (as_extent result) }
    {
        self.layout
    }

    #[inline]
    pub(crate) fn height(self) -> u64
        ensures value { result ≡ self.height }
        ensures positive { 0 < result }
    {
        self.height
    }
}

impl Entry {
    ghost { from Rattle.layout.specs.Internal.Lookups use shape_in, size_for };
    ghost {
      from Rattle.layout.specs.Internal.Memos use IsEntryFor, IsField, Measures, VariantsReach
    };
    ghost {
      from Rattle.layout.specs.Internal.Owning use
        AreReady, AreSized, IsMade, IsPlaced, IsReady, Suits
    };
    ghost { from Rattle.layout.specs.Types.Memo use Memo };

    pub(crate) fn array(
        ty: Concrete,
        element: Concrete,
        inner: Measured,
        count: u64,
    ) -> Result<Self, Error>
        requires node { first_node ≤ ty.index }
        requires shallow { inner.height ≤ 2 ^ 32 }
        ensures height { IfOk result λ entry. entry.measured.height ≡ suc inner.height }
        ensures entry {
            (m : Meaning) (depth : ℕ)
            → inner.height ≤ m.program.limits.max_type_depth
            → value_of m ty ≡ array_of (value_of m element) count
            → Measures m.program depth (value_of m element) (Ok inner)
            → IsEntryFor m depth ty result
        }
        ensures own {
            (nodes : List Node) (memo : Memo)
            → IsReady nodes memo element
            → size_for memo element ≡ Some inner.layout.size
            → IfOk result (IsMade false nodes memo)
        }
        ensures placed { IfOk result (IsPlaced 0 ty) }
        ensures suits { IfOk result λ entry. Suits (Node.Array element count) entry.contents }
    {
        let each = inner.layout();
        let layout = array_layout(each, count)?;
        Ok(Entry {
            ty,
            measured: Measured::around(inner.height(), layout),
            contents: Contents::Array(array_shape(element, each, count)),
        })
    }

    pub(crate) fn simd(
        ty: Concrete,
        lane: Concrete,
        inner: Measured,
        count: u64,
    ) -> Result<Self, Error>
        requires node { first_node ≤ ty.index }
        requires shallow { inner.height ≤ 2 ^ 32 }
        requires size { IsPowerOfTwo (count * inner.layout.size) }
        ensures height { IfOk result λ entry. entry.measured.height ≡ suc inner.height }
        ensures entry {
            (m : Meaning) (depth : ℕ)
            → inner.height ≤ m.program.limits.max_type_depth
            → value_of m ty ≡ simd_of (value_of m lane) count
            → Measures m.program depth (value_of m lane) (Ok inner)
            → is_vector (value_of m lane) count ≡ true
            → IsEntryFor m depth ty result
        }
        ensures own {
            (nodes : List Node) (memo : Memo)
            → IsReady nodes memo lane
            → size_for memo lane ≡ Some inner.layout.size
            → IfOk result (IsMade false nodes memo)
        }
        ensures placed { IfOk result (IsPlaced 0 ty) }
        ensures suits { IfOk result λ entry. Suits (Node.Simd lane count) entry.contents }
    {
        let each = inner.layout();
        let array = array_layout(each, count)?;
        let layout = Layout {
            align: array.size,
            ..array
        };
        Ok(Entry {
            ty,
            measured: Measured::around(inner.height(), layout),
            contents: Contents::Simd(array_shape(lane, each, count)),
        })
    }

    pub(crate) fn maybe_uninit(ty: Concrete, inner: Measured) -> Self
        requires node { first_node ≤ ty.index }
        requires shallow { inner.height ≤ 2 ^ 32 }
        ensures height { result.measured.height ≡ suc inner.height }
        ensures entry {
            (m : Meaning) (depth : ℕ) (held : Types.Concrete)
            → inner.height ≤ m.program.limits.max_type_depth
            → value_of m ty ≡ maybe_uninit_of held
            → Measures m.program depth held (Ok inner)
            → IsEntryFor m depth ty (Ok result)
        }
        ensures own {
            (nodes : List Node) (memo : Memo)
            → IsMaybeUninitNode nodes ty
            → IsMade false nodes memo result
        }
        ensures placed { IsPlaced 0 ty result }
    {
        Entry {
            ty,
            measured: Measured::around(
                inner.height(),
                Layout {
                    niche: NO_NICHE,
                    inhabited: true,
                    ..inner.layout()
                },
            ),
            contents: Contents::MaybeUninit,
        }
    }

    /// `height` is the greatest of its fields'.
    #[inline]
    pub(crate) fn instance(
        ty: Concrete,
        definition: &TypeDefinition<'_>,
        variants: IdVec<Variant, Variant>,
        height: u64,
        spare: &mut Vec<u64>,
    ) -> Result<Self, Error>
        requires node { first_node ≤ ty.index }
        requires shallow { height ≤ 2 ^ 32 }
        requires proper { Each (Each IsProper) (extents_in variants) }
        requires aligned { Each (Each IsAligned) (extents_in variants) }
        ensures height { IfOk result λ entry. entry.measured.height ≡ suc height }
        ensures entry {
            (m : Meaning) (depth id : ℕ) (arguments : GenericArgs)
            → height ≤ m.program.limits.max_type_depth
            → m.program.types id ≡ some (type_definition_of definition.now)
            → value_of m ty ≡ instance_of id arguments
            → variants_of m.program (instance_of id arguments)
              ≡ some (map (map (value_of m)) (types_in (Parts_variants_.Variants variants)))
            → height ≤ depth
            → Each (λ (variant : Variant). Each (IsField m height) variant.fields) variants
            → VariantsReach m variants height
            → IsEntryFor m depth ty result
        }
        ensures own {
            (nodes : List Node) (memo : Memo)
            → AreReady nodes memo (Parts_variants_.Variants variants)
            → AreSized memo (Parts_variants_.Variants variants)
            → IfOk result (IsMade false nodes memo)
        }
        ensures placed { IfOk result (IsPlaced 0 ty) }
    {
        let (layout, shape) = lay_out_variants(definition, variants, spare)?;
        Ok(Entry {
            ty,
            measured: Measured::around(height, layout),
            contents: Contents::Instance(shape),
        })
    }

    #[inline]
    pub(crate) fn shape(&self) -> Option<&Shape>
        ensures { option_copied result ≡ shape_in self.now.contents }
    {
        match &self.contents {
            Contents::Array(shape) | Contents::Simd(shape) | Contents::Instance(shape) => Some(
                shape,
            ),
            Contents::MaybeUninit | Contents::Shared(..) => None,
        }
    }
}

fn array_layout(element: Layout, count: u64) -> Result<Layout, Error>
    ensures {
        MatchResult result
          (λ own.
            (as_extent own ≡ array_extent (as_extent element) count)
            × (own.size ≤ max_type_size x86_64))
          (λ _. max_type_size x86_64 < count * element.size)
    }
{
    if count == 0 {
        return Ok(Layout {
            size: 0,
            align: element.align,
            niche: NO_NICHE,
            inhabited: true,
        });
    }
    let Some(size) = count.checked_mul(element.size) else {
        return Err(Error::TooLarge);
    };
    if size > MAX_TYPE_BYTES {
        return Err(Error::TooLarge);
    }
    Ok(Layout { size, ..element })
}

fn array_shape(ty: Concrete, element: Layout, count: u64) -> Shape
    requires { count * element.size < 2 ^ 64 }
    ensures { result ≡ shape_of_elements ty element.size count }
{
    Shape {
        tag: Tag::new(0, 0),
        untagged: Some(0),
        parts: Parts::Elements(Elements::new(ty, element.size, count)),
    }
}

impl Memo {
    ghost { from Rattle.layout.specs.Internal.Lookups use entry_for, size_for };
    ghost { from Rattle.layout.specs.Internal.Memos use IsRight, Measures };
    ghost { from Rattle.layout.specs.Internal.Owning use AddsBelow, IsKept, Stays };
    ghost { from Rattle.layout.specs.Internal.Recalling use IsNew, Recalls };
    ghost { from Rattle.layout.specs.Types.MemoEntry use Entry };

    pub(crate) fn with_capacity(capacity: usize) -> Self
        ensures { result.entries ≡ [] }
    {
        Memo {
            entries: IdVec::with_capacity(capacity),
            positions: IdVec::with_capacity(capacity.saturating_mul(8)),
        }
    }

    pub(crate) fn clear(&mut self, spares: &mut Spares)
        ensures { self.new.entries ≡ [] }
    {
        for index in 0..self.entries.len() {
            let entry = self.entries.at_mut(Id::new(index));
            let contents = mem::replace(&mut entry.contents, Contents::MaybeUninit);
            spares.keep_contents(contents);
        }
        self.entries.clear();
        self.positions.clear();
    }

    #[inline]
    pub(crate) fn get(&self, ty: Concrete) -> Option<&Entry>
        ensures { option_copied result ≡ entry_for self.now ty }
    {
        let position = *self.positions.get(Id::new(ty.index))?;
        let entry = self.entries.get(Id::new(position))?;
        if entry.ty.index == ty.index {
            Some(entry)
        } else {
            None
        }
    }

    /// The type's layout, or why it has none, if that takes no work to find.
    #[inline]
    pub(crate) fn recall(&self, ty: Concrete, depth: u64) -> Option<Result<Measured, Error>>
        ensures { MatchOption result (IsNew self.now ty depth) (Recalls self.now ty depth) }
    {
        if depth == 0 {
            return Some(Err(Error::TooDeep));
        }
        if ty.is_scalar() {
            return Some(Ok(Measured::scalar(ty)));
        }
        Some(Ok(self.within(ty, depth)?))
    }

    /// The type's layout, if that is known and it nests no deeper than this.
    #[inline]
    fn within(&self, ty: Concrete, depth: u64) -> Option<Measured>
        ensures height { IfSome result λ measured. measured.height ≤ depth }
        ensures layout {
            IfSome result λ measured. (m : Meaning)
              → Each (IsRight m) self.now.entries
              → Measures m.program depth (value_of m ty) (Ok measured)
        }
        ensures kept { IfSome result λ _. IsKept self.now ty }
        ensures size { IfSome result λ it. size_for self.now ty ≡ Some it.layout.size }
        ensures deep {
            OnNone result
              ((entry : Entry) → entry_for self.now ty ≡ Some entry → depth < entry.measured.height)
        }
    {
        let measured = self.get(ty)?.measured;
        if measured.height() <= depth {
            Some(measured)
        } else {
            None
        }
    }

    pub(crate) fn len(&self) -> u32 {
        self.entries.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.as_slice().is_empty()
    }

    pub(crate) fn is_same(&self, other: &Self) -> bool
        ensures { IsTrue result → self.now ≡ other.now }
    {
        self.entries == other.entries && self.positions == other.positions
    }

    #[inline]
    pub(crate) fn insert(&mut self, entry: Entry)
        ensures entries { self.new.entries ≡ self.old.entries ++ [ entry ] }
        ensures found { entry_for self.new entry.ty ≡ Some entry }
        ensures stays { entry_for self.old entry.ty ≡ None → Stays self.old self.new }
        ensures adds { AddsBelow (suc entry.measured.height) self.old self.new }
    {
        let ty = entry.ty;
        let position = self.entries.push(entry).index();
        set_position(&mut self.positions, ty, position);
    }
}

#[inline]
fn set_position(positions: &mut IdVec<Concrete, u32>, ty: Concrete, position: u32)
    ensures set { slice_get positions.new ty.index ≡ Some position }
    ensures others {
        (index own : ℕ)
        → index ≢ ty.index
        → slice_get positions.old index ≡ Some own
        → slice_get positions.new index ≡ Some own
    }
    ensures only {
        (index own : ℕ)
        → slice_get positions.new index ≡ Some own
        → (own ≡ position) ⊎ (slice_get positions.old index ≡ Some own)
    }
{
    // The nodes in between find an entry that isn't theirs.
    for _missing in positions.len()..=ty.index {
        positions.push(position);
    }
    *positions.at_mut(Id::new(ty.index)) = position;
}

impl std::marker::Model for Entry {
    ghost { use Rattle.layout.specs.Types.MemoEntry as whole };

    ghost Value = { whole.Entry };
    ghost Entry = { λ ty measured contents. whole.view ty measured contents };
}
