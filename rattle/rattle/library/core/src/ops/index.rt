// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `owner[index]`, and the types that act as a slice or as text.

#[lang = "index"]
#[default_in_dyn]
pub trait Index<I> {
    type Output;

    ghost index_gives: { Self → I → Self-Output → Type 0 } = { λ _ _ _. ⊤ };

    fn index(&self, index: I) -> &Self::Output
        ensures { index_gives self.now index result.now };
}

#[lang = "index_mut"]
#[default_in_dyn]
pub trait IndexMut<I>: Index<I> {
    ghost index_mut_gives: {
        Self → I → (found : Self-Output) → (last : Self-Output) → (after : Self) → Type 0
    } = { λ _ _ _ _ _. ⊤ };

    fn index_mut(&mut self, index: I) -> &mut Self::Output
        ensures { index_mut_gives self.old index result.old result.new self.new };
}

/// A type that dereferences to a slice. It is also indexed as its slice is.
#[lang = "deref_slice"]
pub trait DerefSlice {
    type Elem;

    ghost has_elements: { Self → List Self-Elem → Type 0 } = { λ _ _. ⊤ };

    fn deref(&self) -> &[Self::Elem]
        ensures { has_elements self.now result.now };
}

#[lang = "deref_slice_mut"]
pub trait DerefSliceMut: DerefSlice {
    fn deref_mut(&mut self) -> &mut [Self::Elem]
        ensures before { Self-DerefSlice.has_elements self.old result.old }
        ensures after { Self-DerefSlice.has_elements self.new result.new };
}

/// A type that dereferences to text.
#[lang = "deref_str"]
pub trait DerefStr {
    ghost has_text: { Self → List ℕ → Type 0 } = { λ _ _. ⊤ };

    fn deref(&self) -> &str
        ensures { has_text self.now result.now };
}

/// A type that dereferences to something else with no size, such as a `dyn` or a path.
#[lang = "deref_unsized"]
#[default_in_dyn]
pub trait DerefUnsized<'a> {
    /// The struct that `&*self` gives.
    type Ref: Copy;

    ghost lends: { Self → Self-Ref → Type 0 } = { λ _ _. ⊤ };

    fn deref(&'a self) -> Self::Ref
        ensures { lends self.now result };
}

/// One that also lends a `dyn` uniquely, as a lock's guard does.
#[lang = "deref_unsized_mut"]
pub trait DerefUnsizedMut<'a>: DerefUnsized<'a> {
    /// The struct that `&mut *self` gives.
    type Mut;

    fn deref_mut(&'a mut self) -> Self::Mut;
}

/// How `Source`, whose first argument is an array, coerces to `Self`, whose first is the element.
#[lang = "from_array"]
pub trait FromArray<Source> {
    ghost coerces: { Source → Self → Type 0 } = { λ _ _. ⊤ };

    fn from_array(source: Source) -> Self
        ensures { coerces source result };
}
