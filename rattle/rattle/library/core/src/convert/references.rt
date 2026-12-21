// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Viewing a value as another. Text and slices aren't types, so each has traits of its own.

mod objects;

#[str_form(AsStr)]
#[slice_form(AsSlice)]
pub trait AsRef<T> {
    fn as_ref(&self) -> &T;
}

#[slice_form(AsMutSlice)]
pub trait AsMut<T> {
    fn as_mut(&mut self) -> &mut T;
}

#[default_in_dyn]
pub trait AsStr {
    ghost as_ref_gives: { Self → List ℕ → Type 0 } = { λ _ _. ⊤ };

    fn as_ref(&self) -> &str
        ensures { as_ref_gives self.now result.now };
}

#[default_in_dyn]
pub trait AsSlice<T> {
    ghost as_ref_gives: { Self → List T → Type 0 } = { λ _ _. ⊤ };

    fn as_ref(&self) -> &[T]
        ensures { as_ref_gives self.now result.now };
}

pub trait AsMutSlice<T> {
    fn as_mut(&mut self) -> &mut [T];
}

// ---- Text, slices and arrays

impl AsStr for &str {
    ghost as_ref_gives = { λ it text. text ≡ it.now };

    #[inline]
    fn as_ref(&self) -> &str {
        *self
    }
}

impl AsSlice<u8> for &str {
    ghost as_ref_gives = { λ it bytes. bytes ≡ it.now };

    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl<T> AsSlice<T> for &[T] {
    ghost as_ref_gives = { λ it items. items ≡ it.now };

    fn as_ref(&self) -> &[T] {
        *self
    }
}

impl<T> AsSlice<T> for &mut [T] {
    ghost as_ref_gives = { λ it items. items ≡ it.old };

    fn as_ref(&self) -> &[T] {
        self
    }
}

impl<T> AsMutSlice<T> for &mut [T] {
    fn as_mut(&mut self) -> &mut [T] {
        self
    }
}

impl<T, const N: usize> AsSlice<T> for [T; N] {
    ghost as_ref_gives = { λ it items. items ≡ it };

    fn as_ref(&self) -> &[T] {
        self
    }
}

impl<T, const N: usize> AsMutSlice<T> for [T; N] {
    fn as_mut(&mut self) -> &mut [T] {
        self
    }
}

// ---- A reference has its target's views.

macro_rules! shared_views {
    ($($pointer:ty),*) => {$(
        impl<T, S: AsRef<T>> AsRef<T> for $pointer {
            fn as_ref(&self) -> &T {
                S::as_ref(&**self)
            }
        }
    )*};
}

shared_views!(&S, &mut S);

impl<S: AsStr> AsStr for &S {
    ghost as_ref_gives = { λ it. S-AsStr.as_ref_gives it.now };

    fn as_ref(&self) -> &str {
        S::as_ref(&**self)
    }
}

impl<T, S: AsSlice<T>> AsSlice<T> for &S {
    ghost as_ref_gives = { λ it. S-AsSlice.as_ref_gives it.now };

    fn as_ref(&self) -> &[T] {
        S::as_ref(&**self)
    }
}

impl<S: AsStr> AsStr for &mut S {
    ghost as_ref_gives = { λ it. S-AsStr.as_ref_gives it.old };

    fn as_ref(&self) -> &str {
        S::as_ref(&**self)
    }
}

impl<T, S: AsSlice<T>> AsSlice<T> for &mut S {
    ghost as_ref_gives = { λ it. S-AsSlice.as_ref_gives it.old };

    fn as_ref(&self) -> &[T] {
        S::as_ref(&**self)
    }
}

impl<T, S: AsMut<T>> AsMut<T> for &mut S {
    fn as_mut(&mut self) -> &mut T {
        S::as_mut(&mut **self)
    }
}

impl<T, S: AsMutSlice<T>> AsMutSlice<T> for &mut S {
    fn as_mut(&mut self) -> &mut [T] {
        S::as_mut(&mut **self)
    }
}
