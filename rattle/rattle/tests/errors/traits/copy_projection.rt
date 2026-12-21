// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An impl of `Copy` whose `Self` has an associated type, or a supertrait's witness.

trait Base {
    type Out;
}

trait Sub: Base {}

trait Other {
    type Else;
}

struct Token<'a>(*mut &'a u8);

impl Copy for Token<'static> {}

impl Base for bool {
    type Out = Token<'static>;
}

// These are accepted.

struct Holds<T, U>(*const T, U);

impl<T: Base> Copy for Holds<T, T::Out> where T::Out: Copy {}

struct Points<T, U>(*const T, *mut U);

impl<T: Base> Copy for Points<T, T::Out> {}

struct Beside<'a, T, U>(*const T, *const U, Token<'a>);

impl<T: Base> Copy for Beside<'static, T, T::Out> {}

struct Inner<T: Base>(*const T::Out);

struct Behind<'a, T: Base>(*const Inner<T>, Token<'a>);

impl<T: Sub> Copy for Behind<'static, T> {}

struct OnlyByte<U>(U);

impl Copy for OnlyByte<u8> {}

// A field's impl doesn't get to say what the associated type is.

struct ByOnly<T, U>(*const T, OnlyByte<U>);

impl<T: Base> Copy for ByOnly<T, T::Out> {}

struct ByOnlyWithToken<'a, T, U>(*const T, OnlyByte<U>, Token<'a>);

impl<'a, T: Base> Copy for ByOnlyWithToken<'a, T, T::Out> {}

struct ByProjection<T, U>(Points<T, U>);

impl<T: Base + Other> Copy for ByProjection<T, T::Else> {}

struct ByProjectionWithToken<'a, T, U>(Points<T, U>, Token<'a>);

impl<'a, T: Base + Other> Copy for ByProjectionWithToken<'a, T, T::Else> {}

// Lifetimes count too.

struct AnyToken<'a, T, U>(*const T, U, Token<'a>);

impl<'a, T: Base> Copy for AnyToken<'a, T, T::Out> where T::Out: Copy {}

struct AnyOut<'a>(Points<bool, Token<'a>>);

impl<'a> Copy for AnyOut<'a> {}

impl Clone for Token<'static> {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl<T: Base> Clone for Holds<T, T::Out> where T::Out: Copy {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl<T: Base> Clone for Points<T, T::Out> {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl<T: Base> Clone for Beside<'static, T, T::Out> {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl<T: Sub> Clone for Behind<'static, T> {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl Clone for OnlyByte<u8> {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl<T: Base> Clone for ByOnly<T, T::Out> {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl<'a, T: Base> Clone for ByOnlyWithToken<'a, T, T::Out> {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl<T: Base + Other> Clone for ByProjection<T, T::Else> {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl<'a, T: Base + Other> Clone for ByProjectionWithToken<'a, T, T::Else> {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl<'a, T: Base> Clone for AnyToken<'a, T, T::Out> where T::Out: Copy {
    fn clone(&self) -> Self {
        loop {}
    }
}

impl<'a> Clone for AnyOut<'a> {
    fn clone(&self) -> Self {
        loop {}
    }
}
