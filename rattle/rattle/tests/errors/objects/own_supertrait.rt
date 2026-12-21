// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` lists its trait's supertraits, so none of them can hold it.

trait Takes<T> {}

trait Base {
    type Out;
}

trait Plain: Takes<Box<dyn Plain>> {}

trait Bound: Base
where
    Self: Takes<Box<dyn Bound<Out = u8>>>,
{}
