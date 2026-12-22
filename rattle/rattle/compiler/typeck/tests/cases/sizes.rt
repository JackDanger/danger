// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds about sizes, and what can stand in for a `?Sized` parameter.
#![dialect(Rust)]

trait Whole: Sized { fn whole(&self) -> u8 where Self: Sized; }

impl Whole for u8 { fn whole(&self) -> u8 { 1 } }

fn sized_asks_nothing<T: Sized>(_value: T, _other: impl Sized) -> impl Sized { 1u8.whole() }

trait Name { fn name(&self) -> u8; }

impl Name for str { fn name(&self) -> u8 { 2 } }

impl Name for &str { fn name(&self) -> u8 { 3 } }

fn name_of<T: Name + ?Sized>(value: &T) -> u8 { value.name() }

// UnsizedArgument
fn no_stand_in(text: &str) -> u8 { name_of(text) }

fn pass<T: ?Sized>(value: &T) -> &T { value }

// UnsizedArgument
fn no_stand_in_returns(text: &str) { pass(text); }

// Unsupported
fn size_of_a_reference<T: ?Sized>(_value: &T) -> usize { core::mem::size_of::<Option<&T>>() }

// Unsupported
fn size_of_a_pair<T: ?Sized>(value: &T) -> usize { core::mem::size_of_val(&(value, 1u8)) }

struct Counted<T: ?Sized> { count: usize, value: T }

fn size_of_its_holder<T: ?Sized>(counted: &Counted<T>) -> usize { core::mem::size_of_val(counted) }

fn id_of<T: core::any::Any + ?Sized>(_value: &T) -> core::any::TypeId { core::any::TypeId::of::<T>() }

// UnsizedArgument
fn no_stand_in_has_an_id(text: &'static str) { id_of(text); }

trait Take<N> { fn take(self, number: N); }

impl Take<u8> for &str { fn take(self, _number: u8) {} }

impl<T: ?Sized> Take<i32> for &T { fn take(self, _number: i32) {} }

// UnsatisfiedBound
fn not_the_only_impl(text: &str) { text.take(1) }

trait Depth { fn depth(&self) -> u8 { 0 } }

impl Depth for [u8] {}

// Unresolved
fn default_needs_a_type(bytes: &[u8]) -> u8 { bytes.depth() }

// Unsupported
fn address<T: ?Sized>(value: &T) -> *const T { value }

fn around<A: ?Sized + AsRef<[u8]>, B>(first: &A, _between: B, last: &A) -> usize { first.as_ref().len() + last.as_ref().len() }

fn one_text_for_all(text: &str) -> usize { around(text, text, text) }

fn beside<A: ?Sized, B>(_first: &A, _value: B, _borrowed: &B) {}

// MismatchedTypes
fn no_stand_in_for_a_size(text: &str) { beside(text, text, text) }

fn a_unique_slice_lends(bytes: &mut [u8]) -> usize { around(bytes, 0u8, bytes) + bytes.len() }
