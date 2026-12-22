// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function with a one-word comment has that error. The rest check only if each name resolves
//! to the right item.

mod limits { pub const LIMIT: u8 = 3; pub const TWICE: u8 = 1; }

mod more_limits { pub const TWICE: u8 = 2; }

mod halves { pub struct Half {} pub(crate) const Half: u8 = 3; }

pub use halves::Half;
use limits::*;
use more_limits::*;

struct Limited { LIMIT: u8 }

fn an_import_keeps_a_less_visible_name(x: u8) { if let (Half, Half) = (x, x) {} }

// Unresolved
fn a_name_from_two_globs(x: u8) { if let TWICE = x {} }

// WrongConstructor
fn a_const_parameter<const N: usize>(x: usize) { if let N = x {} }

// Unresolved
fn a_mutable_constant(x: u8) { let mut LIMIT = x; }

// Unresolved
fn a_constant_as_shorthand(x: Limited) { let Limited { LIMIT } = x; }

trait Numbered { type Number; fn number(&self) -> Self::Number; }

impl Numbered for u8 { type Number = u8; fn number(&self) -> u8 { 0 } }

impl Numbered for &u8 { type Number = u16; fn number(&self) -> u16 { 1u16 } }

impl Numbered for [u8; 2] { type Number = u32; fn number(&self) -> u32 { 2u32 } }

fn each_impl_has_its_own_path() -> u32 { <[u8; 2] as Numbered>::number(&[0, 0]) }

mod own { pub fn drop() -> u8 { 0 } }

use drop as release;
use own::drop;

fn a_later_import_hides_the_prelude() -> u8 { release() }

#[derive(Clone, Copy)]
pub struct Chooser;

impl Chooser { pub fn choose(&self) -> bool { true } }

mod private {
    trait Choice { fn choose(self) -> u8; }

    impl Choice for super::Chooser { fn choose(self) -> u8 { 0 } }
}

mod public {
    pub trait Choice { fn choose(self) -> u16; }

    impl Choice for super::Chooser { fn choose(self) -> u16 { 0 } }
}

mod hiding {
    use super::{Chooser, public::*};

    struct Choice;

    fn a_hidden_trait_is_not_in_scope() -> bool { Chooser.choose() }
}

mod prying {
    use super::{Chooser, private::*};

    fn a_glob_brings_no_private_trait() -> bool { Chooser.choose() }
}

use public::*;

mod inner {
    use super::*;

    fn a_constant_comes_through_two_globs(x: u8) { if let (LIMIT, LIMIT) = (x, x) {} }

    fn a_trait_comes_through_two_globs() -> u16 { Chooser.choose() }
}

mod hiding_a_crate {
    use core::mem::drop as release;
    use super::reexporting::core;

    fn a_later_import_hides_a_crate() -> u8 { release() }
}

mod reexporting { pub use super::defining::core; }

mod defining { pub mod core { pub mod mem { pub fn drop() -> u8 { 0 } } } }

mod sealed {
    trait Hidden { fn pick(&self) -> u8 { 0 } }

    pub trait Shown: Hidden {}
}

trait Everywhere { fn pick(&self) -> bool { true } }

impl<T> Everywhere for T {}

fn a_private_supertrait_is_skipped<T: sealed::Shown>(x: &T) -> bool { x.pick() && T::pick(x) }

mod making { pub fn make(x: u8) -> u8 { x } }

mod guarded { pub struct Guarded(u8); }

mod mixing {
    use super::{guarded::Guarded as make, making::*};

    fn a_private_constructor_is_not_imported() -> u8 { make(0) }
}

fn a_type_parameter_hides_no_value<LIMIT>() -> u8 { LIMIT }

const WIDE: u16 = 1;

mod renaming {
    mod below {
        use self::LIMIT;
        use super::*;

        fn an_import_further_up_hides_a_glob() -> u16 { LIMIT }
    }

    use super::*;
    use WIDE as LIMIT;
}

mod unimported { pub trait Far { fn pick(&self) -> u8 { 0 } } }

trait Declares { type Item: unimported::Far; }

fn an_associated_types_bound_needs_an_import<T: Declares>(x: &T::Item) -> bool {
    x.pick() && T::Item::pick(x)
}
