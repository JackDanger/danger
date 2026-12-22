// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dialect's rules that don't panic. The status is the first that fails, or 0.

#![dialect(Rust)]

use core::ops::{AddAssign, Neg};

trait Base {
    type Item;
}

trait Left: Base {
    fn item(&self) -> &Self::Item;
}

trait Right: Base {}

trait Near {
    fn is_near(&self) -> bool {
        true
    }
}

trait Far {
    fn is_near(&self) -> bool {
        false
    }
}

impl Base for u8 {
    type Item = u8;
}

impl Left for u8 {
    fn item(&self) -> &u8 {
        self
    }
}

impl Right for u8 {}
impl Near for u8 {}
impl<T> Far for &T {}

/// Only the other bound says that the item is a `u8`.
fn takes_the_near_method<A: Right<Item = u8> + Left>(source: &A) -> bool {
    source.item().is_near()
}

fn casts_wrap_and_saturate(large: u32, float: f64) -> bool {
    large as u8 == 44 && -1i8 as u16 == 65535 && float as u8 == 255 && -float as u8 == 0
}

fn floats_may_be_nan(zero: f64) -> bool {
    let nan = zero / zero;
    nan != nan && nan as i32 == 0 && (zero - 1.0).sqrt().is_nan()
}

struct Meters(i32);

impl AddAssign<i32> for Meters {
    fn add_assign(&mut self, more: i32) {
        self.0 += more;
    }
}

impl Neg for Meters {
    type Output = i32;

    fn neg(self) -> i32 {
        -self.0
    }
}

fn loops_and_operators_call_traits(steps: &[i32]) -> bool {
    let mut distance = Meters(0);
    for step in steps {
        for _ in 0..3 {
            distance += step * 2;
        }
    }
    -distance == -18
}

struct Digit<'a>(u32, &'a mut u32);

impl Drop for Digit<'_> {
    fn drop(&mut self) {
        *self.1 = *self.1 * 10 + self.0;
    }
}

struct Guard<'a>(Digit<'a>);

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        *self.0.1 = 1;
    }
}

struct Holder<T>(T);

fn ignore<T>(_value: T) {}

fn fields_drop_after_their_owner() -> bool {
    let mut log = 0;
    ignore(Holder(Guard(Digit(2, &mut log))));
    log == 12
}

const BYTES: [u8; 2] = [1 + 2, 300u32 as u8];

trait Depth {
    fn depth() -> u8;
}

impl Depth for &u8 {
    fn depth() -> u8 { 1 }
}

impl Depth for &&u8 {
    fn depth() -> u8 { 2 }
}

fn noting<T: Depth>(value: T, depth: &mut u8) -> T {
    *depth = T::depth();
    value
}

impl<T> core::ops::Deref for Kept<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

fn a_unique_reference_derefs_first(kept: &mut Kept<u8>) -> bool {
    use core::ops::Deref;
    kept.deref().0 == 1
}

trait Bytes: Iterator<Item = u8> {}

fn a_later_bound_fixes_the_item<I: DoubleEndedIterator + Bytes>(mut bytes: I) -> Option<u8> {
    bytes.next_back()
}

struct Kept<T>(T);

impl<T: Copy> Kept<T> {
    fn is_inherent(&self) -> bool {
        true
    }
}

trait Fallback {
    fn is_inherent(&self) -> bool {
        false
    }
}

impl<T> Fallback for Kept<T> {}

fn later_patterns_tell_every_arm() -> bool {
    let mut best = None;
    best = Some(match best {
        None => (1u8, true),
        Some((count, flag)) => (count, flag),
    });
    best == Some((1, true))
}

fn later_arms_learn_nothing(flag: bool, once: &u8, twice: &&u8) -> bool {
    let (mut slot, mut depth) = (None, 0);
    slot = Some(match flag {
        true => {
            let _decided: Option<&u8> = slot;
            once
        }
        false => noting(twice, &mut depth),
    });
    slot.is_some() && depth == 2
}

fn clones_what_is_assumed_copy<T>(pair: &[T; 2]) -> bool where [T; 2]: Copy {
    let _cloned: [T; 2] = pair.clone();
    true
}

struct Numbers<T>(T);

impl Iterator for Numbers<u8> {
    type Item = bool;

    fn next(&mut self) -> Option<bool> { Some(self.0 == 7) }
}

impl IntoIterator for Numbers<i32> {
    type Item = bool;
    type IntoIter = Numbers<u8>;

    fn into_iter(self) -> Numbers<u8> { Numbers(7) }
}

impl From<Numbers<u8>> for Numbers<i32> {
    fn from(_other: Numbers<u8>) -> Self {
        Numbers(2)
    }
}

fn unchanged<T>(value: T) -> T {
    value
}

fn apply<T>(function: fn(T) -> T, value: T) -> T {
    function(value)
}

fn a_pointer_parameter_decides_no_number(pointer: fn(u8) -> u8) -> bool {
    apply(unchanged, 300) > 255 && apply(pointer, 1) == 1
}

fn converts_to_a_defaulted_error() -> bool {
    let attempt = |early: bool| {
        if early {
            return Err(Numbers(0));
        }
        Err(Numbers(1u8))?;
        Ok(())
    };
    matches!(attempt(false), Err(Numbers(2)))
}

fn for_asks_a_defaulted_number() -> bool {
    for was_converted in Numbers(1) {
        return was_converted;
    }
    false
}

unsafe trait Tag {}

unsafe impl Tag for &u8 {}

struct Tagged<A: Tag>(A);
struct HoldsTagged<A: Tag>(Tagged<A>);

fn an_unsafe_bound_keeps_variance<'a>(long: HoldsTagged<&'static u8>) -> HoldsTagged<&'a u8> { long }

fn main() -> u8 {
    let results = [
        casts_wrap_and_saturate(300, 300.0),
        takes_the_near_method(&0u8),
        floats_may_be_nan(0.0),
        loops_and_operators_call_traits(&[1, 2]),
        fields_drop_after_their_owner(),
        BYTES[0] + BYTES[1] == 47,
        later_arms_learn_nothing(false, &1, &&1),
        later_patterns_tell_every_arm(),
        a_unique_reference_derefs_first(&mut Kept(1)),
        Kept(1u8).is_inherent() && !Kept(&mut 1u8).is_inherent(),
        [Kept(1u8); 1].len() == 1,
        for_asks_a_defaulted_number(),
        converts_to_a_defaulted_error(),
        a_pointer_parameter_decides_no_number(unchanged),
        clones_what_is_assumed_copy(&[1u8, 2]),
    ];
    for index in 0..results.len() {
        if !results[index] {
            return index as u8 + 1;
        }
    }
    0
}
