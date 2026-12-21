// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Levels that no body writes.

pub fn call<level m, F: Fn<m>(u8) -> u8>(step: &F, x: u8) -> u8
    requires { F-Fn.pre step.now x }
    ensures { F-Fn.post step.now x result }
{
    step(x)
}

/// The bound's level decides the callee's, through the impl for a reference.
pub fn by_bound<level k, F: Fn<k>(u8) -> u8>(step: &F) -> u8
    requires { F-Fn.pre step.now 1 }
{
    call(&step, 1)
}

pub fn at_zero<F: Fn<0>(u8) -> u8>(step: &F) -> u8
    requires { F-Fn.pre step.now 1 }
{
    call(step, 1)
}

/// The first use leaves the closure's level open, and the second decides it.
pub fn by_later_use() -> u8 {
    let same = |x: u8| -> u8
        requires { x ≡ 1 }
    { x };
    call(&same, 1);
    at_zero(&same)
}

pub fn by_default() -> u8 {
    call(&|x: u8| x, 1)
}

/// The closure captures one at its function's level.
pub fn capturing<level m, F: Fn<m>(u8) -> u8 + Unconditional>(step: &F) -> u8 {
    let twice = |x: u8| step(step(x));
    twice(1)
}

pub fn returned<level m>() -> impl Fn<m>(u8) -> u8 + Unconditional + Drop {
    |x: u8| x
}

pub fn use_returned() -> u8 {
    let step = returned::<0>();
    step(1)
}

pub fn boxed() -> Box<dyn FnMut<0>(u8) -> u8 + Unconditional + Drop> {
    let object = Box::new(|x: u8| x);
    object
}

pub fn use_boxed() -> u8 {
    let mut all = (boxed(), 1u8);
    (all.0)(all.1)
}

fn identity(x: u8) -> u8 {
    x
}

pub fn through(step: fn<0>(u8) -> u8) -> u8
    requires { step-fn.pre step 1 }
{
    let again = step;
    again(1)
}

pub fn by_pointer() -> u8 {
    through(identity)
}

/// It calls itself at its own level.
pub fn count_down<level m>(n: u8) {
    if n > 0 {
        count_down(n - 1);
    }
}

pub trait Twin<level m> {
    fn twin(&self) -> Self;
}

/// The hidden type has its bounds at the `dyn`'s levels.
pub fn drop_twin<level m, T: Twin<0> + Drop<m> + 'static>(it: T) {
    let object: Box<dyn Twin<0> + Drop<m>> = Box::new(it);
}

pub async fn later<level m>(x: u8) -> u8 {
    x
}

/// The two futures share a slot.
pub async fn both<level m>(x: u8) -> u8 {
    let y = later::<m>(x).await;
    later::<0>(y).await
}

#[derive(Clone, Copy)]
pub struct Tag<level m>(u8);

const LOW: Tag<0> = Tag(1);

pub trait Tagged {
    const TAG: Tag<0>;
}

/// A constant has the levels that its type is written with.
pub fn tags<T: Tagged>() -> (Tag<0>, Tag<0>) {
    (LOW, T::TAG)
}
