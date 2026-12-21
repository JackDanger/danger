// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type outlives whatever all of its trait's arguments do.

#![dialect(Rust)]

pub trait Get {
    type Out;

    fn get(&self) -> &Self::Out;
}

pub trait Pick<L> {
    type Source: Get;

    fn source(&self) -> Self::Source;
}

type Out<A, L> = <<A as Pick<L>>::Source as Get>::Out;

pub struct Holder<A: Pick<L>, L> {
    source: A::Source,
    other: L,
}

impl<A: Pick<L>, L> Holder<A, L> {
    pub fn get(&self) -> &Out<A, L> {
        self.source.get()
    }
}

pub fn passed_on<A: Pick<L>, L>(holder: &Holder<A, L>) -> &Out<A, L> {
    holder.get()
}

pub fn within_the_call<A: Pick<L>, L>(picker: &A, other: L) {
    let source = picker.source();
    Holder::<A, L> { source, other }.get();
}

pub fn in_a_closure<A: Pick<L>, L>(holder: Option<&Holder<A, L>>) -> Option<&Out<A, L>> {
    holder.map(|it| it.source.get())
}

pub async fn in_a_future<A: Pick<L>, L>(holder: &Holder<A, L>) -> &Out<A, L> {
    holder.source.get()
}

pub fn boxed<'s, A: Pick<L> + 's, L: 's>(picker: &A) -> Box<dyn Get<Out = Out<A, L>> + 's> {
    Box::new(picker.source())
}

// ---- An impl whose type borrows

impl Get for &u8 {
    type Out = u8;

    fn get(&self) -> &u8 {
        self
    }
}

impl<'b> Pick<&'b u8> for &u16 {
    type Source = &'b u8;

    fn source(&self) -> &'b u8 {
        &1
    }
}

pub fn at_an_impl<'s>(holder: &'s Holder<&u16, &u8>) -> &'s u8 {
    holder.get()
}

// ---- A wrapper meets a bound for as long as it lives

pub struct Wrapper<A, L>(pub A, pub L, pub u8);

impl<A: Pick<L>, L> Get for Wrapper<A, L> {
    type Out = u8;

    fn get(&self) -> &u8 {
        &self.2
    }
}

fn byte_of<G: Get<Out = u8>>(it: &G) -> &u8 {
    it.get()
}

pub fn as_a_bound<A: Pick<L>, L>(wrapper: &Wrapper<A, L>) -> &u8 {
    byte_of(wrapper)
}

pub fn as_a_dyn<A: Pick<L>, L>(wrapper: &Wrapper<A, L>) -> &dyn Get<Out = u8> {
    wrapper
}

// ---- A caller's bound fixes the type, so it picks shorter lifetimes

pub fn fixed<A: Pick<L, Source = X>, L, X: Get>(wrapper: &Wrapper<A, L>) -> u8 {
    *wrapper.get()
}

pub fn fixed_and_lent<'s, A: Pick<L, Source = X>, L, X: Get + 's>(
    wrapper: &'s Wrapper<A, L>,
) -> &'s u8 {
    wrapper.get()
}

// ---- Other arguments

pub trait Parse<'i> {
    type Token: Get<Out = u8>;
}

pub struct Parsed<'i, P: Parse<'i>>(P::Token, &'i u8);

pub fn with_a_lifetime<'s, 'i, P: Parse<'i>>(parsed: &'s Parsed<'i, P>) -> &'s u8 {
    parsed.0.get()
}

pub fn lifetime_passed_on<'s, 'i, P: Parse<'i>>(parsed: &'s Parsed<'i, P>) -> &'s u8 {
    with_a_lifetime(parsed)
}

pub trait Layer<L> {
    type Inner: Pick<L>;
}

pub struct Layered<Y: Layer<L>, L>(Holder<Y::Inner, L>);

pub fn nested<Y: Layer<L>, L>(layered: &Layered<Y, L>) -> &Out<Y::Inner, L>
where
    Y::Inner: Get,
{
    layered.0.get()
}

fn same<Y: Layer<L>, L: 'static>(layer: &Y) -> &Y {
    layer
}

pub fn beside_a_static_type<Y: Layer<L>, L: 'static>(layer: &Y) -> &Y {
    same::<Y, L>(layer)
}
