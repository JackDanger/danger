// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One of a method's own bounds meets a condition of another's trait.

pub trait Feed {
    type Mark: Drop;

    fn mark(&self) -> Self::Mark;
}

pub trait Fault<I: Feed> {
    fn at(mark: I::Mark) -> Self;
}

pub trait Step<I, E> {
    fn fail(&self, input: &I) -> E
    where
        I: Feed,
        E: Fault<I>;

    fn fail_early(&self, input: &I) -> E
    where
        I: Feed,
        E: Fault<I>,
    {
        self.fail(input)
    }

    fn fail_on<J: Feed, F: Fault<J>>(&self, input: &J) -> F {
        F::at(input.mark())
    }
}

pub struct Never;

impl<I, E> Step<I, E> for Never {
    #[total]
    fn fail(&self, input: &I) -> E
    where
        I: Feed,
        E: Fault<I>,
    {
        E::at(input.mark())
    }
}

impl Feed for u8 {
    type Mark = u8;

    fn mark(&self) -> u8 {
        *self
    }
}

impl Fault<u8> for u16 {
    fn at(mark: u8) -> u16 {
        u16::from(mark)
    }
}

#[total]
fn fail<I: Feed, E: Fault<I>, P: Step<I, E>>(step: &P, input: &I) -> E {
    step.fail(input)
}

fn by_defaults<I: Feed, E: Fault<I>, P: Step<I, E>>(step: &P, input: &I) -> (E, E) {
    (step.fail_early(input), step.fail_on(input))
}

pub fn at_a_byte() -> (u16, (u16, u16)) {
    (fail(&Never, &1u8), by_defaults(&Never, &2u8))
}
