// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How each value is passed, and where its words travel.

ghost { from Rattle.o3_graph.specs.Meaning use place_of };
ghost { from Rattle.o3_tracking.specs.Arguments use result_places };
ghost {
  from Rattle.to_mid.specs.Internal.Calls use
    HandsOut, by_size_at, direct_at, direct_result_at, in_so_many, indirect_at, passing_for,
    taken_of
};
ghost { from Rattle.x64_backend.specs.Meaning use passing_from };
ghost { from Rattle.x64_backend.types use signature-Passing as Passing };
ghost {
  from Rattle.x64_refinement.specs.Convention use in_many_words, in_float, in_word, none_taken
};
ghost { from std.List use map };

use crate::function::Lowering;
use base::IdVec;
use ids::{At, Class};
use layout::{Kind, ShapeId};
use mir::{IntTy, Ty};
use x64_backend::Passing;

pub(crate) fn passing_in(words: u64) -> Passing
    ensures in_registers { result ≢ Passing.Address }
    ensures value { passing_from result ≡ in_so_many words }
{
    match words {
        0 => Passing::Nothing,
        1 => Passing::Word,
        _ => Passing::TwoWords,
    }
}

pub(crate) fn result_locations(passing: Passing) -> Vec<At>
    ensures { map place_of result ≡ result_places (passing_from passing) }
{
    match passing {
        Passing::Nothing | Passing::Address => Vec::new(),
        Passing::Word => vec![FIRST_RESULT],
        Passing::TwoWords => vec![FIRST_RESULT, SECOND_RESULT],
        Passing::ManyWords(count) => first_results(count),
        Passing::Float => vec![FLOAT_RESULT],
    }
}

/// How a direct call passes an argument whose declared type isn't generic.
pub(crate) fn direct(pass: &Lowering<'_>, shape: ShapeId) -> Passing
    ensures { passing_from result ≡ direct_at pass.now.layouts.now shape }
{
    match (pass.layouts.kind(shape), pass.layouts.layout(shape).size()) {
        (Kind::Scalar(Ty::Float(_) | Ty::MaybeNan(_)), _) => Passing::Float,
        (_, 0) => Passing::Nothing,
        (_, 1..=8) => Passing::Word,
        (_, 9..=16) => Passing::TwoWords,
        _ => Passing::Address,
    }
}

/// How it gives such a result back.
pub(crate) fn direct_result(pass: &Lowering<'_>, shape: ShapeId) -> Passing
    ensures { passing_from result ≡ direct_result_at pass.now.layouts.now shape }
{
    match pass.layouts.kind(shape) {
        Kind::Scalar(Ty::Float(_) | Ty::MaybeNan(_)) => Passing::Float,
        _ => by_size(pass, shape),
    }
}

/// How a call through a descriptor passes an argument.
pub(crate) fn indirect(pass: &Lowering<'_>, shape: ShapeId) -> Passing
    ensures { passing_from result ≡ indirect_at pass.now.layouts.now shape }
{
    match pass.layouts.kind(shape) {
        Kind::Scalar(Ty::Int(IntTy::U128 | IntTy::I128)) => Passing::Address,
        Kind::Scalar(_) => Passing::Word,
        _ => Passing::Address,
    }
}

/// How it gives a result back.
pub(crate) fn by_size(pass: &Lowering<'_>, shape: ShapeId) -> Passing
    ensures { passing_from result ≡ by_size_at pass.now.layouts.now shape }
{
    match pass.layouts.layout(shape).size() {
        0 => Passing::Nothing,
        1..=8 => Passing::Word,
        9..=16 => Passing::TwoWords,
        size @ 17..=56 => Passing::ManyWords(size.div_ceil(8) as u8),
        _ => Passing::Address,
    }
}

const WORD_REGISTERS: [u8; 6] = [7, 6, 2, 1, 8, 9];

const FLOAT_REGISTERS: u8 = 8;

pub const DESCRIPTOR: At = At::Gpr { n: 10 };

pub const RESULT_ADDRESS: At = At::Gpr { n: 11 };

pub const FIRST_RESULT: At = At::Gpr { n: 0 };

pub const SECOND_RESULT: At = At::Gpr { n: 2 };

fn first_results(count: u8) -> Vec<At>
    ensures { map place_of result ≡ result_places (in_many_words count) }
{
    let mut places = vec![
        FIRST_RESULT,
        SECOND_RESULT,
        At::Gpr { n: 1 },
        At::Gpr { n: 6 },
        At::Gpr { n: 7 },
        At::Gpr { n: 8 },
        At::Gpr { n: 9 },
    ];
    places.truncate(count as usize);
    places
}

pub const FLOAT_RESULT: At = At::Xmm { n: 0 };

/// Where each word of a call travels.
pub type Locations = IdVec<(), At>;

/// Hands out a call's locations in order.
#[derive(Clone, Copy)]
pub struct Slots {
    words: usize,
    floats: u8,
    stack: u32,
}

impl Slots {
    pub fn new() -> Slots
        ensures { taken_of result ≡ none_taken }
    {
        Slots {
            words: 0,
            floats: 0,
            stack: 0,
        }
    }

    /// Adds the next location to those given, which include each that is on the stack.
    pub fn next(&mut self, class: Class, given: &mut Locations) -> At
        requires { self.old.stack ≤ length given.old }
        ensures value { HandsOut self.old self.new (passing_for class) result }
        ensures rows { given.new ≡ given.old ++ [ result ] }
        ensures count { self.new.stack ≤ self.old.stack + 1 }
    {
        if class == Class::Float {
            self.next_float(given)
        } else {
            self.next_word(given)
        }
    }

    fn next_word(&mut self, given: &mut Locations) -> At
        requires { self.old.stack ≤ length given.old }
        ensures value { HandsOut self.old self.new in_word result }
        ensures rows { given.new ≡ given.old ++ [ result ] }
        ensures count { self.new.stack ≤ self.old.stack + 1 }
    {
        if self.words < 6 {
            self.words += 1;
            let location = At::Gpr {
                n: WORD_REGISTERS[self.words - 1],
            };
            given.push(location);
            return location;
        }

        let nth = self.stack;
        given.push(At::Stack { nth });
        let holds = nth < given.len();
        prove! { holds ≡ true };
        self.stack = nth + 1;
        At::Stack { nth }
    }

    fn next_float(&mut self, given: &mut Locations) -> At
        requires { self.old.stack ≤ length given.old }
        ensures value { HandsOut self.old self.new in_float result }
        ensures rows { given.new ≡ given.old ++ [ result ] }
        ensures count { self.new.stack ≤ self.old.stack + 1 }
    {
        if self.floats < FLOAT_REGISTERS {
            self.floats += 1;
            let location = At::Xmm { n: self.floats - 1 };
            given.push(location);
            return location;
        }
        self.next_word(given)
    }
}

pub fn class_at(location: At) -> Class {
    match location {
        At::Xmm { .. } => Class::Float,
        At::Gpr { .. } | At::Stack { .. } => Class::Int,
    }
}
