// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The descriptions that have others of their kind inside them.
//!
//! A `draft_*` or `pass_*` method builds the top of one, and leaves those inside it as [`Wanted`].

use crate::Error;
use crate::terms::word;
use crate::values::{Arguments, Value, Values};
use antt::Term;
use drafts::Part;
use types::FamilyRef;

pub type Draft<'a> = drafts::Draft<Wanted<'a>, After<'a>, Error>;

#[derive(Drop)]
pub enum Wanted<'a> {
    Description(Value<'a>),
    InMir(Value<'a>),
    Members(Value<'a>),
    Dropped(Value<'a>, Arguments<'a>),
    Dropping(Value<'a>, Arguments<'a>),
    /// Of a `dyn`'s bound that has no variable.
    DefaultContract(Value<'a>),
}

#[derive(Drop)]
pub enum After<'a> {
    // These apply the term to more arguments.
    Pass(Value<'a>),
    PassParts(Value<'a>),
    /// Like `Pass`, without the members of the witness and of its parts.
    PassDefaulted(Value<'a>),
    PassFamily(FamilyRef<'a>, Value<'a>),
    PassFamilyBounds(Value<'a>),
    PassTable(FamilyRef<'a>, Value<'a>),

    RestoreDepth(u32),
    OrUnusedWitness,
    /// The term is the result type of a function pointer with these arguments.
    SignatureWith(Arguments<'a>),
}

impl<'a> Values<'a> {
    pub fn write(&mut self, whole: Draft<'a>) -> Result<Term, Error> {
        drafts::write(self, whole)
    }

    /// A type or a constant.
    pub fn describe(&mut self, value: &Value<'a>) -> Result<Term, Error> {
        self.write(description(value))
    }

    /// What MIR has for a type, a constant or a witness.
    pub fn in_mir(&mut self, value: &Value<'a>) -> Result<Term, Error> {
        self.write(in_mir(value))
    }

    pub fn members(&mut self, witness: &Value<'a>) -> Result<Term, Error> {
        self.write(members(witness))
    }
}

pub fn draft<'a, P: Part<Wanted<'a>, After<'a>, Error>>(part: P) -> Draft<'a> {
    part.draft()
}

pub fn draft_list<'a>(items: Vec<Draft<'a>>) -> Draft<'a> {
    let mut list = draft(word("nil"));
    for item in items.into_iter().rev() {
        list = draft(word("cons")).apply(item).apply(list);
    }
    list
}

pub fn description<'a>(value: &Value<'a>) -> Draft<'a> {
    Draft::Wanted(Wanted::Description(value.clone()))
}

pub fn descriptions<'a>(values: &[Value<'a>]) -> Vec<Draft<'a>> {
    let mut all = Vec::new();
    for value in values {
        all.push(description(value));
    }
    all
}

pub fn in_mir<'a>(value: &Value<'a>) -> Draft<'a> {
    Draft::Wanted(Wanted::InMir(value.clone()))
}

pub fn members<'a>(witness: &Value<'a>) -> Draft<'a> {
    Draft::Wanted(Wanted::Members(witness.clone()))
}
