// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The generator's own types, and how an item names them in MIR.
//!
//! Every type parameter is followed by its witness for the one trait, which `items.rt` describes.

use crate::generator::Generator;
use crate::program::{impl_id, type_id};
use mir::Format::{Binary32, Binary64};
use mir::IntTy::*;
use mir::{List, Term, TermIndex, Ty};

pub const SCALARS: [Ty; 20] = [
    Ty::Unit,
    Ty::Bool,
    Ty::Usize,
    Ty::Isize,
    Ty::RawPointer,
    Ty::NonNull,
    Ty::Int(U8),
    Ty::Int(U16),
    Ty::Int(U32),
    Ty::Int(U64),
    Ty::Int(I8),
    Ty::Int(I16),
    Ty::Int(I32),
    Ty::Int(I64),
    Ty::Int(U128),
    Ty::Int(I128),
    Ty::Float(Binary32),
    Ty::Float(Binary64),
    Ty::MaybeNan(Binary32),
    Ty::MaybeNan(Binary64),
];

// The scalars' impls come first, and then these.
pub const ARRAY_IMPL: u32 = 20;

pub const UNINIT_IMPL: u32 = 21;

pub const FIRST_NAMED_IMPL: u32 = 22;

/// About how many scalars a type may hold.
const HEAVIEST: u32 = 20;

/// A position in the generator's list of types.
pub type TypeId = u32;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Type {
    Scalar(Ty),
    Parameter(TermIndex),
    /// The associated type of a parameter, or of another of these.
    Inner(TypeId),
    /// A definition and its arguments, of which the unused ones are `()`.
    Named(u32, TypeId, TypeId),
    Array(TypeId, u32),
    /// `Self` in the impl for arrays, whose length is a parameter.
    OpenArray,
    /// The generator keeps its contents initialized.
    Uninit(TypeId),
}

#[derive(Drop)]
pub struct Definition {
    pub parameter_count: u32,
    pub variants: Vec<Vec<TypeId>>,
    /// The variants that values are made of. The rest are uninhabited, or only take up tags.
    pub used: Vec<u32>,
}

impl Generator {
    pub fn intern(&mut self, ty: Type) -> TypeId {
        for index in 0..self.types.len() {
            if self.types[index] == ty {
                return index as u32;
            }
        }

        self.types.push(ty);
        self.types.len() as u32 - 1
    }

    pub fn view(&self, ty: TypeId) -> Type {
        self.types[ty as usize]
    }

    pub fn scalar(&mut self, ty: Ty) -> TypeId {
        self.intern(Type::Scalar(ty))
    }

    /// Fills in the first two type parameters.
    pub fn substitute(&mut self, ty: TypeId, first: TypeId, second: TypeId) -> TypeId {
        let filled = match self.view(ty) {
            Type::Parameter(0) => return first,
            Type::Parameter(_) => return second,
            Type::Inner(outer) => {
                let outer = self.substitute(outer, first, second);
                return self.inner(outer);
            }
            Type::Named(definition, a, b) => {
                let a = self.substitute(a, first, second);
                Type::Named(definition, a, self.substitute(b, first, second))
            }
            Type::Array(element, count) =>
                Type::Array(self.substitute(element, first, second), count),
            Type::Uninit(inner) => Type::Uninit(self.substitute(inner, first, second)),
            other => other,
        };
        self.intern(filled)
    }

    /// A type's first argument, or else the type itself.
    pub fn inner(&mut self, ty: TypeId) -> TypeId {
        match self.view(ty) {
            Type::Parameter(_) | Type::Inner(_) => self.intern(Type::Inner(ty)),
            Type::Named(definition, first, _)
                if self.definitions[definition as usize].parameter_count > 0 =>
                first,
            Type::Array(inner, _) | Type::Uninit(inner) => inner,
            Type::OpenArray => self.intern(Type::Parameter(0)),
            _ => ty,
        }
    }

    pub fn fields(&mut self, ty: TypeId, variant: u32) -> Vec<TypeId> {
        let mut fields = Vec::new();

        match self.view(ty) {
            Type::Named(definition, first, second) => {
                let count = self.definitions[definition as usize].variants[variant as usize].len();
                for index in 0..count {
                    let declared =
                        self.definitions[definition as usize].variants[variant as usize][index];
                    fields.push(self.substitute(declared, first, second));
                }
            }
            Type::Array(element, count) => fields.resize(count as usize, element),
            _ => {}
        }

        fields
    }

    pub fn used_variants(&self, ty: TypeId) -> Vec<u32> {
        match self.view(ty) {
            Type::Named(definition, _, _) => self.definitions[definition as usize].used.clone(),
            _ => vec![0],
        }
    }

    pub fn any_type(&mut self) -> TypeId {
        if self.prefers_large && !self.random.one_in(3) {
            return self.large_type();
        }
        loop {
            let ty = self.type_within(2);
            if self.weight(ty) <= HEAVIEST {
                return ty;
            }
        }
    }

    /// There are few of these, so that two values often have the same one.
    fn large_type(&mut self) -> TypeId {
        let (unit, word) = (self.scalar(Ty::Unit), self.scalar(Ty::Int(U64)));
        let definition = self.random.below(self.definitions.len() as u32 + 2);

        if self
            .definitions
            .get(definition as usize)
            .is_some_and(|it| it.parameter_count == 0)
        {
            let ty = self.intern(Type::Named(definition, unit, unit));
            if self.weight(ty) <= HEAVIEST {
                return ty;
            }
        }
        let row = self.intern(Type::Array(word, 5));
        if self.random.one_in(3) {
            self.intern(Type::Array(row, 2))
        } else {
            row
        }
    }

    fn type_within(&mut self, depth: u32) -> TypeId {
        if !self.open_types.is_empty() && self.random.one_in(3) {
            return self.random.pick(&self.open_types);
        }

        let choice = if depth == 0 { 0 } else { self.random.below(10) };
        let ty = match choice {
            4 => Type::Uninit(self.type_within(depth - 1)),
            5 => {
                let element = self.type_within(depth - 1);
                Type::Array(element, self.random.pick(&[0, 1, 2, 3, 3, 5, 7, 9, 13, 17]))
            }
            6.. if !self.definitions.is_empty() => {
                let definition = self.random.below(self.definitions.len() as u32);
                let count = self.definitions[definition as usize].parameter_count;

                let first = if count > 0 {
                    self.type_within(depth - 1)
                } else {
                    self.scalar(Ty::Unit)
                };
                let second = if count > 1 {
                    self.type_within(depth - 1)
                } else {
                    self.scalar(Ty::Unit)
                };
                Type::Named(definition, first, second)
            }
            _ if self.prefers_bytes && !self.random.one_in(3) => Type::Scalar(Ty::Int(U8)),
            _ => Type::Scalar(match self.random.pick(&SCALARS) {
                Ty::Int(U128 | I128) if self.is_dense => Ty::Int(U32),
                scalar => scalar,
            }),
        };
        self.intern(ty)
    }

    fn weight(&mut self, ty: TypeId) -> u32 {
        match self.view(ty) {
            Type::Scalar(_) => 1,
            Type::Parameter(_) | Type::Inner(_) | Type::OpenArray => 6,
            Type::Uninit(inner) => self.weight(inner),
            Type::Named(..) | Type::Array(..) => {
                let mut heaviest = 1;
                for variant in self.used_variants(ty) {
                    let mut sum = 0;
                    for field in self.fields(ty, variant) {
                        sum += self.weight(field);
                    }
                    heaviest = if sum > heaviest { sum } else { heaviest };
                }
                heaviest
            }
        }
    }

    pub fn ty(&mut self, ty: TypeId) -> Ty {
        match self.view(ty) {
            Type::Scalar(scalar) => scalar,
            _ => Ty::Term(self.term(ty)),
        }
    }

    pub fn term(&mut self, ty: TypeId) -> TermIndex {
        if let Some(term) = find(&self.type_terms, ty) {
            return term;
        }

        let term = match self.view(ty) {
            Type::Scalar(scalar) => self.add_term(Term::Type(scalar)),
            Type::Parameter(index) => index,
            Type::Inner(outer) => self.part(outer, 1),
            Type::Named(definition, first, second) => {
                let mut arguments = Vec::new();
                for index in 0..self.definitions[definition as usize].parameter_count {
                    arguments.push(self.term(if index == 0 { first } else { second }));
                }
                self.add_term(Term::Named(type_id(definition), List::new(&arguments)))
            }
            Type::Array(element, count) if count % 2 == 0 => {
                let element = self.ty(element);
                self.add_term(Term::FixedArray(element, count as u64))
            }
            Type::Array(element, count) => {
                let element = self.term(element);
                let count = self.add_term(Term::Const(count as u64));
                self.add_term(Term::Array(element, count))
            }
            Type::OpenArray => self.add_term(Term::Array(0, 2)),
            Type::Uninit(inner) => {
                let inner = self.ty(inner);
                self.add_term(Term::MaybeUninit(inner))
            }
        };

        self.type_terms.push((ty, term));
        term
    }

    pub fn witness(&mut self, ty: TypeId) -> TermIndex {
        if let Some(term) = find(&self.witness_terms, ty) {
            return term;
        }

        let mut arguments = Vec::new();
        let index = match self.view(ty) {
            Type::Parameter(index) => return index + 1,
            Type::Inner(outer) => return self.part(outer, 2),
            Type::Scalar(scalar) => scalar_impl(scalar),
            Type::Named(definition, first, second) => {
                for index in 0..self.definitions[definition as usize].parameter_count {
                    self.push_with_witness(&mut arguments, if index == 0 { first } else { second });
                }
                FIRST_NAMED_IMPL + definition
            }
            Type::Array(element, count) => {
                self.push_with_witness(&mut arguments, element);
                arguments.push(self.add_term(Term::Const(count as u64)));
                ARRAY_IMPL
            }
            Type::OpenArray => {
                arguments.extend_from_slice(&[0, 1, 2]);
                ARRAY_IMPL
            }
            Type::Uninit(inner) => {
                self.push_with_witness(&mut arguments, inner);
                UNINIT_IMPL
            }
        };

        let term = self.add_term(Term::Impl(impl_id(index), List::new(&arguments)));
        self.witness_terms.push((ty, term));
        term
    }

    fn part(&mut self, ty: TypeId, index: u32) -> TermIndex {
        let witness = self.witness(ty);
        self.add_term(Term::Part(witness, index))
    }

    pub fn push_with_witness(&mut self, arguments: &mut Vec<TermIndex>, ty: TypeId) {
        arguments.push(self.term(ty));
        arguments.push(self.witness(ty));
    }

    pub fn add_term(&mut self, term: Term<'_>) -> TermIndex {
        self.generic_count + self.terms.push(&term)
    }
}

fn find(terms: &[(TypeId, TermIndex)], ty: TypeId) -> Option<TermIndex> {
    for &(own, term) in terms {
        if own == ty {
            return Some(term);
        }
    }
    None
}

fn scalar_impl(scalar: Ty) -> u32 {
    let mut index = 0;
    while SCALARS[index] != scalar {
        index += 1;
    }
    index as u32
}
