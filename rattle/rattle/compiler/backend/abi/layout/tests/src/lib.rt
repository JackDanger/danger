// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds declarations, for the tests and the benchmark.

#![targets("x86_64-linux")]
#![dialect(Rust)]

#[cfg(test)]
mod tests;

use base::ItemId;
use layout::{Item, Items, Layouts};
use limits::CompilationConfig;
use mir::{Declaration, Generics, Impl, List, Repr, Term, TermBuf, Ty, TypeDefinition, VariantBuf};

pub const OPTION: u64 = 0;

pub const RESULT: u64 = 1;

pub const PAIR: u64 = 2;

pub const PHANTOM: u64 = 3;

pub const VEC: u64 = 4;
/// An impl whose parts are `Vec<T>` and `T`.
pub const VEC_ITERATOR: u64 = 5;
/// Takes an iterator and its witness, and holds the iterator and an `Option` of its item.
pub const PEEKABLE: u64 = 6;

pub const FIRST_OWN: u64 = 7;

/// A type, an impl, or a function's terms.
#[derive(Drop)]
pub struct Draft {
    parameter_count: u32,
    terms: TermBuf,
    variants: VariantBuf,
}

impl Draft {
    #[total]
    pub fn new(parameter_count: u32) -> Self {
        Draft {
            parameter_count,
            terms: TermBuf::new(),
            variants: VariantBuf::new(),
        }
    }

    pub fn term(&mut self, term: &Term<'_>) -> u32 {
        self.terms.push(term).saturating_add(self.parameter_count)
    }

    pub fn named(&mut self, id: u64, arguments: &[u32]) -> u32 {
        self.term(&Term::Named(ItemId::from_bits(id), List::new(arguments)))
    }

    pub fn witness(&mut self, id: u64, arguments: &[u32]) -> u32 {
        self.term(&Term::Impl(ItemId::from_bits(id), List::new(arguments)))
    }

    pub fn variant(&mut self, fields: &[Ty]) {
        self.variants.push(&List::new(fields));
    }

    #[total]
    pub fn generics(&self) -> Generics<'_> {
        Generics {
            parameter_count: self.parameter_count,
            terms: self.terms.as_list(),
        }
    }

    #[total]
    pub fn as_type<'a>(&'a self, repr: Repr<'a>) -> Declaration<'a> {
        Declaration::Type(TypeDefinition {
            generics: self.generics(),
            variants: self.variants.as_list(),
            repr,
            hides_niche: false,
        })
    }

    #[total]
    pub fn as_impl<'a>(&'a self, parts: &'a [u32]) -> Declaration<'a> {
        Declaration::Impl(Impl {
            trait_id: ItemId::from_bits(0),
            generics: self.generics(),
            parts: List::new(parts),
            methods: List::empty(),
            constants: List::empty(),
        })
    }
}

/// An item's id is its index.
#[derive(Drop)]
pub struct Program {
    limits: CompilationConfig,
    items: Vec<Item>,
}

impl<'a> Items<'a> for &'a Program {
    #[total]
    fn get(&mut self, id: ItemId) -> Option<&'a Item> {
        let program: &'a Program = *self;
        program.items.get(id.to_bits() as usize)
    }

    #[total]
    fn limits(&self) -> CompilationConfig {
        self.limits
    }
}

impl Program {
    pub fn new() -> Self {
        Program::with_limits(CompilationConfig::default())
    }

    /// Has the items above.
    pub fn with_limits(limits: CompilationConfig) -> Self {
        let mut program = Program {
            limits,
            items: Vec::new(),
        };
        program.add_type(&two_variants(1, &[], &[Ty::Term(0)]));
        program.add_type(&two_variants(2, &[Ty::Term(0)], &[Ty::Term(1)]));
        program.add_type(&one_variant(2, &[Ty::Term(0), Ty::Term(1)]));
        program.add_type(&one_variant(1, &[]));

        let mut vec = one_variant(1, &[Ty::NonNull, Ty::Usize, Ty::Usize, Ty::Term(1)]);
        vec.named(PHANTOM, &[0]);
        program.add_type(&vec);

        let mut iterator = Draft::new(1);
        iterator.named(VEC, &[0]);
        program.add(&iterator.as_impl(&[1, 0]));

        let mut peekable = one_variant(2, &[Ty::Term(0), Ty::Term(3)]);
        peekable.term(&Term::Part(1, 1));
        peekable.named(OPTION, &[2]);
        program.add_type(&peekable);
        program
    }

    pub fn add(&mut self, declaration: &Declaration<'_>) -> u64 {
        let id = self.items.len() as u64;
        let mut item = Item::new(ItemId::from_bits(id), declaration);
        let mut earlier: &Program = self;
        assert!(item.lay_out(&mut earlier).is_ok());

        self.items.push(item);
        id
    }

    pub fn add_type(&mut self, draft: &Draft) -> u64 {
        self.add(&draft.as_type(Repr::default()))
    }

    pub fn layouts(&self, function: &Draft) -> Layouts<'_> {
        let mut items = self;
        let Ok(layouts) = Layouts::new(&function.generics(), &mut items) else {
            panic!("an item is missing")
        };
        layouts
    }
}

pub fn one_variant(parameter_count: u32, fields: &[Ty]) -> Draft {
    let mut draft = Draft::new(parameter_count);
    draft.variant(fields);
    draft
}

pub fn two_variants(parameter_count: u32, first: &[Ty], second: &[Ty]) -> Draft {
    let mut draft = one_variant(parameter_count, first);
    draft.variant(second);
    draft
}
