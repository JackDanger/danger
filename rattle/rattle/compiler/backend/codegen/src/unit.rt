// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! MIR items, with their names.

ghost { from Rattle.codegen.specs.Crate use Crate };
ghost { from Rattle.codegen.specs.Formats.Unit use format as format_of_Unit };
ghost { from Rattle.codegen.specs.Formats.UnitNamed use format as format_of_Named };
ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleTables.Table use IsIn };

use base::{ItemId, Name};
use encoding::{DecodeError, Decoder, Encode, Encoder};
use mir::{BodyBuf, Entry, Function, List, PackedDeclaration, PackedFunction};
use std::marker::Model;

/// The name is for messages and the symbol table.
#[derive(Clone, Drop)]
pub struct Named<T> {
    id: ItemId,
    name: Name,
    item: T,
}

impl<T> Named<T> {
    #[total]
    pub fn new(id: ItemId, name: Name, item: T) -> Self
        ensures { result ≡ record { id = id; name = name; item = item } }
    {
        Named { id, name, item }
    }

    #[total]
    pub fn id(&self) -> ItemId
        ensures { result ≡ self.now.id }
    {
        self.id
    }

    #[total]
    pub fn name(&self) -> &Name
        ensures { result.now ≡ self.now.name }
    {
        &self.name
    }

    #[total]
    pub fn item(&self) -> &T
        ensures { result.now ≡ self.now.item }
    {
        &self.item
    }
}

impl<T: Encode> Encode for Named<T> {
    ghost format = { format_of_Named T-Encode.format };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.id().encode(out);
        self.name().encode(out);
        self.item().encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let id = ItemId::decode(input)?;
        let name = Name::decode(input)?;
        let item = T::decode(input)?;
        Ok(Named::new(id, name, item))
    }
}

/// The MIR of one source item, such as a function and its closures.
#[derive(Clone, Copy)]
pub struct Part<'u> {
    pub(crate) functions: &'u [Named<PackedFunction>],
    pub(crate) declarations: &'u [Named<PackedDeclaration>],
}

impl<'u> Part<'u> {
    #[total]
    pub fn new(
        functions: &'u [Named<PackedFunction>],
        declarations: &'u [Named<PackedDeclaration>],
    ) -> Self {
        Part {
            functions,
            declarations,
        }
    }
}

/// The MIR of any number of items.
#[derive(Drop)]
pub struct Unit {
    functions: Vec<Named<PackedFunction>>,
    declarations: Vec<Named<PackedDeclaration>>,
}

impl Model for Unit {
    ghost Value = { Crate };

    ghost Unit = {
        λ functions declarations. record { functions = functions; declarations = declarations }
    };
}

impl Unit {
    #[total]
    pub fn new(
        functions: Vec<Named<PackedFunction>>,
        declarations: Vec<Named<PackedDeclaration>>,
    ) -> Self
        ensures {
            result ≡ record { functions = functions; declarations = declarations }
        }
    {
        Unit {
            functions,
            declarations,
        }
    }

    #[total]
    pub fn functions(&self) -> &[Named<PackedFunction>]
        ensures { result.now ≡ self.now.functions }
    {
        &self.functions
    }

    #[total]
    pub fn declarations(&self) -> &[Named<PackedDeclaration>]
        ensures { result.now ≡ self.now.declarations }
    {
        &self.declarations
    }

    #[never_panics]
    pub fn ids(&self) -> Vec<ItemId> {
        let mut ids = Vec::new();
        for it in self.functions() {
            ids.push(it.id());
        }
        for it in self.declarations() {
            ids.push(it.id());
        }
        ids
    }

    #[never_panics]
    pub fn declaration(&self, id: ItemId) -> Option<&Named<PackedDeclaration>> {
        self.declarations.iter().find(|it| it.id == id)
    }

    #[total]
    pub fn is_same(&self, other: &Self) -> bool {
        if self.functions.len() != other.functions.len()
            || self.declarations.len() != other.declarations.len()
        {
            return false;
        }
        for index in 0..self.functions.len() {
            let (a, b) = (&self.functions[index], &other.functions[index]);
            if a.id != b.id || a.name != b.name || !a.item.is_same(&b.item) {
                return false;
            }
        }
        for index in 0..self.declarations.len() {
            let (a, b) = (&self.declarations[index], &other.declarations[index]);
            if a.id != b.id || a.name != b.name || !a.item.is_same(&b.item) {
                return false;
            }
        }
        true
    }
}

impl Encode for Unit {
    ghost format = { format_of_Unit };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        out.write_list(self.functions());
        out.write_list(self.declarations());
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let functions = input.read_list()?;
        let declarations = input.read_list()?;
        Ok(Unit::new(functions, declarations))
    }
}

#[never_panics]
pub fn without_body(function: &PackedFunction) -> PackedFunction {
    let Function {
        generics,
        parameters,
        result,
        ..
    } = function.get();
    let body = BodyBuf::new();
    PackedFunction::new(&Function {
        generics,
        parameters,
        result,
        variables: List::new(&[]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

#[never_panics]
pub(crate) fn find<T>(items: &[Named<T>], id: ItemId) -> Option<&Named<T>>
    ensures { IfSome result (λ it. IsIn it.now items.now × (it.now.id ≡ id)) }
{
    for found in items {
        if found.id().to_bits() == id.to_bits() {
            return Some(found);
        }
    }
    None
}
