// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small objects to prune.

use base::{ItemId, Name};
use mir::{Generics, Impl, ImplConstant, List};
use object::{
    Code, Contents, Data, Declaration, Definition, Field, Object, Pointer, Relocation, Symbol,
};
use pool::Pool;

pub fn id(name: &str) -> ItemId {
    ItemId::root(name)
}

pub fn function(name: &str) -> Symbol {
    Symbol::Function(id(name))
}

pub fn declare(symbol: Symbol, label: &str) -> Declaration {
    Declaration::new(symbol, Name::new(label), b"current".to_vec())
}

/// Code under this symbol that refers to the target.
pub fn code(symbol: Symbol, label: &str, target: Option<Symbol>) -> Definition {
    let code = match target {
        Some(target) => Code::new(vec![0; 4], vec![Relocation::new(0, Field::Near, target)]),
        None => Code::new(Vec::new(), Vec::new()),
    };
    Definition::new(declare(symbol, label), Contents::Code(code))
}

pub fn calls(name: &str, target: Symbol) -> Definition {
    code(function(name), name, Some(target))
}

pub fn leaf(name: &str) -> Definition {
    code(function(name), name, None)
}

pub fn points_to(name: &str, target: Symbol) -> Definition {
    Definition::new(
        declare(Symbol::Static(id(name)), name),
        Contents::Constant(Data::new(vec![0; 8], vec![Pointer::new(0, target, 0)], 8)),
    )
}

pub fn impl_with_constant(name: &str, constant: &str) -> Definition {
    let constants = [ImplConstant::InStatic(id(constant))];
    let recipe = recipes::impl_recipe(
        &Impl {
            trait_id: id("Trait"),
            generics: Generics {
                parameter_count: 0,
                terms: List::empty(),
            },
            parts: List::empty(),
            constants: List::new(&constants),
            methods: List::empty(),
        },
        &mut recipes::Scratch::new(),
    );
    Definition::new(
        declare(Symbol::Recipe(id(name)), name),
        Contents::Code(recipe.expect("the recipe is small").code),
    )
}

pub fn object_of(definitions: Vec<Definition>) -> Object {
    Object::new(definitions, Vec::new())
}

/// The names of the definitions that stay, and then those of the imports.
pub fn kept(objects: Vec<Object>) -> String {
    let alone = names(&link_prune::prune(&objects, vec![id("main")], &Pool::new(1)));
    let shared = names(&link_prune::prune(&objects, vec![id("main")], &Pool::new(4)));
    assert_eq!(alone, shared);
    assert_eq!(alone, names(&crate::stored::pruned(&objects)));
    alone
}

pub fn names(pruned: &[Object]) -> String {
    let mut names = Vec::new();
    'definitions: for object in pruned {
        add_definitions(object, &mut names);
    }
    names.push("|");
    'imports: for object in pruned {
        for import in object.imports() {
            names.push(import.name().as_str());
        }
    }
    names.join(" ")
}

/// The names of the definitions that stay in one of the objects.
pub fn kept_in(objects: Vec<Object>, index: usize) -> String {
    let pruned = link_prune::prune(&objects, vec![id("main")], &Pool::new(1));
    let mut names = Vec::new();
    if let Some(object) = pruned.get(index) {
        add_definitions(object, &mut names);
    }
    names.join(" ")
}

fn add_definitions<'a>(object: &'a Object, names: &mut Vec<&'a str>) {
    'batches: for batch in object.batches() {
        'definitions: for definition in batch.definitions() {
            names.push(definition.declaration().name().as_str());
        }
    }
}
