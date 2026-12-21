// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small objects to link.

use base::{ItemId, Name};
use link::Error;
use object::{
    Code, Contents, Data, Declaration, Definition, Field, Object, Pointer, Relocation, Rope,
    Runtime, Symbol,
};
use pool::Pool;

pub fn symbol(name: &str) -> Symbol {
    if name.starts_with("local") {
        Symbol::ThreadLocal(ItemId::root(name))
    } else {
        Symbol::Static(ItemId::root(name))
    }
}

pub fn declare(name: &str) -> Declaration {
    Declaration::new(symbol(name), Name::new(name), b"current".to_vec())
}

pub fn define(name: &str, contents: Contents) -> Definition {
    Definition::new(declare(name), contents)
}

pub fn returns() -> Contents {
    Contents::Code(Code::new(vec![0xc3], Vec::new()))
}

pub fn jumps_to(target: Symbol) -> Contents {
    Contents::Code(Code::new(
        vec![0xe9, 0, 0, 0, 0],
        vec![Relocation::new(1, Field::Near, target)],
    ))
}

/// A constant that points five bytes into `target`.
pub fn points_into(target: Symbol) -> Contents {
    Contents::Constant(Data::new(vec![0; 8], vec![Pointer::new(0, target, 5)], 8))
}

pub fn object_of(definitions: Vec<Definition>) -> Object {
    Object::new(definitions, Vec::new())
}

/// Links the objects, and after them one that defines the start.
pub fn link_on(threads: usize, objects: Vec<Object>) -> Result<Vec<u8>, Error> {
    Ok(link_sparse(threads, objects)?.to_vec())
}

pub fn link_sparse(threads: usize, mut objects: Vec<Object>) -> Result<Rope, Error> {
    let start = Declaration::new(
        Symbol::Runtime(Runtime::Start),
        Name::new("_start"),
        Vec::new(),
    );
    objects.push(object_of(vec![Definition::new(start, returns())]));

    link::link(&objects, &Pool::new(threads))
}
