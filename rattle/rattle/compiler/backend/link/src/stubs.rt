// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adds stubs to the code of a large executable.

ghost { from Rattle.link.specs.Stubs use stubbed, stubbed_object };
ghost { from std.List use map };

use crate::reach;
use object::{Batch, Contents, Definition, Object};
use pool::Pool;

#[partial]
pub fn added(objects: &[Object], pool: &Pool) -> Vec<Object>
    ensures { result ≡ map stubbed_object objects.now }
{
    pool.map(
        objects,
        |object: &Object| -> Object
            ensures { result ≡ stubbed_object object.now }
        { in_object(object, pool) },
    )
}

#[partial]
fn in_object(object: &Object, pool: &Pool) -> Object
    ensures { result ≡ stubbed_object object.now }
{
    let batches = pool.map(
        object.batches(),
        |batch: &Batch| -> Batch
            ensures { result ≡ map stubbed batch.now }
        { in_batch(batch) },
    );
    Object::from_batches(batches, object.imports().to_vec())
}

fn in_batch(batch: &Batch) -> Batch
    ensures { result ≡ map stubbed batch.now }
{
    let definitions = batch.definitions();
    if reach::check_batch(definitions).is_ok() {
        return batch.clone();
    }

    let mut out = Vec::with_capacity(definitions.len());
    for definition in definitions {
        out.push(in_definition(definition));
    }
    Batch::new(out)
}

fn in_definition(definition: &Definition) -> Definition
    ensures { result ≡ stubbed definition.now }
{
    let contents = match definition.contents() {
        Contents::Code(code) => Contents::Code(code.with_stubs()),
        other => other.clone(),
    };
    Definition::new(definition.declaration().clone(), contents)
}
