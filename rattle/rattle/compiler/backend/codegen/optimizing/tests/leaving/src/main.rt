// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks which calls give up the caller's area, so that they may be jumps.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, Operand, PackedFunction,
    Statement, Ty,
};
use to_mid::lower;
use x64_backend::Signatures;

const WORD: Ty = Ty::Int(IntTy::U64);

fn main() {
    show("after storage", calling(false, true));
    show("inside storage", calling(true, false));
    show("inside and after", calling(true, true));
}

fn show(name: &str, packed: PackedFunction) {
    let (function, items) = (packed.get(), ItemMap::new(CompilationConfig::default()));
    let Ok(layouts) = Layouts::new(&function.generics, &mut &items) else {
        return;
    };
    match lower(
        ItemId::root("tested"),
        &function,
        &layouts,
        &Signatures::new(),
    ) {
        Ok(lowered) => {
            print!("{}:", name);
            for row in &lowered.graph.callees[1..] {
                print!(" {}", row.leaves);
            }
            println!();
        }
        Err(_) => println!("{}: refused", name),
    }
}

/// It lends its storage's address to a function, or calls it once the storage has ended.
fn calling(is_inside: bool, is_after: bool) -> PackedFunction {
    let callee = FunctionRef::Function(ItemId::root("callee"), List::empty());
    let arguments = [Operand::Copy(1)];
    let call = Statement::Call(0, callee, List::new(&arguments));
    let (mut inner, mut body) = (BodyBuf::new(), BodyBuf::new());
    if is_inside {
        inner.push(&call);
    }
    body.push_storage(1, WORD, &mut inner);
    if is_after {
        body.push(&call);
    }
    body.push(&Statement::Return(Operand::Copy(0)));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[WORD]),
        result: WORD,
        variables: List::new(&[Ty::NonNull]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
