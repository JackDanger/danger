// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that a variant leaves unset are 0 in a short value, and may hold anything in a longer.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mid::Inst;
use mir::{
    BodyBuf, Declaration, Entry, Function, Generics, IntTy, List, Operand, PackedFunction, Repr,
    Rvalue, Statement, Term, TermBuf, Ty, TypeDefinition, VariantBuf,
};
use to_mid::lower;
use x64_backend::Signatures;

const WORD: Ty = Ty::Int(IntTy::U64);

pub fn show(words: usize) {
    let (choice, packed) = (ItemId::root("choice"), empty());
    let function = packed.get();
    let mut variants = VariantBuf::new();
    variants.push(&List::empty());
    variants.push(&List::new(&[WORD; 2][..words]));
    let mut items = ItemMap::new(CompilationConfig::default());
    let definition = TypeDefinition {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        variants: variants.as_list(),
        repr: Repr::default(),
        hides_niche: false,
    };
    items.insert(choice, &Declaration::Type(definition));
    let Ok(layouts) = Layouts::new(&function.generics, &mut &items) else {
        return;
    };
    let main = ItemId::root("main");
    if let Ok(lowered) = lower(main, &function, &layouts, &Signatures::new()) {
        let lines = lowered.graph.instructions.iter();
        let blank = lines.filter(|it| matches!(it, Inst::Havoc { .. })).count();
        println!("a tag and {} words: {} left blank", words, blank);
    }
}

/// Makes the variant with no field, and returns which it is.
fn empty() -> PackedFunction {
    let (choice, tag) = (Ty::Term(0), Ty::Int(IntTy::U32));
    let mut terms = TermBuf::new();
    terms.push(&Term::Named(ItemId::root("choice"), List::empty()));
    let mut body = BodyBuf::new();
    let made = Rvalue::Construct(choice, 0, List::empty());
    body.push(&Statement::Assign(0, made));
    body.push(&Statement::Assign(1, Rvalue::VariantOf(Operand::Copy(0))));
    body.push(&Statement::Return(Operand::Copy(1)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::empty(),
        result: tag,
        variables: List::new(&[choice, tag]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
