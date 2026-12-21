// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    ArmBuf, BodyBuf, Entry, Function, Generics, IntTy, List, Operand, Statement, TermBuf, Ty,
};
use x64_backend::{Scratch, Signatures};

const JUMP_IF_EQUAL: [u8; 2] = [0x0F, 0x84];

const JUMP_IF_NOT_BELOW: [u8; 2] = [0x0F, 0x83];

const JUMP_TO_RAX: [u8; 2] = [0xFF, 0xE0];

fn lay_out<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Option<Layouts<'a>> {
    Layouts::new(generics, &mut items).ok()
}

fn code_with<'a>(
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> Option<Vec<u8>> {
    let (id, mut scratch) = (ItemId::root("f"), Scratch::new());
    match x64_backend::compile(id, function, layouts, signatures, false, &mut scratch) {
        Ok(compiled) => Some(compiled.code.bytes().to_vec()),
        Err(_) => None,
    }
}

fn code_of<'a>(
    function: &'a Function<'a>,
    items: &'a ItemMap,
    signatures: &'a Signatures<'a>,
) -> Option<Vec<u8>> {
    let layouts = lay_out(&function.generics, items)?;
    code_with(function, &layouts, signatures)
}

/// The code of a switch on a `u16` with an empty arm for each key.
fn switch_on(keys: &[u128], signatures: &Signatures<'_>) -> Option<Vec<u8>> {
    let (mut arms, empty) = (ArmBuf::new(), BodyBuf::new());
    for key in keys {
        arms.push_arm(List::new(&[*key]), &mut BodyBuf::new());
    }
    let mut body = BodyBuf::new();
    body.push(&Statement::Switch(Operand::Copy(0), arms.as_list(), empty.as_body()));

    let (terms, variables) = (TermBuf::new(), [Ty::Int(IntTy::U16)]);
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[]),
        result: Ty::Unit,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    };
    let items = ItemMap::new(CompilationConfig::default());
    code_of(&function, &items, signatures)
}

fn count(code: &[u8], opcode: [u8; 2]) -> usize {
    let mut found: usize = 0;
    for pair in code.windows(2) {
        if pair == opcode.as_slice() {
            found = found.saturating_add(1);
        }
    }
    found
}

/// The tests, the halvings or checks of a range, and the jumps into a table.
fn jumps(keys: &[u128]) -> Option<(usize, usize, usize)> {
    let code = switch_on(keys, &Signatures::new())?;
    Some((
        count(&code, JUMP_IF_EQUAL),
        count(&code, JUMP_IF_NOT_BELOW),
        count(&code, JUMP_TO_RAX),
    ))
}

#[test]
fn few_keys_are_tested_in_turn() {
    assert!(jumps(&[3, 1, 2, 0]) == Some((4, 0, 0)));
}

#[test]
fn dense_keys_have_a_table() {
    assert!(jumps(&[9, 3, 4, 5, 7, 12]) == Some((0, 1, 1)));
}

#[test]
fn sparse_keys_are_halved() {
    assert!(jumps(&[700, 100, 200, 300, 400, 500, 600, 800]) == Some((8, 1, 0)));
}

#[test]
fn a_repeated_key_is_tested_once() {
    assert!(jumps(&[100, 200, 100, 300, 200, 100]) == Some((3, 0, 0)));
}
