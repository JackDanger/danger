// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BodyBuf, Entry, Function, FunctionRef, GenericArg, Generics, IntTy, List, PackedFunction,
    Place, Statement, Term, TermBuf, Ty,
};
use specializer::{Defined, Hint, Library, Policy, Session, Shelf};

const WORD: Ty = Ty::Int(IntTy::U64);

/// A caller gets about 270 instructions, and a generic function has about 40.
const FUEL: u32 = 4;

/// A function's id is its index. The generic ones come first.
#[derive(Drop)]
struct Program {
    functions: Vec<PackedFunction>,
    generic_count: usize,
}

fn id(index: usize) -> ItemId {
    ItemId::from_bits(index as u64)
}

/// It stores through its parameter, and passes that and its term 0 to each callee.
fn function(is_generic: bool, stores: u64, callees: &[usize]) -> PackedFunction {
    function_with_arrays(is_generic, stores, callees, 0)
}

/// It passes its term 0 inside this many arrays.
fn function_with_arrays(
    is_generic: bool,
    stores: u64,
    callees: &[usize],
    arrays: u32,
) -> PackedFunction {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    if !is_generic {
        terms.push(&Term::Type(WORD));
    }
    let mut passed = 0;
    if arrays > 0 {
        terms.push(&Term::Const(1));
    }
    for index in 0..arrays {
        terms.push(&Term::Array(passed, 1));
        passed = index.wrapping_add(2);
    }
    let (types, arguments) = ([GenericArg::Known(passed)], [Copy(0)]);
    for value in 0..stores {
        let place = Place {
            pointer: Copy(0),
            ty: WORD,
            projections: List::empty(),
        };
        body.push(&Statement::Store(place, Constant(WORD, value)));
        let sink = FunctionRef::Indirect(Copy(0));
        body.push(&Statement::Call(1, sink, List::empty()));
    }
    for callee in callees {
        let name = FunctionRef::Function(id(*callee), List::new(&types));
        body.push(&Statement::Call(1, name, List::new(&arguments)));
    }
    body.push(&Statement::Return(Constant(Ty::Unit, 0)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: is_generic as u32,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: Ty::Unit,
        variables: List::new(&[Ty::Unit]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// Each member of the cycle calls two others. A caller has a member of its own, which it may reach
/// through a generic function of its own.
fn cycle(members: usize, callers: usize, is_wrapped: bool) -> Program {
    let mut functions = Vec::new();
    let next = |index: usize| index.checked_rem(members).unwrap_or(0);
    for index in 0..members {
        let left = index.wrapping_mul(2).wrapping_add(1);
        let callees = [next(left), next(left.wrapping_add(1))];
        functions.push(function(true, 12, &callees));
    }
    if is_wrapped {
        for index in 0..callers {
            functions.push(function(true, 1, &[next(index)]));
        }
    }
    let generic_count = functions.len();
    for index in 0..callers {
        let wrapper = members.wrapping_add(index);
        let callee = if is_wrapped { wrapper } else { next(index) };
        functions.push(function(false, 0, &[callee]));
    }
    Program {
        functions,
        generic_count,
    }
}

/// Each caller has a generic function of its own, which calls the first few of a binary tree.
fn wrapped_tree(members: usize, callers: usize, entries: &[usize]) -> Program {
    let mut functions = Vec::new();
    'members: for index in 0..members {
        let left = index.wrapping_mul(2).wrapping_add(1);
        let callees = [left, left.wrapping_add(1)];
        let is_leaf = callees[1] >= members;
        functions.push(function(true, 12, if is_leaf { &[] } else { &callees }));
    }
    'wrappers: for _ in 0..callers {
        functions.push(function(true, 1, entries));
    }
    let generic_count = functions.len();
    'callers: for index in 0..callers {
        functions.push(function(false, 0, &[members.wrapping_add(index)]));
    }
    Program {
        functions,
        generic_count,
    }
}

/// The caller's two callees are long. Both call one that it can't pay for, and a short one.
fn long_callees() -> Program {
    let long = || function(true, 70, &[2, 3]);
    let functions = vec![
        long(),
        long(),
        function(true, 200, &[]),
        function(true, 12, &[]),
        function(false, 0, &[0, 1]),
    ];
    Program {
        functions,
        generic_count: 4,
    }
}

/// The caller's callee has a call whose argument nests this deep.
fn nested_argument(arrays: u32) -> Program {
    let functions = vec![
        function_with_arrays(true, 12, &[1], arrays),
        function(true, 1, &[]),
        function(false, 0, &[0]),
    ];
    Program {
        functions,
        generic_count: 2,
    }
}

/// What each caller became, by its index, how many instances there are, and how many of them are
/// private to a purchase.
type Built = (Vec<(usize, PackedFunction)>, usize, usize);

fn build(program: &Program, is_reversed: bool) -> Built {
    build_with(FUEL, program, is_reversed)
}

fn build_with(fuel: u32, program: &Program, is_reversed: bool) -> Built {
    let name = Name::new("item");
    build_from(&shelf_with(&name, program), fuel, program, is_reversed)
}

fn shelf_with<'a>(name: &'a Name, program: &'a Program) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    for (index, body) in program.functions.iter().enumerate() {
        let defined = Defined {
            name,
            header: None,
            body: Some(body),
            hint: Hint::Never,
            is_generic: index < program.generic_count,
        };
        shelf.define(id(index), defined);
    }
    shelf
}

fn build_from<'s, 'a>(
    shelf: &'s Shelf<'a>,
    fuel: u32,
    program: &Program,
    is_reversed: bool,
) -> Built {
    let library = Library::new(shelf, Vec::new(), CompilationConfig::default());
    build_in(&library, fuel, program, is_reversed)
}

fn build_in<'a>(
    library: &'a Library<'a, 'a>,
    fuel: u32,
    program: &Program,
    is_reversed: bool,
) -> Built {
    let mut session = Session::new(ItemId::root("app"), library, Policy::new(fuel));
    let mut callers: Vec<usize> = (program.generic_count..program.functions.len()).collect();
    if is_reversed {
        callers.reverse();
    }
    let (mut written, mut count, mut private) = (Vec::new(), 0usize, 0usize);
    for index in callers {
        written.push((index, write_function(&mut session, index)));
        let more = write_instances(&mut session);
        count = count.wrapping_add(more.0);
        private = private.wrapping_add(more.1);
    }
    written.sort_by_key(|it| it.0);
    (written, count, private)
}

fn write_function(session: &mut Session<'_>, index: usize) -> PackedFunction {
    match session.function(id(index)) {
        Ok(mut written) => written.pack(),
        Err(_idle) => panic!("it is specialized"),
    }
}

fn write_instances(session: &mut Session<'_>) -> (usize, usize) {
    let (mut count, mut private) = (0usize, 0usize);
    while let Some(instance) = session.next_instance() {
        private = private.wrapping_add(instance.buyer.is_some() as usize);
        count = count.wrapping_add(write_instance(session) as usize);
    }
    (count, private)
}

fn write_instance(session: &mut Session<'_>) -> bool {
    match session.write() {
        Ok(mut written) => {
            written.pack();
            true
        }
        Err(_idle) => false,
    }
}

fn instances(program: &Program) -> usize {
    build(program, false).1
}

fn is_same_in_reverse(program: &Program) -> bool {
    let (forward, backward) = (build(program, false), build(program, true));
    let mut pairs = forward.0.iter().zip(&backward.0);
    forward.1 == backward.1 && pairs.all(|(a, b)| a.1.is_same(&b.1))
}

#[test]
fn callers_share_the_copies_of_a_cycle() {
    let count = instances(&cycle(30, 30, false));
    assert!(count >= 3 && count <= 10);
    assert_eq!(instances(&cycle(30, 60, false)), count);
}

#[test]
fn a_cycle_behind_other_generic_code_is_shared_too() {
    let count = instances(&cycle(30, 30, true));
    assert!(count > 30 && count <= 40);
}

#[test]
fn what_wrappers_lead_to_is_bought_once() {
    for entries in [vec![0], vec![1, 2]] {
        let built = build(&wrapped_tree(63, 30, &entries), false);
        assert!(built.1 > 31 && built.1 <= 40);
        // There is one purchase for each large entry, and none for each wrapper.
        assert_eq!(built.2, entries.len());
        assert!(is_same_in_reverse(&wrapped_tree(63, 30, &entries)));
    }
}

#[test]
fn a_callee_that_its_class_cannot_pay_for_is_bought_as_usual() {
    let built = build(&long_callees(), false);
    assert_eq!((built.1, built.2), (2, 0));
}

#[test]
fn a_cycle_that_the_fuel_covers_is_bought_whole() {
    assert_eq!(instances(&cycle(5, 30, false)), 5);
}

/// This fuel pays for about 130 members, and their first copies add 30.
#[test]
fn first_copies_have_fuel_of_their_own() {
    assert_eq!(build_with(64, &cycle(150, 2, false), false).1, 150);
    assert!(build_with(64, &cycle(180, 2, false), false).1 < 150);
}

#[test]
fn a_call_that_nests_too_deep_leaves_only_its_callee_shared() {
    assert_eq!(instances(&nested_argument(110)), 2);
    assert_eq!(instances(&nested_argument(124)), 1);
}

#[test]
fn the_order_of_the_callers_does_not_matter() {
    for members in [5, 30, 300] {
        assert!(is_same_in_reverse(&cycle(members, 40, false)));
        assert!(is_same_in_reverse(&cycle(members, 40, true)));
    }
}
