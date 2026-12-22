// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    ArmBuf, BodyBuf, Entry, Function, FunctionRef, GenericArg, Generics, IntTy, List, Local,
    PackedFunction, Rvalue, Statement, Ty,
};
use specializer::{DEFAULT_FUEL, Defined, Hint, Library, Policy, Session, Shelf};

const WORD: Ty = Ty::Int(IntTy::U64);

const TABLE: Local = 0;

const TEST: Local = 1;

const KEY: Local = 2;

const RESULT: Local = 3;

const FIRST: Local = 4;

const SECOND: Local = 5;

/// Builds a body a statement at a time.
#[derive(Drop)]
struct Code(BodyBuf);

fn code() -> Code {
    Code(BodyBuf::new())
}

impl Code {
    fn then(mut self, statement: &Statement<'_>) -> Code {
        self.0.push(statement);
        self
    }

    fn set(self, local: Local) -> Code {
        self.then(&Statement::Assign(local, Rvalue::Operand(Copy(KEY))))
    }

    fn pass(self, local: Local) -> Code {
        let (witness, arguments) = (GenericArg::FromTable(Copy(TABLE)), [Copy(local)]);
        let method = FunctionRef::Method(witness, ItemId::root("trait"), 0, List::empty());
        self.then(&Statement::Call(RESULT, method, List::new(&arguments)))
    }

    fn exit(self, depth: u32) -> Code {
        self.then(&Statement::Exit(depth))
    }

    fn leave(self) -> Code {
        self.then(&Statement::Return(Constant(Ty::Unit, 0)))
    }

    fn cond(mut self, mut on_true: Code, mut on_false: Code) -> Code {
        self.0
            .push_cond(Copy(TEST), &mut on_true.0, &mut on_false.0);
        self
    }

    fn switch(mut self, mut zero: Code, mut one: Code, mut other: Code) -> Code {
        let mut arms = ArmBuf::new();
        arms.push_arm(List::new(&[0]), &mut zero.0);
        arms.push_arm(List::new(&[1]), &mut one.0);
        self.0.push_switch(Copy(KEY), &mut arms, &mut other.0);
        self
    }

    fn block(mut self, mut body: Code) -> Code {
        self.0.push_block(&mut body.0);
        self
    }

    fn repeat(mut self, mut body: Code) -> Code {
        self.0.push_loop(&mut body.0);
        self
    }
}

fn is_specialized(body: Code, words: usize) -> bool {
    let mut variables = vec![Ty::Unit];
    variables.append(&mut vec![WORD; words]);
    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::NonNull, Ty::Bool, WORD]),
        result: Ty::Unit,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.leave().0.as_body(),
    });
    let name = Name::new("f");
    is_in_shelf(&shelf_with(&name, &packed))
}

fn shelf_with<'a>(name: &'a Name, packed: &'a PackedFunction) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    let defined = Defined {
        name,
        header: None,
        body: Some(packed),
        hint: Hint::Unmarked,
        is_generic: false,
    };
    shelf.define(ItemId::root("f"), defined);
    shelf
}

fn is_in_shelf<'s, 'a>(shelf: &'s Shelf<'a>) -> bool {
    is_in_library(&Library::new(shelf, Vec::new(), CompilationConfig::default()))
}

fn is_in_library<'a>(library: &'a Library<'a, 'a>) -> bool {
    let mut session = Session::new(ItemId::root("f"), library, Policy::new(DEFAULT_FUEL));
    is_written(&mut session)
}

fn is_written(session: &mut Session<'_>) -> bool {
    session.function(ItemId::root("f")).is_ok()
}

fn is_safe(body: Code) -> bool {
    is_specialized(body, 2)
}

#[test]
fn a_straight_line_needs_the_assignment_first() {
    assert!(is_safe(code().pass(KEY)));
    assert!(is_safe(code().set(FIRST).pass(FIRST).pass(FIRST)));
    assert!(!is_safe(code().pass(FIRST)));
    assert!(!is_safe(code().pass(FIRST).set(FIRST)));
    assert!(!is_safe(code().set(SECOND).pass(SECOND).pass(FIRST)));
}

#[test]
fn each_arm_that_goes_on_has_to_assign() {
    let set = || code().set(FIRST);
    assert!(is_safe(code().cond(set(), set()).pass(FIRST)));
    assert!(is_safe(code().cond(set(), code().leave()).pass(FIRST)));
    assert!(is_safe(code().cond(code().leave(), set()).pass(FIRST)));
    assert!(!is_safe(code().cond(set(), code()).pass(FIRST)));
    assert!(!is_safe(code().cond(code(), set()).pass(FIRST)));
    assert!(!is_safe(code().cond(set(), code().pass(FIRST))));

    assert!(is_safe(code().switch(set(), set(), set()).pass(FIRST)));
    assert!(is_safe(
        code().switch(set(), code().leave(), set()).pass(FIRST)
    ));
    assert!(!is_safe(code().switch(set(), code(), set()).pass(FIRST)));
}

#[test]
fn arms_keep_only_what_all_of_them_assign() {
    let both = || code().set(FIRST).set(SECOND);
    let arms = || code().switch(both(), code().set(SECOND), both());
    assert!(is_safe(arms().pass(SECOND)));
    assert!(!is_safe(arms().pass(SECOND).pass(FIRST)));
    let nested = code().cond(arms(), code().cond(both(), arms()));
    assert!(is_safe(nested.pass(SECOND).set(FIRST).pass(FIRST)));
}

#[unconfined]
#[test]
fn each_exit_from_a_block_has_to_assign() {
    let early = |way: Code| code().cond(way.exit(0), code());
    let set = || code().set(FIRST);
    assert!(is_safe(code().block(early(set()).set(FIRST)).pass(FIRST)));
    assert!(is_safe(code().block(early(set()).leave()).pass(FIRST)));
    assert!(is_safe(
        code().block(set().block(early(code()))).pass(FIRST)
    ));
    assert!(!is_safe(code().block(early(code()).set(FIRST)).pass(FIRST)));
    assert!(!is_safe(code().block(early(set())).pass(FIRST)));

    let outer = |way: Code| code().block(code().cond(way.exit(1), code())).set(FIRST);
    assert!(is_safe(code().block(outer(set())).pass(FIRST)));
    assert!(!is_safe(code().block(outer(code())).pass(FIRST)));
}

#[unconfined]
#[test]
fn a_loop_starts_with_what_came_before_it() {
    let until = |turn: Code| code().block(code().repeat(turn));
    let breaks = |way: Code| code().cond(way.exit(1), code());
    assert!(is_safe(until(breaks(code().set(FIRST))).pass(FIRST)));
    assert!(is_safe(until(code().set(FIRST).pass(FIRST).exit(0))));
    assert!(!is_safe(until(breaks(code()).set(FIRST)).pass(FIRST)));
    assert!(!is_safe(until(code().pass(FIRST).set(FIRST))));
}

/// This takes minutes if each local has a walk of its own.
#[unconfined]
#[test]
fn many_calls_take_one_walk() {
    let mut body = code();
    for local in FIRST..FIRST + 40_000 {
        let arms = body.cond(code().set(local), code().set(local));
        body = arms.pass(local).cond(code().exit(0), code());
    }
    assert!(is_specialized(code().block(body), 40_000));
}
