// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which calls O3's heuristics leave in some small programs.

mod apart;
mod lean;
mod leisurely;
mod marked;

use base::{ItemId, Name};
use interpreter::{Options, Program};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, ArmBuf, BinaryOp, Body, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy,
    List, Local, Mode, Operand, PackedFunction, Place, Preorder, Rvalue, Statement, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U64);

const NAMES: [&str; 3] = ["main", "first", "second"];

fn main() {
    report("a slow way behind a test", behind_a_test());
    report("an argument that picks an arm", picked_arm());
    report("a loop after many calls", late_loop());
    report("an arm that returns early", early_return(false));
    report("a loop in such an arm", early_return(true));
    report("a wrapper that drops an argument", dropping_wrapper());
    report("a slow way under a loop", in_a_loop(behind_a_test(), 60));
    report(
        "a callee that calls nothing, under a loop",
        in_a_loop(calling_often(), 60),
    );
    report("a loop before a check that aborts", checked_after());
    report("a leaf that is lent a loop's variable", lent_leaf());
    report("a loop that multiplies by an argument", known_factor());
    report("a call in a short turn", in_a_turn(0));
    report("a call in a long turn", in_a_turn(2000));
    report("a leaf under a recursion", recursion());
    report("a slow way of a recursion", bulky_way(1));
    report("one with no more storage than parameters", bulky_way(8));
    report("arms that abort", checks());
    report("an argument that picks no arm", constant_arms());
    report("many loops that lend their variables", many_loops());
    report("a marked callee on a rare way under a loop", marked_rare());
    report("a long callee in a small program", looped_among(0));
    report("the same in a large one", looped_among(600));
    report("one that is lent a variable there", lent_among(600));
    lean::report("a short function over a dear one", lean::over_dear());
    lean::report("a short leaf", lean::leaf());
    for threads in [1, 4] {
        let budget = Budget {
            specializes_pointers: false,
            ..Budget::large()
        };
        report_on(
            threads,
            budget,
            "a call that the plan doesn't list",
            by_pointer(),
        );
        let whole = Budget {
            sees_all_calls: true,
            ..Budget::large()
        };
        report_on(threads, whole, "the last call in a loop", last_call());
        report_on(threads, whole, "loops that call each other", calling_back());
    }
    apart::report(20, Hint::UNMARKED);
    apart::report(20, Hint::INLINE);
    report("one that is lent it after the loop", lent_after(600));
    marked::report_across("a long callee with a cold call of another crate", true);
    marked::report_across("one with a plain call", false);
    leisurely::report("a looping callee in one loop that runs once", 1);
    leisurely::report("the same in two loops", 2);
}

fn report(name: &str, functions: Vec<Defined>) {
    report_on(1, Budget::large(), name, functions);
}

fn report_on(threads: usize, budget: Budget, name: &str, functions: Vec<Defined>) {
    let crates = vec![Bodies::new(functions, Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let pool = Pool::new(threads);
    let optimized = optimize(id(0), &crates[0], &library, budget, &pool);
    println!("{name}: {} and then {}", run(&crates[0]), run(&optimized));

    let mut walk = Preorder::new(body_of(&optimized.functions()[0]), false);
    let (mut outside, mut inside) = ([0; 3], [0; 3]);
    while let Some((statement, is_in_loop)) = walk.next() {
        if let Statement::Call(_, FunctionRef::Function(callee, _), _) = &statement {
            let counts = if is_in_loop {
                &mut inside
            } else {
                &mut outside
            };
            counts[callee.to_bits() as usize - 1] += 1;
        }
        let is_loop = matches!(statement, Statement::Loop(_));
        walk.enter(&statement, is_in_loop || is_loop);
    }
    for index in 1..3 {
        let (any, in_loop) = (outside[index] + inside[index] > 0, inside[index] > 0);
        println!("  calls {}: {any}, in a loop: {in_loop}", NAMES[index]);
    }
}

fn run(bodies: &Bodies) -> String {
    let mut program = Program::new(CompilationConfig::default());
    for it in bodies.functions() {
        let function = &it.source.as_ref().expect("it has a body").function;
        program.add_function(it.id, it.name.as_str(), function.clone());
    }
    format!("{}", program.run(id(0), &[7], &Options::new()))
}

fn body_of(function: &Defined) -> Body<'_> {
    let source = function.source.as_ref().expect("it has a body");
    source.function.get().body
}

/// `first` returns at once for 0, and is the only caller of `second`, which is long.
fn behind_a_test() -> Vec<Defined> {
    let mut main = BodyBuf::new();
    call(&mut main, 1, 1, &[Copy(0)]);
    call(&mut main, 1, 1, &[Copy(1)]);
    main.push(&Statement::Return(Copy(1)));

    let (mut first, mut early) = (BodyBuf::new(), BodyBuf::new());
    early.push(&Statement::Return(Constant(WORD, 0)));
    let is_zero = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(0), Constant(WORD, 0));
    first.push(&Statement::Assign(2, is_zero));
    first.push(&Statement::Cond(Copy(2), early.as_body(), Body::empty()));
    call(&mut first, 1, 2, &[Copy(0)]);
    first.push(&Statement::Return(Copy(1)));

    vec![
        define(0, 1, &main),
        define(1, 1, &first),
        define(2, 1, &mixing(0, 100)),
    ]
}

/// `first` hands its second argument to `second`, which is long.
fn dropping_wrapper() -> Vec<Defined> {
    let (mut main, mut first) = (BodyBuf::new(), BodyBuf::new());
    call(&mut main, 1, 1, &[Copy(0), Copy(0)]);
    call(&mut main, 1, 1, &[Copy(0), Copy(1)]);
    main.push(&Statement::Return(Copy(1)));
    call(&mut first, 1, 2, &[Copy(1)]);
    first.push(&Statement::Return(Copy(1)));
    vec![
        define(0, 1, &main),
        define(1, 2, &first),
        define(2, 1, &mixing(0, 100)),
    ]
}

/// `main` learns late that it calls `second`, whose result it hasn't waited for. So it is done again.
fn by_pointer() -> Vec<Defined> {
    let (mut main, mut first) = (BodyBuf::new(), BodyBuf::new());
    let second = FunctionRef::Function(id(2), List::empty());
    main.push(&Statement::Assign(1, Rvalue::FunctionPointer(second)));
    call(&mut main, 2, 1, &[Copy(0), Copy(1)]);
    main.push(&Statement::Return(Copy(2)));
    let through = FunctionRef::Indirect(Copy(1));
    first.push(&Statement::Call(2, through, List::new(&[Copy(0)])));
    first.push(&Statement::Return(Copy(2)));
    let locals = [WORD, Ty::NonNull, WORD];
    vec![
        define_with(0, &locals, 1, &main),
        define_with(1, &locals, 2, &first),
        define(2, 1, &mixing(0, 1)),
    ]
}

/// `first`'s call of `second`, which is long, goes once `main` has inlined it.
fn last_call() -> Vec<Defined> {
    let (mut main, mut turn) = (BodyBuf::new(), BodyBuf::new());
    call(&mut turn, 0, 1, &[Copy(0), Constant(WORD, 1)]);
    call(&mut turn, 0, 2, &[Copy(0)]);
    return_if_large(&mut turn);
    main.push(&Statement::Loop(turn.as_body()));

    let (mut first, mut slow) = (BodyBuf::new(), BodyBuf::new());
    call(&mut slow, 0, 2, &[Copy(0)]);
    let is_zero = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(1), Constant(WORD, 0));
    first.push(&Statement::Assign(2, is_zero));
    first.push(&Statement::Cond(Copy(2), slow.as_body(), Body::empty()));
    first.push(&Statement::Return(Copy(0)));
    vec![
        define(0, 1, &main),
        define(1, 2, &first),
        define(2, 1, &mixing(0, 300)),
    ]
}

/// `main` and `first` seem too long to inline, and `second` calls both.
fn calling_back() -> Vec<Defined> {
    let mut second = BodyBuf::new();
    call(&mut second, 0, 0, &[Copy(0)]);
    call(&mut second, 0, 1, &[Copy(0)]);
    second.push(&Statement::Return(Copy(0)));
    vec![
        define(0, 1, &looping_on(1)),
        define(1, 1, &looping_on(0)),
        define(2, 1, &second),
    ]
}

fn looping_on(callee: u64) -> BodyBuf {
    let (mut body, mut turn) = (BodyBuf::new(), BodyBuf::new());
    for _unused in 0..300 {
        let is_zero = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(0), Constant(WORD, 0));
        body.push(&Statement::Assign(2, is_zero));
    }
    return_if_large(&mut turn);
    mix(&mut turn, 1);
    call(&mut turn, 0, callee, &[Copy(0)]);
    body.push(&Statement::Loop(turn.as_body()));
    body
}

/// A loop of `main` calls `first`, which has one more caller and makes a call.
fn looped_among(others: u64) -> Vec<Defined> {
    let (mut main, mut turn) = (BodyBuf::new(), BodyBuf::new());
    call(&mut turn, 0, 1, &[Copy(0)]);
    return_if_large(&mut turn);
    main.push(&Statement::Loop(turn.as_body()));

    let (mut first, mut other) = (BodyBuf::new(), BodyBuf::new());
    mix(&mut first, 80);
    call(&mut first, 0, 2, &[Copy(0)]);
    first.push(&Statement::Return(Copy(0)));
    call(&mut other, 0, 1, &[Copy(0)]);
    call(&mut other, 0, 2, &[Copy(0)]);
    other.push(&Statement::Return(Copy(0)));
    let functions = vec![
        define(0, 1, &main),
        define(1, 1, &first),
        define(2, 1, &mixing(0, 300)),
        define(3, 1, &other),
    ];
    among(functions, others)
}

/// The same in an arm of the loop, and `first` reads the variable.
fn lent_among(others: u64) -> Vec<Defined> {
    let word = || Place {
        pointer: Copy(1),
        ty: WORD,
        projections: List::empty(),
    };
    let (mut arm, mut turn, mut scope) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    call(&mut arm, 0, 1, &[Copy(0), Copy(1)]);
    let is_small = Rvalue::Binary(BinaryOp::Lt, WORD, Copy(0), Constant(WORD, 100));
    turn.push(&Statement::Assign(2, is_small));
    turn.push(&Statement::Cond(Copy(2), arm.as_body(), Body::empty()));
    mix(&mut turn, 2);
    turn.push(&Statement::Store(word(), Copy(0)));
    return_if_large(&mut turn);
    scope.push(&Statement::Store(word(), Copy(0)));
    scope.push(&Statement::Loop(turn.as_body()));
    let mut main = BodyBuf::new();
    main.push_storage(1, WORD, &mut scope);

    let (mut first, mut other) = (BodyBuf::new(), BodyBuf::new());
    first.push(&Statement::Assign(0, Rvalue::Load(word())));
    mix(&mut first, 80);
    call(&mut first, 0, 2, &[Copy(0)]);
    first.push(&Statement::Return(Copy(0)));
    call(&mut other, 0, 1, &[Copy(0), Copy(1)]);
    call(&mut other, 0, 2, &[Copy(0)]);
    other.push(&Statement::Return(Copy(0)));
    let locals = [WORD, Ty::NonNull, Ty::Bool];
    let functions = vec![
        define_with(0, &locals, 1, &main),
        define_with(1, &locals, 2, &first),
        define(2, 1, &mixing(0, 300)),
        define_with(3, &locals, 2, &other),
    ];
    among(functions, others)
}

/// The same after the loop, as a drop is.
fn lent_after(others: u64) -> Vec<Defined> {
    let word = || Place {
        pointer: Copy(1),
        ty: WORD,
        projections: List::empty(),
    };
    let (mut turn, mut done, mut turns) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    done.push(&Statement::Exit(1));
    mix(&mut turn, 2);
    turn.push(&Statement::Store(word(), Copy(0)));
    let is_large = Rvalue::Binary(BinaryOp::Gt, WORD, Copy(0), Constant(WORD, 1000));
    turn.push(&Statement::Assign(2, is_large));
    turn.push(&Statement::Cond(Copy(2), done.as_body(), Body::empty()));
    turns.push(&Statement::Loop(turn.as_body()));
    let (mut scope, mut main) = (BodyBuf::new(), BodyBuf::new());
    scope.push(&Statement::Block(turns.as_body()));
    call(&mut scope, 0, 1, &[Copy(0), Copy(1)]);
    main.push_storage(1, WORD, &mut scope);
    main.push(&Statement::Return(Copy(0)));

    let mut functions = lent_among(others);
    functions[0] = define_with(0, &[WORD, Ty::NonNull, Ty::Bool], 1, &main);
    functions
}

fn among(mut functions: Vec<Defined>, others: u64) -> Vec<Defined> {
    for index in 0..others {
        functions.push(define(4 + index, 1, &mixing(0, 1)));
    }
    functions
}

fn calling_often() -> Vec<Defined> {
    let mut first = BodyBuf::new();
    for _call in 0..4 {
        call(&mut first, 0, 2, &[Copy(0)]);
    }
    first.push(&Statement::Return(Copy(0)));
    vec![define(0, 1, &first), define(1, 1, &first)]
}

/// The same `first`, called twice in a loop, and a `second` of this many steps.
fn in_a_loop(mut functions: Vec<Defined>, steps: u64) -> Vec<Defined> {
    let (mut main, mut turn, mut done) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    done.push(&Statement::Return(Copy(0)));
    call(&mut turn, 0, 1, &[Copy(0)]);
    call(&mut turn, 0, 1, &[Copy(0)]);
    let is_large = Rvalue::Binary(BinaryOp::Gt, WORD, Copy(0), Constant(WORD, 1000));
    turn.push(&Statement::Assign(2, is_large));
    turn.push(&Statement::Cond(Copy(2), done.as_body(), Body::empty()));
    main.push(&Statement::Loop(turn.as_body()));
    let first = functions.swap_remove(1);
    vec![define(0, 1, &main), first, define(2, 1, &mixing(0, steps))]
}

/// Returns the first local if it is large.
fn return_if_large(body: &mut BodyBuf) {
    let mut done = BodyBuf::new();
    done.push(&Statement::Return(Copy(0)));
    let is_large = Rvalue::Binary(BinaryOp::Gt, WORD, Copy(0), Constant(WORD, 1000));
    body.push(&Statement::Assign(2, is_large));
    body.push(&Statement::Cond(Copy(2), done.as_body(), Body::empty()));
}

fn mix(body: &mut BodyBuf, steps: u64) {
    for statement in mixing(0, steps).as_body() {
        if let Statement::Assign(..) = statement {
            body.push(&statement);
        }
    }
}

/// `first` may return early, and then gives `second` the factor for its loop.
fn known_factor() -> Vec<Defined> {
    let (mut first, mut second, mut turn) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    return_if_large(&mut first);
    call(&mut first, 0, 2, &[Copy(0), Constant(WORD, 5)]);
    call(&mut first, 0, 2, &[Copy(0), Constant(WORD, 5)]);
    first.push(&Statement::Return(Copy(0)));

    let product = Rvalue::Binary(BinaryOp::Mul(Mode::Wrapping), WORD, Copy(0), Copy(1));
    turn.push(&Statement::Assign(0, product));
    mix(&mut turn, 22);
    return_if_large(&mut turn);
    second.push(&Statement::Loop(turn.as_body()));

    let mut functions = in_a_loop(vec![define(0, 1, &first), define(1, 1, &first)], 0);
    functions[2] = define(2, 2, &second);
    functions
}

/// The loop takes this many steps of its own. `first` calls `second`, which is long.
fn in_a_turn(steps: u64) -> Vec<Defined> {
    let (mut main, mut turn, mut first) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    call(&mut turn, 0, 1, &[Copy(0)]);
    call(&mut turn, 0, 1, &[Copy(0)]);
    mix(&mut turn, steps);
    return_if_large(&mut turn);
    main.push(&Statement::Loop(turn.as_body()));

    call(&mut first, 0, 2, &[Copy(0)]);
    call(&mut first, 0, 2, &[Copy(0)]);
    mix(&mut first, 60);
    first.push(&Statement::Return(Copy(0)));
    vec![
        define(0, 1, &main),
        define(1, 1, &first),
        define(2, 1, &mixing(0, 600)),
    ]
}

/// `main` calls itself. `second` calls `first` too, several times.
fn recursion() -> Vec<Defined> {
    let (mut main, mut second) = (BodyBuf::new(), BodyBuf::new());
    return_if_large(&mut main);
    call(&mut main, 0, 1, &[Copy(0)]);
    call(&mut main, 0, 0, &[Copy(0)]);
    main.push(&Statement::Return(Copy(0)));
    for _call in 0..4 {
        call(&mut second, 0, 1, &[Copy(0)]);
    }
    second.push(&Statement::Return(Copy(0)));
    vec![
        define(0, 1, &main),
        define(1, 1, &mixing(0, 90)),
        define(2, 1, &second),
    ]
}

/// `main` calls itself, and its last level calls `first`, which takes this many words and lends
/// eight to `second`.
fn bulky_way(parameters: u32) -> Vec<Defined> {
    let (mut main, mut last) = (BodyBuf::new(), BodyBuf::new());
    call(&mut last, 0, 1, &vec![Copy(0); parameters as usize]);
    last.push(&Statement::Return(Copy(0)));
    let is_large = Rvalue::Binary(BinaryOp::Gt, WORD, Copy(0), Constant(WORD, 1000));
    main.push(&Statement::Assign(2, is_large));
    main.push(&Statement::Cond(Copy(2), last.as_body(), Body::empty()));
    mix(&mut main, 2);
    call(&mut main, 0, 0, &[Copy(0)]);
    mix(&mut main, 2);
    main.push(&Statement::Return(Copy(0)));

    let word = |pointer| Place {
        pointer: Copy(pointer),
        ty: WORD,
        projections: List::empty(),
    };
    let mut first = BodyBuf::new();
    mix(&mut first, 40);
    for pointer in parameters..parameters + 8 {
        first.push(&Statement::Store(word(pointer), Copy(0)));
        call(&mut first, 0, 2, &[Copy(0), Copy(pointer)]);
    }
    for pointer in parameters..parameters + 8 {
        let mut outer = BodyBuf::new();
        outer.push_storage(pointer, WORD, &mut first);
        first = outer;
    }
    first.push(&Statement::Return(Copy(0)));

    let mut second = BodyBuf::new();
    second.push(&Statement::Assign(0, Rvalue::Load(word(1))));
    for statement in mixing(0, 300).as_body() {
        second.push(&statement);
    }
    let mut locals = vec![WORD; parameters as usize];
    locals.extend([Ty::NonNull; 8]);
    vec![
        define(0, 1, &main),
        define_with(1, &locals, parameters as usize, &first),
        define_with(2, &[WORD, Ty::NonNull], 2, &second),
    ]
}

/// `first` is all checks.
fn checks() -> Vec<Defined> {
    let (mut main, mut first) = (BodyBuf::new(), BodyBuf::new());
    call(&mut main, 0, 1, &[Copy(0)]);
    call(&mut main, 0, 1, &[Copy(0)]);
    main.push(&Statement::Return(Copy(0)));
    for check in 0..7 {
        let mut failing = BodyBuf::new();
        for _call in 0..2 {
            call(&mut failing, 1, 2, &[Copy(0)]);
        }
        failing.push(&Statement::Abort(AbortKind::UserAbort));
        let fails = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(0), Constant(WORD, 100 + check));
        first.push(&Statement::Assign(2, fails));
        first.push(&Statement::Cond(Copy(2), failing.as_body(), Body::empty()));
    }
    first.push(&Statement::Return(Copy(0)));
    vec![
        define(0, 1, &main),
        define(1, 1, &first),
        define(2, 1, &mixing(0, 100)),
    ]
}

/// `first` has many arms, of which its second argument picks one.
fn picked_arm() -> Vec<Defined> {
    let mut main = BodyBuf::new();
    call(&mut main, 1, 1, &[Copy(0), Constant(WORD, 3)]);
    call(&mut main, 1, 1, &[Copy(1), Constant(WORD, 5)]);
    main.push(&Statement::Return(Copy(1)));

    let (mut first, mut arms) = (BodyBuf::new(), ArmBuf::new());
    for key in 0..30 {
        arms.push_arm(List::new(&[key]), &mut mixing(0, 5 + key as u64 % 3));
    }
    let last = mixing(0, 1);
    first.push(&Statement::Switch(Copy(1), arms.as_list(), last.as_body()));
    first.push(&Statement::Unreachable);
    vec![define(0, 1, &main), define(1, 2, &first)]
}

/// `first` has many arms that each set a constant, and its second argument decides nothing.
fn constant_arms() -> Vec<Defined> {
    let mut main = BodyBuf::new();
    for _call in 0..4 {
        call(&mut main, 0, 1, &[Copy(0), Constant(WORD, 1)]);
    }
    main.push(&Statement::Return(Copy(0)));

    let (mut first, mut arms) = (BodyBuf::new(), ArmBuf::new());
    for key in 0..200u128 {
        let (mut arm, value) = (BodyBuf::new(), Constant(WORD, (key * 7 % 31) as u64));
        arm.push(&Statement::Assign(0, Rvalue::Operand(value)));
        arms.push_arm(List::new(&[key * key]), &mut arm);
    }
    first.push(&Statement::Switch(Copy(0), arms.as_list(), Body::empty()));
    let sum = Rvalue::Binary(BinaryOp::Add(Mode::Wrapping), WORD, Copy(0), Copy(1));
    first.push(&Statement::Assign(0, sum));
    first.push(&Statement::Return(Copy(0)));
    vec![define(0, 1, &main), define(1, 2, &first)]
}

/// More calls than the fuel covers come before the one that runs most often.
fn late_loop() -> Vec<Defined> {
    let mut main = BodyBuf::new();
    for _call in 0..400 {
        call(&mut main, 0, 1, &[Copy(0)]);
    }

    let (mut turn, mut done) = (BodyBuf::new(), BodyBuf::new());
    done.push(&Statement::Return(Copy(0)));
    call(&mut turn, 0, 1, &[Copy(0)]);
    let low_bits = Rvalue::Binary(BinaryOp::BitAnd, WORD, Copy(0), Constant(WORD, 1));
    turn.push(&Statement::Assign(1, low_bits));
    let is_odd = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(1), Constant(WORD, 1));
    turn.push(&Statement::Assign(2, is_odd));
    turn.push(&Statement::Cond(Copy(2), done.as_body(), Body::empty()));
    main.push(&Statement::Loop(turn.as_body()));
    vec![define(0, 1, &main), define(1, 1, &mixing(0, 25))]
}

/// The last arm of a match calls `first` and returns. `second` calls it too.
fn early_return(has_loop: bool) -> Vec<Defined> {
    let (mut turn, mut done, mut leaving) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    call(&mut turn, 0, 1, &[Copy(0)]);
    done.push(&Statement::Return(Copy(0)));
    if has_loop {
        let is_large = Rvalue::Binary(BinaryOp::Gt, WORD, Copy(0), Constant(WORD, 1000));
        turn.push(&Statement::Assign(2, is_large));
        turn.push(&Statement::Cond(Copy(2), done.as_body(), Body::empty()));
        leaving.push(&Statement::Loop(turn.as_body()));
        turn = BodyBuf::new();
    }
    let (mut main, mut arms) = (BodyBuf::new(), ArmBuf::new());
    for statement in turn.as_body() {
        leaving.push(&statement);
    }
    leaving.push(&Statement::Return(Copy(0)));
    arms.push_arm(List::new(&[8]), &mut BodyBuf::new());
    main.push(&Statement::Switch(Copy(0), arms.as_list(), leaving.as_body()));
    main.push(&Statement::Return(Copy(0)));

    let mut second = BodyBuf::new();
    call(&mut second, 0, 1, &[Copy(0)]);
    second.push(&Statement::Return(Copy(0)));
    vec![
        define(0, 1, &main),
        define(1, 1, &mixing(0, 25)),
        define(2, 1, &second),
    ]
}

/// An arm calls `first` in a loop, returns if a check passes, and else calls `second` and aborts.
/// `second` calls `first` too.
fn checked_after() -> Vec<Defined> {
    let (mut turn, mut done, mut turns) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    call(&mut turn, 0, 1, &[Copy(0)]);
    done.push(&Statement::Exit(1));
    let is_large = || Rvalue::Binary(BinaryOp::Gt, WORD, Copy(0), Constant(WORD, 1000));
    turn.push(&Statement::Assign(2, is_large()));
    turn.push(&Statement::Cond(Copy(2), done.as_body(), Body::empty()));
    turns.push(&Statement::Loop(turn.as_body()));

    let (mut arm, mut passed) = (BodyBuf::new(), BodyBuf::new());
    passed.push(&Statement::Return(Copy(0)));
    arm.push(&Statement::Block(turns.as_body()));
    arm.push(&Statement::Cond(Copy(2), passed.as_body(), Body::empty()));
    call(&mut arm, 1, 2, &[Copy(0)]);
    arm.push(&Statement::Abort(AbortKind::UserAbort));
    let mut main = BodyBuf::new();
    main.push(&Statement::Assign(2, is_large()));
    main.push(&Statement::Cond(Copy(2), Body::empty(), arm.as_body()));
    main.push(&Statement::Return(Copy(0)));

    let mut second = BodyBuf::new();
    call(&mut second, 0, 1, &[Copy(0)]);
    second.push(&Statement::Return(Copy(0)));
    vec![
        define(0, 1, &main),
        define(1, 1, &mixing(0, 60)),
        define(2, 1, &second),
    ]
}

/// More loops than the fuel covers, each of which lends its variable to `first`.
fn many_loops() -> Vec<Defined> {
    let word = || Place {
        pointer: Copy(1),
        ty: WORD,
        projections: List::empty(),
    };
    let mut main = BodyBuf::new();
    for _loop in 0..100 {
        let (mut turn, mut done, mut scope) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
        done.push(&Statement::Exit(1));
        call(&mut turn, 0, 1, &[Copy(0), Copy(1)]);
        turn.push(&Statement::Store(word(), Copy(0)));
        let is_large = Rvalue::Binary(BinaryOp::Gt, WORD, Copy(0), Constant(WORD, 1000));
        turn.push(&Statement::Assign(2, is_large));
        turn.push(&Statement::Cond(Copy(2), done.as_body(), Body::empty()));
        let mut turns = BodyBuf::new();
        turns.push(&Statement::Loop(turn.as_body()));
        scope.push(&Statement::Store(word(), Copy(0)));
        scope.push(&Statement::Block(turns.as_body()));
        main.push_storage(1, WORD, &mut scope);
    }
    main.push(&Statement::Return(Copy(0)));

    let mut first = BodyBuf::new();
    first.push(&Statement::Assign(0, Rvalue::Load(word())));
    for statement in mixing(0, 60).as_body() {
        first.push(&statement);
    }
    let locals = [WORD, Ty::NonNull, Ty::Bool];
    vec![
        define_with(0, &locals, 1, &main),
        define_with(1, &locals, 2, &first),
    ]
}

/// `first` makes the only call of `second` behind four tests. Both ask always to be inlined.
fn marked_rare() -> Vec<Defined> {
    let mut first = BodyBuf::new();
    call(&mut first, 0, 2, &[Copy(0)]);
    for least in 0..4 {
        let (mut outer, mut other) = (BodyBuf::new(), BodyBuf::new());
        mix(&mut other, 2);
        let is_more = Rvalue::Binary(BinaryOp::Gt, WORD, Copy(0), Constant(WORD, least));
        outer.push(&Statement::Assign(2, is_more));
        outer.push(&Statement::Cond(Copy(2), first.as_body(), other.as_body()));
        first = outer;
    }
    first.push(&Statement::Return(Copy(0)));

    let (mut main, mut turn) = (BodyBuf::new(), BodyBuf::new());
    call(&mut turn, 0, 1, &[Copy(0)]);
    return_if_large(&mut turn);
    main.push(&Statement::Loop(turn.as_body()));
    vec![
        define(0, 1, &main),
        marked(define(1, 1, &first)),
        marked(define(2, 1, &mixing(0, 300))),
    ]
}

fn marked(mut function: Defined) -> Defined {
    let written = function.source.take().expect("it has a body");
    function.source = Some(Source::new(written.function.clone(), Hint::ALWAYS));
    function
}

/// A loop lends its variable to `first`, whose arms hand it to `second`, which calls nothing.
fn lent_leaf() -> Vec<Defined> {
    let word = || Place {
        pointer: Copy(1),
        ty: WORD,
        projections: List::empty(),
    };
    let is_large = || Rvalue::Binary(BinaryOp::Gt, WORD, Copy(0), Constant(WORD, 1000));
    let (mut turn, mut done, mut scope) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    done.push(&Statement::Exit(1));
    call(&mut turn, 0, 1, &[Copy(0), Copy(1)]);
    turn.push(&Statement::Store(word(), Copy(0)));
    turn.push(&Statement::Assign(2, is_large()));
    turn.push(&Statement::Cond(Copy(2), done.as_body(), Body::empty()));
    let mut turns = BodyBuf::new();
    turns.push(&Statement::Loop(turn.as_body()));
    scope.push(&Statement::Store(word(), Copy(0)));
    scope.push(&Statement::Block(turns.as_body()));
    let mut main = BodyBuf::new();
    main.push_storage(1, WORD, &mut scope);
    main.push(&Statement::Return(Copy(0)));

    let (mut first, mut once, mut twice) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    call(&mut once, 0, 2, &[Copy(0), Copy(1)]);
    call(&mut twice, 0, 2, &[Constant(WORD, 5), Copy(1)]);
    first.push(&Statement::Assign(2, is_large()));
    first.push(&Statement::Cond(Copy(2), once.as_body(), twice.as_body()));
    first.push(&Statement::Return(Copy(0)));

    let mut second = BodyBuf::new();
    second.push(&Statement::Assign(0, Rvalue::Load(word())));
    for statement in mixing(0, 60).as_body() {
        second.push(&statement);
    }
    let locals = [WORD, Ty::NonNull, Ty::Bool];
    vec![
        define_with(0, &locals, 1, &main),
        define_with(1, &locals, 2, &first),
        define_with(2, &locals, 2, &second),
    ]
}

/// Adds and multiplies this many times in all, and returns the result.
fn mixing(local: Local, steps: u64) -> BodyBuf {
    let mut body = BodyBuf::new();
    for step in 0..steps {
        let op = if step % 2 == 0 {
            BinaryOp::Add(Mode::Wrapping)
        } else {
            BinaryOp::Mul(Mode::Wrapping)
        };
        let mixed = Rvalue::Binary(op, WORD, Copy(local), Constant(WORD, 3));
        body.push(&Statement::Assign(local, mixed));
    }
    body.push(&Statement::Return(Copy(local)));
    body
}

fn call(body: &mut BodyBuf, target: Local, callee: u64, arguments: &[Operand]) {
    let name = FunctionRef::Function(id(callee), List::empty());
    body.push(&Statement::Call(target, name, List::new(arguments)));
}

fn id(index: u64) -> ItemId {
    ItemId::from_bits(index + 1)
}

/// Its locals are two words and a Boolean.
fn define(index: u64, parameters: usize, body: &BodyBuf) -> Defined {
    define_with(index, &[WORD, WORD, Ty::Bool], parameters, body)
}

fn define_with(index: u64, locals: &[Ty], parameters: usize, body: &BodyBuf) -> Defined {
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&locals[..parameters]),
        result: WORD,
        variables: List::new(&locals[parameters..]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: id(index),
        name: Name::new(NAMES.get(index as usize).unwrap_or(&"other")),
        header: None,
        source: Some(Source::new(function, Hint::UNMARKED)),
    }
}
