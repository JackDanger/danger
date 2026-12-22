// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::BinaryOp::{Eq, Lt};
use mir::Operand::{Constant, Copy};
use mir::{
    ArmBuf, BinaryOp, BodyBuf, Entry, Format, Function, FunctionRef, Generics, IntTy, Intrinsic,
    List, Mode, Operand, PackedFunction, Place, Projection, Rvalue, Statement, Term, TermBuf, Ty,
};
use object::Code;
use specializer::{DEFAULT_FUEL, Policy, Session, Shelf};
use x64_backend::Signatures;

const BYTE: Ty = Ty::Int(IntTy::U8);

const TYPES: [Ty; 5] = [
    BYTE,
    Ty::Int(IntTy::I32),
    Ty::Int(IntTy::U64),
    Ty::Float(Format::Binary32),
    Ty::Float(Format::Binary64),
];

/// The locals after the two parameters.
const TAG: u32 = 2;

const TEST: u32 = 3;

const RESULT: u32 = 4;

const LESS: u64 = 255;

const UNORDERED: u64 = 254;

const MASK: u64 = 0x5A;

fn set(local: u32, value: u64) -> BodyBuf {
    let mut body = BodyBuf::new();
    let constant = Rvalue::Operand(Constant(BYTE, value));
    body.push(&Statement::Assign(local, constant));
    body
}

/// An arm that sets two locals stays a branch.
fn set_both(value: u64) -> BodyBuf {
    let mut body = set(TAG, value / 2);
    body.push(&Statement::Assign(RESULT, Rvalue::Operand(Constant(BYTE, value))));
    body
}

fn choose(
    body: &mut BodyBuf,
    (op, ty): (BinaryOp, Ty),
    (left, right): (Operand, Operand),
    on_true: &mut BodyBuf,
    on_false: &mut BodyBuf,
) {
    body.push(&Statement::Assign(TEST, Rvalue::Binary(op, ty, left, right)));
    body.push_cond(Copy(TEST), on_true, on_false);
}

/// Sets the tag as `partial_cmp` does.
fn ordering(ty: Ty) -> BodyBuf {
    let (mut first, mut second, mut third) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    let (straight, swapped) = ((Copy(0), Copy(1)), (Copy(1), Copy(0)));
    let (mut equal, mut unordered) = (set(TAG, 0), set(TAG, UNORDERED));
    choose(&mut third, (Eq, ty), straight, &mut equal, &mut unordered);
    choose(&mut second, (Lt, ty), swapped, &mut set(TAG, 1), &mut third);
    choose(
        &mut first,
        (Lt, ty),
        straight,
        &mut set(TAG, LESS),
        &mut second,
    );
    first
}

fn function(ty: Ty, body: &mut BodyBuf, returned: u32) -> PackedFunction {
    body.push(&Statement::Return(Copy(returned)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[ty, ty]),
        result: BYTE,
        variables: List::new(&[BYTE, Ty::Bool, BYTE]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// Whether the tag is this one, as `lt` asks.
fn has_tag(ty: Ty, tag: u64) -> PackedFunction {
    let mut body = ordering(ty);
    let (mut yes, mut no) = (set(RESULT, 1), set(RESULT, 0));
    let operands = (Copy(TAG), Constant(BYTE, tag));
    choose(&mut body, (Eq, BYTE), operands, &mut yes, &mut no);
    function(ty, &mut body, RESULT)
}

fn tag(ty: Ty) -> PackedFunction {
    function(ty, &mut ordering(ty), TAG)
}

/// A match whose keys are this far apart.
fn chain(ty: Ty, keys: u64, step: u128) -> PackedFunction {
    let (mut arms, mut body) = (ArmBuf::new(), set_both(0));
    for arm in 0..keys {
        let key = [(arm as u128).wrapping_mul(step)];
        arms.push_arm(List::new(&key), &mut set_both(arm % 200));
    }
    body.push_switch(Copy(0), &mut arms, &mut set(RESULT, 201));
    body.push(&mix(RESULT, TAG));
    function(ty, &mut body, RESULT)
}

/// A match on these keys, whose last arms do what the default does.
fn listed(ty: Ty, keys: &[u128], plain: usize, other: &mut BodyBuf) -> PackedFunction {
    let (mut arms, mut body) = (ArmBuf::new(), set_both(201));
    for (arm, key) in keys.iter().enumerate() {
        let mut own = if arm < plain {
            set_both(arm as u64 % 200)
        } else {
            BodyBuf::new()
        };
        arms.push_arm(List::new(&[*key]), &mut own);
    }
    body.push_switch(Copy(0), &mut arms, other);
    body.push(&mix(RESULT, TAG));
    function(ty, &mut body, RESULT)
}

/// Many tests of a float against constants, and then two matches.
fn mixed() -> PackedFunction {
    let (float, mut tests) = (Ty::Float(Format::Binary64), set(TAG, 0));
    for key in 0..12u64 {
        let (operands, mut outer) = ((Copy(1), Constant(float, key << 52)), BodyBuf::new());
        choose(
            &mut outer,
            (Eq, float),
            operands,
            &mut set(TAG, key),
            &mut tests,
        );
        tests = outer;
    }
    for step in [1, 3] {
        let mut arms = ArmBuf::new();
        for arm in 0..20u64 {
            let key = [arm as u128 * step];
            let sum = Rvalue::Binary(BinaryOp::BitXor, BYTE, Copy(TAG), Constant(BYTE, arm * 7));
            let mut body = BodyBuf::new();
            body.push(&Statement::Assign(TAG, sum));
            arms.push_arm(List::new(&key), &mut body);
        }
        tests.push_switch(Copy(0), &mut arms, &mut BodyBuf::new());
    }
    tests.push(&Statement::Return(Copy(TAG)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[BYTE, float]),
        result: BYTE,
        variables: List::new(&[BYTE, Ty::Bool, BYTE]),
        entry: Entry::Start,
        body: tests.as_body(),
    })
}

fn mix(left: u32, right: u32) -> Statement<'static> {
    let mixed = Rvalue::Binary(BinaryOp::BitXor, BYTE, Copy(left), Copy(right));
    Statement::Assign(RESULT, mixed)
}

/// Builds an optional byte, and then tests its tag, as `map_or` does.
fn optional(wanted: u64) -> PackedFunction {
    let (mut body, mut present, mut used) = (BodyBuf::new(), set(TAG, 1), BodyBuf::new());
    present.push(&mix(0, 1));
    used.push(&mix(RESULT, 1));
    let (pair, tag) = ((Copy(0), Copy(1)), (Copy(TAG), Constant(BYTE, wanted)));
    choose(&mut body, (Lt, BYTE), pair, &mut present, &mut set(TAG, 0));
    if wanted == 1 {
        choose(&mut body, (Eq, BYTE), tag, &mut used, &mut set(RESULT, 7));
    } else {
        choose(&mut body, (Eq, BYTE), tag, &mut set(RESULT, 7), &mut used);
    }
    function(BYTE, &mut body, RESULT)
}

/// The same, where the byte is a constant. The divisions keep the arms from becoming moves.
fn optional_constant() -> PackedFunction {
    let (mut body, mut present, mut used) = (BodyBuf::new(), set(TAG, 1), BodyBuf::new());
    present.push(&Statement::Assign(RESULT, Rvalue::Operand(Constant(BYTE, 0x35))));
    let masked = Rvalue::Binary(BinaryOp::BitXor, BYTE, Copy(RESULT), Constant(BYTE, MASK));
    used.push(&Statement::Assign(RESULT, masked));

    let (mut absent, mut unused) = (set(TAG, 0), BodyBuf::new());
    absent.push(&remainder(0, 1));
    unused.push(&remainder(1, RESULT));

    let (pair, tag) = ((Copy(0), Copy(1)), (Copy(TAG), Constant(BYTE, 1)));
    choose(&mut body, (Lt, BYTE), pair, &mut present, &mut absent);
    choose(&mut body, (Eq, BYTE), tag, &mut used, &mut unused);
    function(BYTE, &mut body, RESULT)
}

fn remainder(left: u32, right: u32) -> Statement<'static> {
    let op = BinaryOp::Rem(Mode::Strict);
    Statement::Assign(RESULT, Rvalue::Binary(op, BYTE, Copy(left), Copy(right)))
}

/// Sets the byte on the only way that goes on, which jumps over a dead end with two ways in.
fn set_before_a_dead_end() -> PackedFunction {
    let (mut inner, mut outer, mut body) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    leave_if(&mut inner, Lt, 0, 9, Statement::Exit(0));
    leave_if(&mut inner, Lt, 1, 9, Statement::Exit(0));
    inner.push(&Statement::Assign(RESULT, Rvalue::Operand(Constant(BYTE, 0x35))));
    inner.push(&Statement::Exit(1));
    outer.push_block(&mut inner);
    outer.push(&Statement::Unreachable);
    body.push_block(&mut outer);
    let masked = Rvalue::Binary(BinaryOp::BitXor, BYTE, Copy(RESULT), Constant(BYTE, MASK));
    body.push(&Statement::Assign(RESULT, masked));
    function(WORD, &mut body, RESULT)
}

/// Whether the range from the first parameter to eight past it is shorter than this.
fn is_shorter_than(length: u64) -> PackedFunction {
    let mut body = BodyBuf::new();
    let (add, subtract) = (BinaryOp::Add(Mode::Wrapping), BinaryOp::Sub(Mode::Wrapping));
    let end = Rvalue::Binary(add, WORD, Copy(0), Constant(WORD, 8));
    body.push(&Statement::Assign(1, end));
    body.push(&Statement::Assign(1, Rvalue::Binary(subtract, WORD, Copy(1), Copy(0))));
    let operands = (Copy(1), Constant(WORD, length));
    let (mut yes, mut no) = (set(RESULT, 0x6F), set(RESULT, MASK));
    choose(&mut body, (Lt, WORD), operands, &mut yes, &mut no);
    function(WORD, &mut body, RESULT)
}

/// Makes a number of the bytes at these offsets. It may write to memory before the last.
fn gathering(offsets: [u64; 4], writes: bool) -> PackedFunction {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    let (bytes, half) = (
        Ty::Term(terms.push(&Term::FixedArray(BYTE, 4))),
        Ty::Int(IntTy::U32),
    );
    for (local, offset) in [2, 3, 4, 5].into_iter().zip(offsets) {
        if writes && local == 5 {
            body.push(&Statement::Store(byte_at(1, &[]), Constant(BYTE, MASK)));
        }
        let further = [Projection::Further(Constant(Ty::Usize, offset))];
        body.push(&Statement::Assign(local, Rvalue::Load(byte_at(0, &further))));
    }
    let all = [Copy(2), Copy(3), Copy(4), Copy(5)];
    body.push(&Statement::Assign(6, Rvalue::Construct(bytes, 0, List::new(&all))));
    let number = Rvalue::Intrinsic(Intrinsic::Transmute(bytes, half), List::new(&[Copy(6)]));
    body.push(&Statement::Assign(7, number));
    body.push(&Statement::Return(Copy(7)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, Ty::RawPointer]),
        result: half,
        variables: List::new(&[BYTE, BYTE, BYTE, BYTE, bytes, half]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// The same, by a pointer that it reads from an object that it has lent, after storing this local there.
fn gathering_behind(stored: u32) -> PackedFunction {
    let (mut terms, mut body, mut inner) = (TermBuf::new(), BodyBuf::new(), BodyBuf::new());
    let (bytes, half) = (
        Ty::Term(terms.push(&Term::FixedArray(BYTE, 4))),
        Ty::Int(IntTy::U32),
    );
    let slot = || Place {
        ty: Ty::RawPointer,
        ..byte_at(9, &[])
    };
    inner.push(&Statement::Store(slot(), Copy(stored)));
    inner.push(&Statement::Call(2, FunctionRef::IndirectC(Copy(1)), List::new(&[Copy(9)])));
    inner.push(&Statement::Assign(8, Rvalue::Load(slot())));
    for local in [2, 3, 4, 5] {
        let further = [Projection::Further(Constant(Ty::Usize, local as u64))];
        inner.push(&Statement::Assign(local, Rvalue::Load(byte_at(8, &further))));
    }
    let all = [Copy(2), Copy(3), Copy(4), Copy(5)];
    inner.push(&Statement::Assign(6, Rvalue::Construct(bytes, 0, List::new(&all))));
    let number = Rvalue::Intrinsic(Intrinsic::Transmute(bytes, half), List::new(&[Copy(6)]));
    inner.push(&Statement::Assign(7, number));
    body.push_storage(9, Ty::RawPointer, &mut inner);
    body.push(&Statement::Return(Copy(7)));
    let pointer = Ty::RawPointer;
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[pointer, pointer]),
        result: half,
        variables: List::new(&[BYTE, BYTE, BYTE, BYTE, bytes, half, pointer, pointer]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// The same by shifts, two bytes at a time.
fn shifting(offsets: [u64; 4]) -> PackedFunction {
    let (mut body, half) = (BodyBuf::new(), Ty::Int(IntTy::U32));
    for (local, offset) in [3, 4, 5, 6].into_iter().zip(offsets) {
        let further = [Projection::Further(Constant(Ty::Usize, offset))];
        body.push(&Statement::Assign(2, Rvalue::Load(byte_at(0, &further))));
        body.push(&Statement::Assign(local, Rvalue::Cast(BYTE, half, Copy(2))));
    }
    for (low, high, count) in [(3, 4, 8), (5, 6, 8), (3, 5, 16)] {
        let up = BinaryOp::Shl(Mode::Wrapping);
        let moved = Rvalue::Binary(up, half, Copy(high), Constant(half, count));
        body.push(&Statement::Assign(high, moved));
        let both = Rvalue::Binary(BinaryOp::BitOr, half, Copy(high), Copy(low));
        body.push(&Statement::Assign(low, both));
    }
    body.push(&Statement::Return(Copy(3)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::RawPointer, Ty::RawPointer]),
        result: half,
        variables: List::new(&[BYTE, half, half, half, half]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// Takes two numbers apart, and makes one of these bytes: each is a number and a place in it.
fn regrouping(picked: [(u32, u32); 4]) -> PackedFunction {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    let (bytes, half) = (
        Ty::Term(terms.push(&Term::FixedArray(BYTE, 4))),
        Ty::Int(IntTy::U32),
    );
    for number in [0, 1] {
        let apart = [Copy(number)];
        let apart = Rvalue::Intrinsic(Intrinsic::Transmute(half, bytes), List::new(&apart));
        body.push(&Statement::Assign(2 + number, apart));
    }
    for (local, (number, place)) in [4, 5, 6, 7].into_iter().zip(picked) {
        body.push(&Statement::Assign(local, Rvalue::Extract(Copy(2 + number), 0, place)));
    }
    let all = [Copy(4), Copy(5), Copy(6), Copy(7)];
    body.push(&Statement::Assign(8, Rvalue::Construct(bytes, 0, List::new(&all))));
    let number = Rvalue::Intrinsic(Intrinsic::Transmute(bytes, half), List::new(&[Copy(8)]));
    body.push(&Statement::Assign(9, number));
    body.push(&Statement::Return(Copy(9)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[half, half]),
        result: half,
        variables: List::new(&[bytes, bytes, BYTE, BYTE, BYTE, BYTE, bytes, half]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn byte_at(pointer: u32, projections: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(pointer),
        ty: BYTE,
        projections: List::new(projections),
    }
}

/// Calls the function that it is given, in the first arm or the second.
fn calling(is_first: bool, returns: bool) -> PackedFunction {
    let (mut body, mut call, mut other) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    let callee = FunctionRef::IndirectC(Copy(0));
    call.push(&Statement::Call(2, callee, List::empty()));
    if !returns {
        call.push(&Statement::Unreachable);
    }
    if is_first {
        body.push_cond(Copy(1), &mut call, &mut other);
    } else {
        body.push_cond(Copy(1), &mut other, &mut call);
    }
    body.push(&Statement::Return(Constant(BYTE, 7)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::RawPointer, Ty::Bool]),
        result: BYTE,
        variables: List::new(&[BYTE]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

const WORD: Ty = Ty::Int(IntTy::U64);

fn only(statement: Statement<'_>) -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&statement);
    body
}

/// Leaves by this statement if the local compares so with the number.
fn leave_if(body: &mut BodyBuf, op: BinaryOp, local: u32, number: u64, out: Statement<'_>) {
    let operands = (Copy(local), Constant(WORD, number));
    choose(
        body,
        (op, WORD),
        operands,
        &mut only(out),
        &mut BodyBuf::new(),
    );
}

/// A branch on a test, which is first masked if there is a mask.
fn masked_test(mask: Option<u64>) -> PackedFunction {
    let mut body = only(Statement::Assign(TEST, Rvalue::Binary(Lt, WORD, Copy(0), Copy(1))));
    if let Some(mask) = mask {
        let (test, mask) = (Copy(TEST), Constant(Ty::Bool, mask));
        let masked = Rvalue::Binary(BinaryOp::BitAnd, Ty::Bool, test, mask);
        body.push(&Statement::Assign(TEST, masked));
    }
    body.push_cond(Copy(TEST), &mut set_both(2), &mut set_both(4));
    function(WORD, &mut body, RESULT)
}

/// Matches in a row. Each arm tests the number again, and goes on into the matches after it.
fn falling(arms: u64) -> PackedFunction {
    let mut body = set_both(201);
    for arm in 0..arms {
        let (key, mut own, mut both) = (arm.wrapping_mul(9), set(RESULT, arm % 200), ArmBuf::new());
        leave_if(&mut own, Eq, 0, key, Statement::Return(Copy(TAG)));
        both.push_arm(List::new(&[key as u128, key as u128 + 4]), &mut own);
        body.push_switch(Copy(0), &mut both, &mut BodyBuf::new());
    }
    function(WORD, &mut body, RESULT)
}

/// Long matches in a row, each with keys of its own.
fn following(matches: u32) -> PackedFunction {
    let mut body = set_both(201);
    for first in 0..matches {
        let mut arms = ArmBuf::new();
        for arm in 0..9u64 {
            let key = [(first as u128 * 9 + arm as u128) * 5];
            arms.push_arm(List::new(&key), &mut set_both(arm));
        }
        body.push_switch(Copy(0), &mut arms, &mut BodyBuf::new());
    }
    body.push(&mix(RESULT, TAG));
    function(WORD, &mut body, RESULT)
}

fn of_result(local: u32, op: BinaryOp, number: u64) -> Statement<'static> {
    let value = Rvalue::Binary(op, BYTE, Copy(RESULT), Constant(BYTE, number));
    Statement::Assign(local, value)
}

/// Each round has a way around a test, and may leave for the end. It reads only what was just made.
fn joining(rounds: u32) -> PackedFunction {
    let (mut inner, mut body) = (BodyBuf::new(), set(RESULT, 40));
    let (pair, tag) = ((Copy(0), Copy(1)), (Copy(TAG), Constant(BYTE, 3)));
    for _ in 0..rounds {
        inner.push(&of_result(1, BinaryOp::BitOr, 2));
        let (mut known, mut unknown) = (set_both(6), set(TAG, 4));
        unknown.push(&remainder(0, 1));
        choose(&mut inner, (Lt, BYTE), pair, &mut known, &mut unknown);
        let mut masked = only(of_result(RESULT, BinaryOp::BitXor, MASK));
        let mut other = only(remainder(RESULT, 1));
        choose(&mut inner, (Eq, BYTE), tag, &mut masked, &mut other);
        inner.push(&of_result(0, BinaryOp::Add(Mode::Wrapping), 113));
        let (last, mut out) = ((Copy(0), Constant(BYTE, 77)), only(Statement::Exit(0)));
        choose(&mut inner, (Eq, BYTE), last, &mut out, &mut BodyBuf::new());
    }
    body.push_block(&mut inner);
    function(BYTE, &mut body, RESULT)
}

fn id() -> ItemId {
    ItemId::root("f")
}

fn layouts_of<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Layouts<'a> {
    Layouts::new(generics, &mut items).expect("it names no item")
}

fn from_mir(packed: &PackedFunction) -> Vec<u8> {
    let (function, items) = (packed.get(), ItemMap::new(CompilationConfig::default()));
    let layouts = layouts_of(&function.generics, &items);
    let compiled = flat::Backend::new().compile(id(), &function, &layouts, &Signatures::new());
    compiled.expect("it is compiled").code.bytes().to_vec()
}

fn shelf_with<'a>(name: &'a Name, packed: &'a PackedFunction) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    let defined = specializer::Defined {
        name,
        header: None,
        body: Some(packed),
        hint: specializer::Hint::Unmarked,
        is_generic: false,
    };
    shelf.define(id(), defined);
    shelf
}

fn from_code(packed: &PackedFunction) -> Vec<u8> {
    let name = Name::new("f");
    let shelf = shelf_with(&name, packed);
    specialized_from(&shelf)
}

fn specialized_from<'s, 'a>(shelf: &'s Shelf<'a>) -> Vec<u8> {
    let library = specializer::Library::new(shelf, Vec::new(), CompilationConfig::default());
    specialized_in(&library)
}

fn specialized_in<'a>(library: &'a specializer::Library<'a, 'a>) -> Vec<u8> {
    let mut session = Session::new(id(), library, Policy::new(DEFAULT_FUEL));
    specialized(&mut session)
        .expect("it is compiled")
        .bytes()
        .to_vec()
}

fn specialized(session: &mut Session<'_>) -> Option<Code> {
    match session.function(id()) {
        Ok(mut written) => flat::Backend::new().compile_code(&mut written),
        Err(_idle) => None,
    }
}

/// Whether an opcode after `0F` is from this one up to the fifteenth after it.
fn has_opcode(code: &[u8], first: u8) -> bool {
    for index in 1..code.len() {
        if code[index - 1] == 0x0F && code[index] & 0xF0 == first {
            return true;
        }
    }
    false
}

/// It reads the flags into a register, and is too short to do much else.
fn is_straight(code: &[u8], most_bytes: usize) -> bool {
    has_opcode(code, 0x90) && !has_opcode(code, 0x80) && code.len() <= most_bytes
}

/// How often `jb` or `jae` follows a comparison with a small constant.
fn halvings(code: &[u8]) -> usize {
    let mut count = 0usize;
    for index in 0..code.len() {
        match code[index..] {
            [0x80 | 0x83, 0xF8..=0xFF, _, 0x72 | 0x73, ..] => count = count.wrapping_add(1),
            [0x80 | 0x83, 0xF8..=0xFF, _, 0x0F, 0x82 | 0x83, ..] => count = count.wrapping_add(1),
            _ => {}
        }
    }
    count
}

/// Whether a register is compared with zero or one.
fn tests_tag(code: &[u8]) -> bool {
    for index in 0..code.len() {
        match code[index..] {
            [0x80 | 0x83, 0xF8..=0xFF, 0 | 1, ..] | [0x84 | 0x85, 0xC0..=0xFF, ..] => return true,
            _ => {}
        }
    }
    false
}

/// How often `jmp rax` follows the sum of a table's address and an offset.
fn tables(code: &[u8]) -> usize {
    let mut count = 0usize;
    for index in 0..code.len() {
        if let [0x49, 0x03, 0xC3, 0xFF, 0xE0, ..] = code[index..] {
            count = count.wrapping_add(1);
        }
    }
    count
}

/// Whether `ret` comes before `call r10`.
fn returns_first(code: &[u8]) -> bool {
    for index in 0..code.len() {
        match code[index..] {
            [0xC3, ..] => return true,
            [0x41, 0xFF, 0xD2, ..] => return false,
            _ => {}
        }
    }
    false
}

#[test]
fn a_test_of_the_tag_is_one_comparison() {
    for ty in TYPES {
        for wanted in [LESS, 1] {
            assert!(is_straight(&from_mir(&has_tag(ty, wanted)), 24));
            assert!(is_straight(&from_code(&has_tag(ty, wanted)), 24));
        }
    }
}

#[test]
fn the_tag_is_computed_from_the_flags() {
    for ty in TYPES {
        assert!(is_straight(&from_mir(&tag(ty)), 56));
        assert!(is_straight(&from_code(&tag(ty)), 56));
    }
}

#[test]
fn a_long_match_is_searched() {
    for ty in [BYTE, Ty::Int(IntTy::I32), Ty::Int(IntTy::U64)] {
        assert!(halvings(&from_mir(&chain(ty, 40, 3))) >= 39);
        assert!(halvings(&from_code(&chain(ty, 40, 3))) >= 39);
        assert!(halvings(&from_mir(&chain(ty, 4, 1))) == 0);
    }
}

#[test]
fn each_match_of_a_function_is_searched() {
    for code in [from_mir(&mixed()), from_code(&mixed())] {
        assert!(halvings(&code) >= 15 && tables(&code) == 1);
    }
}

#[test]
fn a_dense_match_is_a_table() {
    for ty in [BYTE, Ty::Int(IntTy::I32), Ty::Int(IntTy::U64)] {
        for step in [1, 2] {
            assert!(tables(&from_mir(&chain(ty, 40, step))) == 1);
            assert!(tables(&from_code(&chain(ty, 40, step))) == 1);
        }
    }
    assert!(tables(&from_code(&chain(Ty::Int(IntTy::I32), 600, 1))) == 4);
}

#[test]
fn a_table_outlasts_the_sweep() {
    let rising = [3, 4, 5, 7, 8, 9, 10, 12, 13, 14];
    let falling = [14, 13, 12, 10, 9, 8, 7, 5, 4, 3];
    for keys in [rising, falling] {
        for plain in [7, 9, 10] {
            let mut stuck = BodyBuf::new();
            stuck.push(&Statement::Unreachable);
            for mut other in [BodyBuf::new(), set(RESULT, 99), stuck] {
                let packed = listed(BYTE, &keys, plain, &mut other);
                assert!(tables(&from_mir(&packed)) == 1);
                assert!(tables(&from_code(&packed)) == 1);
            }
        }
    }
}

#[test]
fn arms_that_enter_a_chain_share_its_search() {
    for (few, many) in [
        (from_mir(&falling(60)), from_mir(&falling(240))),
        (from_code(&falling(60)), from_code(&falling(240))),
    ] {
        assert!(many.len() / 5 < few.len());
    }
}

#[test]
fn many_joins_take_little_time() {
    assert!(from_mir(&following(9000)).len() > from_mir(&following(1)).len());
    let mut code = from_mir(&joining(70_000));

    // It is still built again, which folds the mask into the constant.
    code.truncate(200);
    assert!(!code.contains(&(MASK as u8)));
}

#[test]
fn a_tag_that_was_just_set_is_not_tested() {
    for wanted in [0, 1] {
        assert!(!tests_tag(&from_mir(&optional(wanted))));
        assert!(!tests_tag(&from_code(&optional(wanted))));
    }
}

#[test]
fn a_way_around_a_test_folds_what_it_knows() {
    for code in [
        from_mir(&optional_constant()),
        from_code(&optional_constant()),
    ] {
        assert!(!code.contains(&(MASK as u8)) && code.contains(&0x6F));
    }
}

#[test]
fn a_jump_over_a_dead_end_keeps_what_it_knows() {
    for code in [
        from_mir(&set_before_a_dead_end()),
        from_code(&set_before_a_dead_end()),
    ] {
        assert!(!code.contains(&(MASK as u8)) && code.contains(&0x6F));
    }
}

#[test]
fn the_length_of_a_range_is_known() {
    for (length, is_shorter) in [(8, false), (9, true)] {
        for code in [
            from_mir(&is_shorter_than(length)),
            from_code(&is_shorter_than(length)),
        ] {
            assert!(code.contains(&0x6F) == is_shorter);
            assert!(code.contains(&(MASK as u8)) != is_shorter);
        }
    }
}

#[test]
fn bytes_in_a_row_are_loaded_at_once() {
    for (offsets, writes, is_whole) in [
        ([5, 6, 7, 8], false, true),
        ([5, 6, 7, 8], true, false),
        ([5, 6, 7, 9], false, false),
        ([8, 7, 6, 5], false, false),
    ] {
        let function = gathering(offsets, writes);
        for code in [from_mir(&function), from_code(&function)] {
            // A narrower load is a `movzx`.
            assert!(has_opcode(&code, 0xB0) != is_whole);
        }
    }
}

#[test]
fn so_are_those_behind_an_object_that_holds_no_address_of_the_frame() {
    assert!(!has_opcode(&from_mir(&gathering_behind(0)), 0xB0));
    assert!(has_opcode(&from_mir(&gathering_behind(9)), 0xB0));
}

#[test]
fn bytes_that_shifts_join_are_loaded_at_once() {
    for (offsets, is_whole) in [
        ([5, 6, 7, 8], true),
        ([5, 6, 8, 9], false),
        ([6, 5, 7, 8], false),
    ] {
        for code in [from_mir(&shifting(offsets)), from_code(&shifting(offsets))] {
            assert!(has_opcode(&code, 0xB0) != is_whole);
        }
    }
}

#[test]
fn a_mask_keeps_a_test_or_drops_it() {
    let plain = from_mir(&masked_test(None));
    assert_eq!(from_mir(&masked_test(Some(1))), plain);
    assert!(from_mir(&masked_test(Some(0))).len() < plain.len());
}

#[test]
fn bytes_that_are_put_back_are_their_word() {
    let whole = from_code(&regrouping([(1, 0), (1, 1), (1, 2), (1, 3)])).len();
    for picked in [
        [(1, 0), (1, 1), (1, 3), (1, 2)],
        [(1, 0), (1, 1), (0, 2), (1, 3)],
        [(1, 1), (1, 2), (1, 3), (1, 3)],
    ] {
        assert!(from_code(&regrouping(picked)).len() > whole + 12);
    }
}

#[test]
fn a_call_that_never_returns_comes_last() {
    for is_first in [true, false] {
        assert!(returns_first(&from_mir(&calling(is_first, false))));
        assert!(!returns_first(&from_mir(&calling(is_first, true))));
    }
}
