// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles a program for each operator on integers of 128 bits by the flat backend, into the
//! folder that the argument names. It aborts unless its results add up to a known sum.

use base::ItemId;
use layout::Layouts;
use mir::BinaryOp::{Add, Max, Min, Mul, RotateLeft, RotateRight, Sub};
use mir::Mode::{Saturating, Strict, Wrapping};
use mir::Operand::{Constant, Copy, WideConstant};
use mir::UnaryOp::{Abs, CountOnes, LeadingZeros, ReverseBits, SwapBytes, TrailingZeros};
use mir::WideOp::{OverflowingAdd, OverflowingMul, OverflowingSub};
use mir::{
    AbortKind, BinaryOp, BodyBuf, Declaration, Entry, Function, FunctionRef, Generics, IntTy,
    Intrinsic, List, Operand, PackedDeclaration, PackedFunction, Repr, Rvalue, Statement, Term,
    TermBuf, Ty, TypeDefinition, UnaryOp,
};
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const UNSIGNED: Ty = Ty::Int(IntTy::U128);

const SIGNED: Ty = Ty::Int(IntTy::I128);

const BYTE: Ty = Ty::Int(IntTy::U8);

const VALUES: [u128; 10] = [
    0x0000_0000_0000_0000_0000_0000_0000_0000,
    0x0000_0000_0000_0000_0000_0000_0000_0001,
    0x0000_0000_0000_0000_8000_0000_0000_0000,
    0x0000_0000_0000_0000_FFFF_FFFF_FFFF_FFFF,
    0x0000_0000_0000_0001_0000_0000_0000_0000,
    0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210,
    0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF,
    0x8000_0000_0000_0000_0000_0000_0000_0000,
    0xFFFF_FFFF_FFFF_FFFE_FFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF,
];

const COUNTS: [u64; 9] = [0, 1, 63, 64, 65, 127, 128, 200, 255];

/// The sum so far is multiplied by this before the next result is added.
const FACTOR: u128 = 0x9E37_79B9_7F4A_7C15_F39C_C060_5CED_C835;

#[derive(Clone, Copy)]
enum Case {
    One(UnaryOp),
    Two(BinaryOp),
    Turn(BinaryOp),
    /// The three operators that tell of an overflow.
    Flags,
}

/// The sums were worked out apart from this compiler.
const CASES: [(Case, Ty, u128); 27] = [
    (
        Case::Two(Add(Saturating)),
        UNSIGNED,
        0x0DEC_4AD2_49E3_3721_A6FC_679C_10A4_9623,
    ),
    (
        Case::Two(Add(Saturating)),
        SIGNED,
        0x4080_2ECA_86DE_1C0D_FE94_BEEF_9342_8B4D,
    ),
    (
        Case::Two(Sub(Saturating)),
        UNSIGNED,
        0x6AB7_9815_C355_7AEC_5EB7_A4ED_1F17_9015,
    ),
    (
        Case::Two(Sub(Saturating)),
        SIGNED,
        0x09EB_9FF2_24D6_F591_45AE_023C_F879_7E53,
    ),
    (
        Case::Two(Mul(Saturating)),
        UNSIGNED,
        0x511C_9BD2_E84E_A2E4_B904_4A4F_1CA0_884E,
    ),
    (
        Case::Two(Mul(Saturating)),
        SIGNED,
        0x1522_A5AA_4AB4_3966_D670_56E4_CC41_54C8,
    ),
    (
        Case::Two(Min(Strict)),
        UNSIGNED,
        0x2EE0_FB0A_CE51_6FA4_715E_F002_0F99_98A1,
    ),
    (
        Case::Two(Min(Strict)),
        SIGNED,
        0xAD9E_8F5B_A6A6_1601_6C89_C40B_3F7F_6BFF,
    ),
    (
        Case::Two(Max(Strict)),
        UNSIGNED,
        0x0C87_8539_F311_6E1A_A211_1BC4_F731_2E9F,
    ),
    (
        Case::Two(Max(Strict)),
        SIGNED,
        0x8DC9_F0E9_1ABC_C7BD_A6E6_47BB_C74B_5B41,
    ),
    (
        Case::Turn(RotateLeft),
        UNSIGNED,
        0xC041_ED8A_0AF9_4D49_4AC7_9E82_5713_474B,
    ),
    (
        Case::Turn(RotateLeft),
        SIGNED,
        0xC041_ED8A_0AF9_4D49_4AC7_9E82_5713_474B,
    ),
    (
        Case::Turn(RotateRight),
        UNSIGNED,
        0x6239_D924_556D_D045_3334_AF8C_9001_3750,
    ),
    (
        Case::Turn(RotateRight),
        SIGNED,
        0x6239_D924_556D_D045_3334_AF8C_9001_3750,
    ),
    (
        Case::One(LeadingZeros),
        UNSIGNED,
        0xA812_889C_E0AC_4F6C_221D_D704_9E04_D11E,
    ),
    (
        Case::One(LeadingZeros),
        SIGNED,
        0xA812_889C_E0AC_4F6C_221D_D704_9E04_D11E,
    ),
    (
        Case::One(TrailingZeros),
        UNSIGNED,
        0xCC5A_5C35_A746_E6D3_830C_1023_FF04_174E,
    ),
    (
        Case::One(TrailingZeros),
        SIGNED,
        0xCC5A_5C35_A746_E6D3_830C_1023_FF04_174E,
    ),
    (
        Case::One(CountOnes),
        UNSIGNED,
        0xD387_A513_CE31_1374_0737_9338_8735_28BA,
    ),
    (
        Case::One(CountOnes),
        SIGNED,
        0xD387_A513_CE31_1374_0737_9338_8735_28BA,
    ),
    (
        Case::One(SwapBytes),
        UNSIGNED,
        0xB54D_5441_C3E3_502E_4909_360C_2D8A_C96E,
    ),
    (
        Case::One(SwapBytes),
        SIGNED,
        0xB54D_5441_C3E3_502E_4909_360C_2D8A_C96E,
    ),
    (
        Case::One(ReverseBits),
        UNSIGNED,
        0x6C6E_32CA_A982_BFE5_F6C0_98FF_C7F7_F429,
    ),
    (
        Case::One(ReverseBits),
        SIGNED,
        0x6C6E_32CA_A982_BFE5_F6C0_98FF_C7F7_F429,
    ),
    (
        Case::One(Abs(Wrapping)),
        SIGNED,
        0xA52F_9F32_CE06_23DF_EF03_7723_B6E2_7571,
    ),
    (
        Case::Flags,
        UNSIGNED,
        0xA38D_75B4_0E05_DE21_4E83_FA17_79B4_0007,
    ),
    (
        Case::Flags,
        SIGNED,
        0x476E_1392_0817_8F0D_1981_6E7A_B462_6311,
    ),
];

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    declined: u64,
}

impl Backend for Flat {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        let compiled = self.backend.compile(id, function, layouts, signatures);
        self.declined += compiled.is_none() as u64;
        compiled
    }
}

fn function(parameters: &[Ty], variables: &[Ty], gives: Ty, body: &BodyBuf) -> PackedFunction {
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(parameters),
        result: gives,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn subject(case: Case, ty: Ty) -> PackedFunction {
    let mut body = BodyBuf::new();
    let (value, second) = match case {
        Case::One(operator) => (Rvalue::Unary(operator, ty, Copy(0)), ty),
        Case::Two(operator) => (Rvalue::Binary(operator, ty, Copy(0), Copy(1)), ty),
        Case::Turn(operator) => (Rvalue::Binary(operator, ty, Copy(0), Copy(1)), BYTE),
        Case::Flags => return flags(ty),
    };
    body.push(&Statement::Assign(2, value));
    body.push(&Statement::Return(Copy(2)));
    function(&[ty, second], &[ty], ty, &body)
}

/// An integer and a `bool`.
fn pair(ty: Ty) -> PackedDeclaration {
    PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        variants: List::new(&[List::new(&[ty, Ty::Bool])]),
        repr: Repr::default(),
        hides_niche: false,
    }))
}

/// It adds up each wrapped result and each flag, as `program` adds up results.
fn flags(ty: Ty) -> PackedFunction {
    let (mut body, mut terms) = (BodyBuf::new(), TermBuf::new());
    let pair = Ty::Term(terms.push(&Term::Named(ItemId::root("pair"), List::empty())));
    let operands = [Copy(0), Copy(1)];
    body.push(&Statement::Assign(2, Rvalue::Operand(WideConstant(ty, 0))));
    for operator in [OverflowingAdd, OverflowingSub, OverflowingMul] {
        let both = Rvalue::Intrinsic(Intrinsic::Wide(operator, pair), List::new(&operands));
        body.push(&Statement::Assign(4, both));
        body.push(&Statement::Assign(3, Rvalue::Extract(Copy(4), 0, 0)));
        add_up(&mut body, ty, 2, 3);
        body.push(&Statement::Assign(5, Rvalue::Extract(Copy(4), 0, 1)));
        body.push(&Statement::Assign(3, Rvalue::Cast(Ty::Bool, ty, Copy(5))));
        add_up(&mut body, ty, 2, 3);
    }
    body.push(&Statement::Return(Copy(2)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[ty, ty]),
        result: ty,
        variables: List::new(&[ty, ty, pair, Ty::Bool]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn add_up(body: &mut BodyBuf, ty: Ty, sum: u32, more: u32) {
    let scaled = Rvalue::Binary(Mul(Wrapping), ty, Copy(sum), WideConstant(ty, FACTOR));
    body.push(&Statement::Assign(sum, scaled));
    let added = Rvalue::Binary(Add(Wrapping), ty, Copy(sum), Copy(more));
    body.push(&Statement::Assign(sum, added));
}

fn seconds(case: Case, ty: Ty) -> Vec<Operand> {
    match case {
        Case::Two(_) | Case::Flags => VALUES.iter().map(|&it| WideConstant(ty, it)).collect(),
        Case::Turn(_) => COUNTS.iter().map(|&it| Constant(BYTE, it)).collect(),
        Case::One(_) => vec![WideConstant(ty, 0)],
    }
}

fn program(case: Case, ty: Ty, sum: u128) -> Program {
    let (mut body, id) = (BodyBuf::new(), ItemId::root("subject"));
    body.push(&Statement::Assign(0, Rvalue::Operand(WideConstant(ty, 0))));
    for first in VALUES {
        for second in seconds(case, ty) {
            let (callee, given) = (
                FunctionRef::Function(id, List::empty()),
                [WideConstant(ty, first), second],
            );
            body.push(&Statement::Call(1, callee, List::new(&given)));
            add_up(&mut body, ty, 0, 1);
        }
    }

    let same = Rvalue::Binary(BinaryOp::Eq, ty, Copy(0), WideConstant(ty, sum));
    body.push(&Statement::Assign(2, same));
    let mut aborts = BodyBuf::new();
    aborts.push(&Statement::Abort(AbortKind::UserAbort));
    body.push_cond(Copy(2), &mut BodyBuf::new(), &mut aborts);
    body.push(&Statement::Return(Constant(BYTE, 0)));

    let main = function(&[], &[ty, ty, Ty::Bool], BYTE, &body);
    Program {
        functions: vec![(Fixed::Main.id(), main), (id, subject(case, ty))],
        declarations: vec![(ItemId::root("pair"), pair(ty))],
    }
}

fn main() {
    let mut flat = Flat {
        backend: flat::Backend::new(),
        declined: 0,
    };
    for (index, &(case, ty, sum)) in CASES.iter().enumerate() {
        let name = format!("case-{}", index);
        save(&name, executable(&program(case, ty, sum), true, &mut flat));
    }
    println!("declined: {}", flat.declined);
}
