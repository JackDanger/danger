use super::*;
use crate::proofs::FnProofFacts;
use crate::tv::sym::Sig;

const U32: Ty = Ty::Int(IntTy::U32);
const I32: Ty = Ty::Int(IntTy::I32);

fn evaluate(r: Rvalue, local: Ty, result: Ty) -> Result<Vec<Exit>> {
    let mut p = Program::load(&[])?;
    let spec = Spec {
        id: 1,
        path: "unit::f".into(),
        sig: Sig {
            name: "f".into(),
            params: vec![Param::Int {
                bits: 32,
                signed: false,
            }],
            ret: 32,
            signed: false,
        },
        comparisons: vec![],
        facts: FnProofFacts::default(),
    };
    let f = Function {
        generics: Default::default(),
        parameters: vec![U32],
        variables: vec![local],
        result,
        entry: Entry::Start,
        body: vec![Statement::Assign(1, r), Statement::Return(Operand::Copy(1))],
    };
    p.functions.insert(1, (spec.path.clone(), f));
    let contracts = Contracts {
        specs: Default::default(),
        lowering: Default::default(),
    };
    lift(
        &p,
        &contracts,
        &spec,
        &spec.sig.args(),
        super::super::MAX_BACKEDGES,
    )
}

#[test]
fn check_operand_sign_even_for_equal_widths() {
    let shift = |ty| {
        Rvalue::Binary(
            Op::Shr(Mode::Strict),
            ty,
            Operand::Copy(0),
            Operand::Constant(ty, 1),
        )
    };
    evaluate(shift(U32), U32, U32).unwrap();
    // A signed right shift cannot silently consume an unsigned operand.
    assert!(evaluate(shift(I32), I32, I32).is_err());
    assert!(evaluate(shift(U32), I32, I32).is_err());
    assert!(evaluate(shift(U32), U32, I32).is_err());
    assert!(evaluate(Rvalue::TruncatingCast(I32, U32, Operand::Copy(0)), U32, U32).is_err());
    assert!(
        evaluate(
            Rvalue::Binary(Op::BitAnd, U32, Operand::Copy(0), Operand::Constant(I32, 1)),
            U32,
            U32
        )
        .is_err()
    );
}

#[test]
fn malformed_literals_are_not_truncated_into_valid_programs() {
    let mask = |n| Rvalue::Binary(Op::BitAnd, U32, Operand::Copy(0), Operand::Constant(U32, n));
    evaluate(mask(0xffff_ffff), U32, U32).unwrap();
    assert!(evaluate(mask(0x1_0000_0001), U32, U32).is_err());
    assert!(
        evaluate(
            Rvalue::Operand(Operand::Constant(Ty::Bool, 2)),
            Ty::Bool,
            Ty::Bool
        )
        .is_err()
    );
}

#[test]
fn definedness_includes_unused_strict_intermediates() {
    let mut state = State::new();
    let x = Bv::var(32, "x");
    let y = Bv::lit(32, 1);
    binary(&mut state, Op::Add(Mode::Wrapping), U32, &x, &y).unwrap();
    let mut checker = crate::tv::smt::Checker::default();
    checker
        .exclude("defined wrapping operation", &state.bad)
        .unwrap();
    binary(&mut state, Op::Add(Mode::Strict), U32, &x, &y).unwrap();
    checker.feasible(&state.bad).unwrap();
    checker
        .exclude(
            "exact strict domain",
            &state.bad.ne(&x.eqv(&Bv::lit(32, u32::MAX.into()))),
        )
        .unwrap();
}

#[test]
fn stack_addresses_are_bound_to_their_frame_and_dynamic_lifetime() {
    use super::super::smt::Checker;
    use crate::mir::{Generics, Term};
    let ty = Ty::Term(3);
    let byte = Ty::Int(IntTy::U8);
    let mut f = Function {
        generics: Generics {
            parameter_count: 1,
            terms: vec![Term::Type(byte), Term::Const(2), Term::Array(1, 2)],
        },
        parameters: vec![Ty::Usize],
        variables: vec![Ty::NonNull, ty],
        result: U32,
        entry: Entry::Start,
        body: vec![],
    };
    assert_eq!(storage::length(&f, ty), Some(2));
    assert_eq!(storage::length(&f, Ty::Term(0)), None);
    let index = Bv::var(64, "i");
    let mut frame = Frame::new(
        &f,
        vec![Value::Word(Ty::Usize, index.clone())],
        State::new(),
    )
    .unwrap();
    let slot = frame.allocate(1, ty, 2).unwrap();
    let mut place = Place {
        pointer: Operand::Copy(1),
        ty,
        projections: vec![Projection::Element(Operand::Copy(0))],
    };
    let addr = frame.element(slot, &place).unwrap();
    assert!(addr.frame_bound());
    f.parameters = vec![ty];
    assert!(Frame::new(&f, vec![Value::Aggregate(0, vec![addr])], State::new()).is_err());
    let load = Place {
        pointer: Operand::Copy(1),
        ty: byte,
        projections: vec![],
    };
    assert!(frame.read_slot(slot, &index, &load).is_err());
    let bytes = vec![Bv::lit(8, 91), Bv::lit(8, 127)];
    frame.set(2, Value::Array(ty, bytes)).unwrap();
    assert!(frame.initialize(slot, &place, Operand::Copy(2)).is_err());
    place.projections.clear();
    frame.initialize(slot, &place, Operand::Copy(2)).unwrap();
    let got = frame.read_slot(slot, &index, &load).unwrap();
    let value = index
        .eqv(&Bv::lit(64, 0))
        .ite(&Bv::lit(8, 91), &Bv::lit(8, 127));
    let oob = index.uge(&Bv::lit(64, 2));
    let mut c = Checker::default();
    c.exclude(
        "precise array read and bounds",
        &frame
            .state
            .bad
            .ne(&oob)
            .or(&oob.not().and(&got.word().unwrap().ne(&value))),
    )
    .unwrap();
    frame.slots[slot] = None;
    let fresh = frame.allocate(1, ty, 2).unwrap();
    assert_ne!(fresh, slot);
    assert!(frame.element(slot, &place).is_err());
    assert!(frame.read_slot(slot, &index, &load).is_err());
    assert!(frame.read_slot(fresh, &index, &load).is_err());
}
