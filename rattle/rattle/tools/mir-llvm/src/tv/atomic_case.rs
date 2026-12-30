// A synthetic leaf over a single borrowed slice. Shared by the unit
// tests and the standalone MIR writer used by check.py.
pub(crate) fn private_update(slice: u64, order: crate::mir::Ordering) -> crate::mir::Function {
    use crate::mir::{
        BinaryOp, Entry, Function, Generics, IntTy, Intrinsic,
        Operand::{Constant, Copy},
        Rvalue::{Binary, Extract, Intrinsic as Invoke, TruncatingCast},
        Statement::{Assign, Cond, Return},
        Term, Ty,
    };
    let byte = Ty::Int(IntTy::U8);
    let word = Ty::Int(IntTy::U32);
    Function {
        generics: Generics {
            parameter_count: 0,
            terms: vec![Term::Type(byte), Term::Named(slice, vec![0])],
        },
        parameters: vec![Ty::Term(1), word],
        result: word,
        variables: vec![Ty::NonNull, Ty::Usize, Ty::Bool, byte, byte, Ty::Unit, word],
        entry: Entry::Start,
        body: vec![
            Assign(2, Extract(Copy(0), 0, 0)),
            Assign(3, Extract(Copy(0), 0, 1)),
            Assign(
                4,
                Binary(BinaryOp::Eq, Ty::Usize, Copy(3), Constant(Ty::Usize, 0)),
            ),
            Cond(Copy(4), vec![Return(Constant(word, 0))], vec![]),
            Assign(5, Invoke(Intrinsic::AtomicLoad(order, byte), vec![Copy(2)])),
            Assign(6, TruncatingCast(word, byte, Copy(1))),
            Assign(
                7,
                Invoke(Intrinsic::AtomicStore(order, byte), vec![Copy(2), Copy(6)]),
            ),
            Assign(8, TruncatingCast(byte, word, Copy(5))),
            Return(Copy(8)),
        ],
    }
}
