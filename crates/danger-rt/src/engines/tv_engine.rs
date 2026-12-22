//! Alive2-style SMT bitvector translation validation engine.
//!
//! Proves equivalence of lowered micro-IR expressions (`Add`, `Sub`, `Mul`, `And`, `Or`, `Xor`,
//! `Shl`, `Lshr`) over fixed-width bitvectors via Z3 (`QF_BV`).

use crate::engines::smt_induction::{run_z3, SmtResult};

/// Proves that two SMT-LIB2 bitvector expressions over variables `vars` (of width `bits`) are
/// identical for **every** possible input bit pattern.
pub fn validate_bv_equiv(bits: u32, vars: &[&str], lhs: &str, rhs: &str) -> SmtResult {
    let mut smt = String::from("(set-logic QF_BV)\n");
    for v in vars {
        smt.push_str(&format!("(declare-const {v} (_ BitVec {bits}))\n"));
    }
    smt.push_str(&format!("(assert (distinct {lhs} {rhs}))\n(check-sat)\n(get-model)\n"));
    run_z3(&smt)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validates_strength_reduction_and_catches_bad_shift() {
        // x * 8 == x << 3 for all 64-bit bitvectors.
        let ok = validate_bv_equiv(
            64,
            &["x"],
            "(bvmul x (_ bv8 64))",
            "(bvshl x (_ bv3 64))",
        );
        if ok != SmtResult::Unavailable {
            assert_eq!(ok, SmtResult::Proved);
        }

        // x * 8 != x << 2.
        let bad = validate_bv_equiv(
            64,
            &["x"],
            "(bvmul x (_ bv8 64))",
            "(bvshl x (_ bv2 64))",
        );
        if bad != SmtResult::Unavailable {
            assert!(matches!(bad, SmtResult::Counterexample(_)));
        }
    }
}
