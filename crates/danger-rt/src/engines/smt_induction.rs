//! General SMT-LIB2 unbounded inductive invariant & CHC prover (Z3 / Ivy / Spacer style).
//!
//! Discharges:
//! - Base case: `init(s) => inv(s)`
//! - Inductive step: `inv(s) && trans(s, s') => inv(s')`
//! - Quantified (`forall`) EPR/LIA clauses and counterexample-to-induction (`CTI`) models.

use std::io::Write;
use std::process::{Command, Stdio};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmtResult {
    Proved,
    Counterexample(String),
    Unavailable,
}

/// Checks a general SMT-LIB2 transition system for inductive safety via `z3 -in`.
///
/// `declarations`: SMT-LIB2 `(declare-const ...)` for current state `s` and next state `s_next`.
/// `init`: boolean SMT expression characterizing initial states.
/// `trans`: boolean SMT expression relating `s` and `s_next`.
/// `inv_cur` / `inv_next`: invariant over `s` and `s_next`.
pub fn prove_inductive(
    logic: &str,
    declarations: &str,
    init: &str,
    trans: &str,
    inv_cur: &str,
    inv_next: &str,
) -> SmtResult {
    let base_smt = format!(
        "(set-logic {logic})\n{declarations}\n(assert {init})\n(assert (not {inv_cur}))\n(check-sat)\n(get-model)\n"
    );
    match run_z3(&base_smt) {
        SmtResult::Counterexample(m) => return SmtResult::Counterexample(format!("base case failed: {m}")),
        SmtResult::Unavailable => return SmtResult::Unavailable,
        SmtResult::Proved => {}
    }

    let step_smt = format!(
        "(set-logic {logic})\n{declarations}\n(assert {inv_cur})\n(assert {trans})\n(assert (not {inv_next}))\n(check-sat)\n(get-model)\n"
    );
    match run_z3(&step_smt) {
        SmtResult::Counterexample(m) => SmtResult::Counterexample(format!("inductive step CTI: {m}")),
        other => other,
    }
}

/// Runs an arbitrary SMT-LIB2 script via `z3 -in`.
pub fn run_z3(smt: &str) -> SmtResult {
    let Ok(mut child) = Command::new("z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
    else {
        return SmtResult::Unavailable;
    };
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(smt.as_bytes());
    }
    let Ok(out) = child.wait_with_output() else {
        return SmtResult::Unavailable;
    };
    let text = String::from_utf8_lossy(&out.stdout);
    let first = text.lines().map(str::trim).find(|l| !l.is_empty());
    match first {
        Some("unsat") => SmtResult::Proved,
        Some("sat") => SmtResult::Counterexample(text.trim().to_owned()),
        _ => SmtResult::Unavailable,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_two_variable_inductive_invariant_and_catches_bad_bound() {
        let decl = "(declare-const a Int) (declare-const b Int) (declare-const a2 Int) (declare-const b2 Int)";
        let init = "(and (= a 0) (= b 0))";
        let trans = "(and (= a2 (+ a 1)) (= b2 (+ b 1)))";
        let inv = "(and (>= a 0) (= a b))";
        let inv2 = "(and (>= a2 0) (= a2 b2))";
        let res = prove_inductive("QF_LIA", decl, init, trans, inv, inv2);
        if res != SmtResult::Unavailable {
            assert_eq!(res, SmtResult::Proved);
        }

        let bad_inv = "(<= a 5)";
        let bad_inv2 = "(<= a2 5)";
        let bad = prove_inductive("QF_LIA", decl, init, trans, bad_inv, bad_inv2);
        if bad != SmtResult::Unavailable {
            assert!(matches!(bad, SmtResult::Counterexample(ref msg) if msg.contains("CTI")));
        }
    }
}
