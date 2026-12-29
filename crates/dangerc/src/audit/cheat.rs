//! Adversarial "cheat" synthesis for `danger audit`.
//!
//! For each contracted function with `#[ensures]`, tests whether trivial "cheat"
//! bodies (such as returning a constant `0`/`1`/`-1`/`false`/`true`/`None` or
//! returning an input parameter unchanged) satisfy `#[requires] => #[ensures]` in
//! Z3 while remaining semantically distinct from the actual function body.
//!
//! If a trivial cheat body satisfies the contract, flags it as `cheat_accepted`
//! so developers immediately see that the postcondition is too weak to pin down
//! the intended behavior.
//!
//! Inspired by `Krshs90/rattle-guard`'s `cheat` synthesis (MIT).

use crate::ast::Program;
use crate::formal::control::contracts;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheatStatus {
    /// One or more trivial cheat bodies satisfied `#[requires] => #[ensures]`.
    CheatAccepted,
    /// All tested trivial cheat bodies were rejected by `#[ensures]`.
    Rejected,
}

impl CheatStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::CheatAccepted => "cheat_accepted",
            Self::Rejected => "rejected",
        }
    }
}

#[derive(Debug, Clone)]
pub struct CheatAudit {
    pub fn_name: String,
    pub line: u32,
    pub status: CheatStatus,
    /// Trivial cheat bodies accepted by the contract (e.g. `["return 0", "return x"]`).
    pub cheats: Vec<String>,
    pub ensures: Vec<String>,
    pub tested: usize,
    pub reason: String,
    pub accepted: Option<String>,
}

/// Runs adversarial cheat synthesis over every contracted function with `#[ensures]` in `program`.
pub fn synthesize(program: &Program, selected: &[String]) -> Vec<CheatAudit> {
    if !contracts::has_contracts(program) {
        return Vec::new();
    }
    let probes = contracts::probe_cheats(program, selected);
    probes
        .into_iter()
        .map(|p| {
            let accept_id = format!("cheat_{}", p.fn_name);
            let accepted = program
                .acceptances
                .iter()
                .find(|a| a.claim == accept_id)
                .map(|a| a.reason.clone());
            if p.accepted_cheats.is_empty() {
                CheatAudit {
                    fn_name: p.fn_name.clone(),
                    line: p.line,
                    status: CheatStatus::Rejected,
                    cheats: Vec::new(),
                    ensures: p.ensures_exprs,
                    tested: p.tested_candidates,
                    reason: format!(
                        "all {} trivial cheat bodies were rejected by `{}`'s contract",
                        p.tested_candidates, p.fn_name
                    ),
                    accepted,
                }
            } else {
                let list = p
                    .accepted_cheats
                    .iter()
                    .map(|c| format!("`{c}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                CheatAudit {
                    fn_name: p.fn_name.clone(),
                    line: p.line,
                    status: CheatStatus::CheatAccepted,
                    cheats: p.accepted_cheats,
                    ensures: p.ensures_exprs,
                    tested: p.tested_candidates,
                    reason: format!(
                        "trivial cheat body {list} satisfies `{}`'s `#[requires] => #[ensures]` contract",
                        p.fn_name
                    ),
                    accepted,
                }
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_prog(src: &str) -> Program {
        crate::parser::parse(crate::lexer::lex(src).expect("lex")).expect("parse")
    }

    #[test]
    fn flags_constant_zero_cheat_on_weak_postcondition() {
        let src = r#"
#[requires(x <= 100)]
#[ensures(|ret| ret <= 100)]
fn halve(x: u64) -> u64 {
    x / 2
}
"#;
        let prog = parse_prog(src);
        let audits = synthesize(&prog, &[]);
        assert_eq!(audits.len(), 1);
        assert_eq!(audits[0].fn_name, "halve");
        assert_eq!(audits[0].status, CheatStatus::CheatAccepted);
        assert!(
            audits[0].cheats.iter().any(|c| c == "return 0"),
            "expected `return 0` cheat: {:?}",
            audits[0].cheats
        );
    }

    #[test]
    fn flags_identity_param_cheat_on_weak_postcondition() {
        let src = r#"
#[requires(x < 100)]
#[ensures(|ret| ret >= x)]
fn bump(x: u64) -> u64 {
    x + 1
}
"#;
        let prog = parse_prog(src);
        let audits = synthesize(&prog, &[]);
        assert_eq!(audits.len(), 1);
        assert_eq!(audits[0].fn_name, "bump");
        assert_eq!(audits[0].status, CheatStatus::CheatAccepted);
        assert!(
            audits[0].cheats.iter().any(|c| c == "return x"),
            "expected `return x` identity cheat: {:?}",
            audits[0].cheats
        );
    }

    #[test]
    fn strong_postcondition_rejects_all_trivial_cheats() {
        let src = r#"
#[requires(x < 100)]
#[ensures(|ret| ret == x + 1)]
fn exact_bump(x: u64) -> u64 {
    x + 1
}
"#;
        let prog = parse_prog(src);
        let audits = synthesize(&prog, &[]);
        assert_eq!(audits.len(), 1);
        assert_eq!(audits[0].fn_name, "exact_bump");
        assert_eq!(audits[0].status, CheatStatus::Rejected, "unexpected cheat: {:?}", audits[0]);
        assert!(audits[0].cheats.is_empty());
        assert!(audits[0].tested >= 3);
    }

    #[test]
    fn legitimate_identity_function_is_not_falsely_flagged() {
        let src = r#"
#[ensures(|ret| ret == x)]
fn identity(x: u64) -> u64 {
    x
}
"#;
        let prog = parse_prog(src);
        let audits = synthesize(&prog, &[]);
        assert_eq!(audits.len(), 1);
        assert_eq!(audits[0].status, CheatStatus::Rejected, "identity fn must not be flagged as a cheat: {:?}", audits[0]);
    }
}
