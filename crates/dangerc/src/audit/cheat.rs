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

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::ast::Program;
use crate::cargo::json::Json;
use crate::cli::quoted;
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
    /// Z3-verified `#[ensures(...)]` clauses that hold on the actual body and rule out accepted cheats.
    pub suggestions: Vec<String>,
    /// Previously refused cheats (from `--refuse <file>`) that are still accepted by this function.
    pub refused_regressed: Vec<String>,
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
                    suggestions: Vec::new(),
                    refused_regressed: Vec::new(),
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
                    suggestions: p.suggestions,
                    refused_regressed: Vec::new(),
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

/// Loads previously refused cheat pairs (`function` -> set of cheat bodies) from `path`,
/// flags any refused cheat that is still accepted in `audits` as a regression, merges any
/// newly observed cheats into the refusal set, and persists the updated JSON file to `path`.
pub fn apply_refuse(audits: &mut [CheatAudit], path: &Path) -> Result<(), String> {
    let mut refused: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    if path.exists() {
        let text = std::fs::read_to_string(path)
            .map_err(|e| format!("--refuse: cannot read {}: {e}", path.display()))?;
        let parsed = Json::parse(&text)
            .map_err(|e| format!("--refuse: invalid JSON in {}: {e}", path.display()))?;
        for entry in parsed.get("refused").array() {
            if let (Some(fn_name), Some(cheat)) = (entry.get("function").str(), entry.get("cheat").str()) {
                refused.entry(fn_name.to_string()).or_default().insert(cheat.to_string());
            }
        }
    }

    for audit in audits.iter_mut() {
        if let Some(prev) = refused.get(&audit.fn_name) {
            for c in &audit.cheats {
                if prev.contains(c) && !audit.refused_regressed.contains(c) {
                    audit.refused_regressed.push(c.clone());
                }
            }
        }
        for c in &audit.cheats {
            refused.entry(audit.fn_name.clone()).or_default().insert(c.clone());
        }
    }

    let mut entries = Vec::new();
    for (fn_name, cheats) in &refused {
        for c in cheats {
            entries.push(format!("    {{\"function\":{},\"cheat\":{}}}", quoted(fn_name), quoted(c)));
        }
    }
    let body = if entries.is_empty() {
        "{\n  \"version\": 1,\n  \"refused\": []\n}\n".to_string()
    } else {
        format!("{{\n  \"version\": 1,\n  \"refused\": [\n{}\n  ]\n}}\n", entries.join(",\n"))
    };
    crate::write_if_changed(path, &body).map_err(|e| format!("--refuse: cannot write {}: {e}", path.display()))?;
    Ok(())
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

    #[test]
    fn suggests_verified_strengthening_for_accepted_cheats() {
        let src = r#"
#[requires(x < 100)]
#[ensures(|ret| ret >= x)]
fn bump(x: u64) -> u64 {
    x + 1
}

#[requires(x <= 100)]
#[ensures(|ret| ret <= 100)]
fn halve(x: u64) -> u64 {
    x / 2
}
"#;
        let prog = parse_prog(src);
        let audits = synthesize(&prog, &[]);
        assert_eq!(audits.len(), 2);
        let bump = audits.iter().find(|a| a.fn_name == "bump").expect("bump");
        assert!(
            bump.suggestions.iter().any(|s| s == "#[ensures(|ret| ret != x)]"),
            "expected `#[ensures(|ret| ret != x)]` suggestion for bump: {:?}",
            bump.suggestions
        );
        let halve = audits.iter().find(|a| a.fn_name == "halve").expect("halve");
        assert!(
            halve.suggestions.iter().any(|s| s.contains("ret > 0") || s.contains("x / 2")),
            "expected verified strengthening suggestion for halve: {:?}",
            halve.suggestions
        );
    }

    #[test]
    fn refuse_persists_cheats_and_detects_regressions() {
        let weak_src = r#"
#[requires(x < 100)]
#[ensures(|ret| ret >= x)]
fn bump(x: u64) -> u64 {
    x + 1
}
"#;
        let strong_src = r#"
#[requires(x < 100)]
#[ensures(|ret| ret == x + 1)]
fn bump(x: u64) -> u64 {
    x + 1
}
"#;
        let dir = std::env::temp_dir().join(format!("danger-refuse-test-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let refuse_file = dir.join("refused.json");
        let _ = std::fs::remove_file(&refuse_file);

        // First run: records `return x` in refused.json (no prior regressions yet).
        let mut first = synthesize(&parse_prog(weak_src), &[]);
        apply_refuse(&mut first, &refuse_file).expect("first apply_refuse");
        assert!(first[0].refused_regressed.is_empty());
        let saved = std::fs::read_to_string(&refuse_file).expect("read refused.json");
        assert!(saved.contains("\"bump\"") && saved.contains("\"return x\""), "saved: {saved}");

        // Second run on still-weak contract: flags previously refused cheats as regressions.
        let mut second = synthesize(&parse_prog(weak_src), &[]);
        apply_refuse(&mut second, &refuse_file).expect("second apply_refuse");
        assert!(
            second[0].refused_regressed.iter().any(|c| c == "return x")
                && second[0].refused_regressed.iter().any(|c| c == "return u64::MAX"),
            "expected return x and return u64::MAX regressions: {:?}",
            second[0].refused_regressed
        );

        // Third run after strengthening: zero regressions, all cheats rejected.
        let mut third = synthesize(&parse_prog(strong_src), &[]);
        apply_refuse(&mut third, &refuse_file).expect("third apply_refuse");
        assert_eq!(third[0].status, CheatStatus::Rejected);
        assert!(third[0].refused_regressed.is_empty());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn flags_richer_offset_and_option_some_cheats() {
        let src = r#"
#[requires(x < 100)]
#[ensures(|ret| ret > x)]
fn add_two(x: u64) -> u64 {
    x + 2
}

#[requires(x < 100)]
#[ensures(|ret| ret.is_some())]
fn wrap_next(x: u64) -> Option<u64> {
    Some(x + 1)
}
"#;
        let prog = parse_prog(src);
        let audits = synthesize(&prog, &[]);
        assert_eq!(audits.len(), 2);

        let add_two = audits.iter().find(|a| a.fn_name == "add_two").expect("add_two");
        assert_eq!(add_two.status, CheatStatus::CheatAccepted);
        assert!(
            add_two.cheats.iter().any(|c| c == "return x + 1"),
            "expected `return x + 1` cheat: {:?}",
            add_two.cheats
        );
        assert!(
            !add_two.suggestions.is_empty(),
            "expected strengthening suggestions for add_two"
        );

        let wrap_next = audits.iter().find(|a| a.fn_name == "wrap_next").expect("wrap_next");
        assert_eq!(wrap_next.status, CheatStatus::CheatAccepted);
        assert!(
            wrap_next.cheats.iter().any(|c| c == "return Some(0)")
                && wrap_next.cheats.iter().any(|c| c == "return Some(x)"),
            "expected Some(0) and Some(x) cheats: {:?}",
            wrap_next.cheats
        );
    }
}
