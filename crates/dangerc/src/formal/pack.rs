//! Single-word lock-to-atomic state-packing analysis.

use crate::ast::{Program, SharedKind};
use crate::formal::{Finding, Severity};

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut bools = Vec::new();
    let mut small_ints = Vec::new();

    for shared in &program.shared {
        if let SharedKind::Atomic { prim } = &shared.kind {
            if prim == "bool" {
                bools.push(shared.name.as_str());
            } else if matches!(prim.as_str(), "u8" | "u16" | "u32") {
                small_ints.push((shared.name.as_str(), prim.as_str()));
            }
        }
    }

    if bools.len() >= 2 {
        let total_bits = bools.len() + small_ints.len() * 16;
        let word = if total_bits <= 8 {
            "AtomicU8"
        } else if total_bits <= 16 {
            "AtomicU16"
        } else if total_bits <= 32 {
            "AtomicU32"
        } else {
            "AtomicU64"
        };
        if total_bits <= 64 {
            findings.push(Finding {
                module: module.to_owned(),
                analysis: "state-pack",
                severity: Severity::Info,
                line: None,
                message: format!(
                    "flags [{}] fit into a single `{word}` ({total_bits} bits) for lock-free CAS transitions",
                    bools.join(", ")
                ),
            });
        }
    }

    findings
}
