//! Single-word lock-to-atomic state-packing analysis.

use crate::ast::{Program, SharedKind};
use crate::formal::Finding;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut fields: Vec<(&str, usize)> = Vec::new();

    for shared in &program.shared {
        if let SharedKind::Atomic { prim } = &shared.kind {
            if let Some(bits) = packable_bits(prim) {
                fields.push((shared.name.as_str(), bits));
            }
        }
    }

    if fields.len() < 2 {
        return Vec::new();
    }

    let total_bits: usize = fields.iter().map(|(_, bits)| *bits).sum();
    let Some(word) = target_atomic_word(total_bits) else {
        return Vec::new();
    };

    let names: Vec<&str> = fields.iter().map(|(name, _)| *name).collect();
    vec![Finding::info(
        module,
        "state-pack",
        None,
        format!(
            "fields [{}] fit into a single `{word}` ({total_bits} bits) for lock-free CAS transitions",
            names.join(", ")
        ),
    )]
}

fn packable_bits(prim: &str) -> Option<usize> {
    match prim {
        "bool" => Some(1),
        "u8" | "i8" => Some(8),
        "u16" | "i16" => Some(16),
        "u32" | "i32" => Some(32),
        _ => None,
    }
}

fn target_atomic_word(total_bits: usize) -> Option<&'static str> {
    if total_bits <= 8 {
        Some("AtomicU8")
    } else if total_bits <= 16 {
        Some("AtomicU16")
    } else if total_bits <= 32 {
        Some("AtomicU32")
    } else if total_bits <= 64 {
        Some("AtomicU64")
    } else {
        None
    }
}
