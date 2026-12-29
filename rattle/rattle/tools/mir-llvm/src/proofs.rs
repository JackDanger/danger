// Proof-derived optimization facts emitted by Danger's SMT contract prover,
// AnTT soundness proofs, and concurrency memory-model synthesizer.
use crate::mir::ItemId;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntRange {
    pub lo: i128,
    pub hi_incl: i128,
    pub signed: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamFact {
    Range(IntRange),
    Pow2,
    NonZero,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProvedAtomicOrder {
    Monotonic,
    Acquire,
    Release,
    AcqRel,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FnProofFacts {
    pub no_overflow: bool,
    pub unreachable_trap: bool,
    pub ret_range: Option<IntRange>,
    pub param_facts: Vec<(usize, ParamFact)>,
    pub atomic_order: Option<ProvedAtomicOrder>,
}

#[derive(Debug, Default)]
pub struct ProofFacts {
    by_id: HashMap<ItemId, FnProofFacts>,
    by_name: HashMap<String, FnProofFacts>,
}

impl ProofFacts {
    pub fn read_file(&mut self, path: &str) -> Result<(), String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        // Untrusted format 1 files are only summaries. They can name a
        // different function with the same short name, or assert an
        // arbitrary ordering without a memory-model proof. Never install
        // these entries, even if the MIR itself has a valid verdict.
        let mut candidate = Self::default();
        candidate.add(path, &text)?;
        if !candidate.by_id.is_empty() || !candidate.by_name.is_empty() {
            return Err(format!("{path}: format 1 proof facts are not bound to a checked MIR derivation"));
        }
        Ok(())
    }

    /// Format:
    ///   format 1
    ///   no_overflow <path_or_name>
    ///   unreachable_trap <path_or_name>
    ///   ret_range <path_or_name> <lo> <hi_incl> <s|u>
    ///   param_range <path_or_name> <param_idx> <lo> <hi_incl> <s|u>
    ///   param_pow2 <path_or_name> <param_idx>
    ///   param_nonzero <path_or_name> <param_idx>
    ///   atomic_order <path_or_name> <monotonic|acquire|release|acq_rel>
    pub fn add(&mut self, path: &str, text: &str) -> Result<(), String> {
        let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#'));
        if lines.next() != Some("format 1") {
            return Err(format!("{path}: expected `format 1` header"));
        }
        for line in lines {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let Some(&kind) = parts.first() else { continue };
            if parts.len() < 2 {
                return Err(format!("{path}: malformed proof fact `{line}`"));
            }
            let target = parts[1];
            let entry = self.entry_mut(target);
            match kind {
                "no_overflow" if parts.len() == 2 => {
                    entry.no_overflow = true;
                }
                "unreachable_trap" if parts.len() == 2 => {
                    entry.unreachable_trap = true;
                }
                "ret_range" if parts.len() == 5 => {
                    let range = parse_range(path, line, parts[2], parts[3], parts[4])?;
                    entry.ret_range = Some(range);
                }
                "param_range" if parts.len() == 6 => {
                    let idx: usize = parts[2]
                        .parse()
                        .map_err(|_| format!("{path}: invalid param index in `{line}`"))?;
                    let range = parse_range(path, line, parts[3], parts[4], parts[5])?;
                    entry.param_facts.push((idx, ParamFact::Range(range)));
                }
                "param_pow2" if parts.len() == 3 => {
                    let idx: usize = parts[2]
                        .parse()
                        .map_err(|_| format!("{path}: invalid param index in `{line}`"))?;
                    entry.param_facts.push((idx, ParamFact::Pow2));
                }
                "param_nonzero" if parts.len() == 3 => {
                    let idx: usize = parts[2]
                        .parse()
                        .map_err(|_| format!("{path}: invalid param index in `{line}`"))?;
                    entry.param_facts.push((idx, ParamFact::NonZero));
                }
                "atomic_order" if parts.len() == 3 => {
                    let order = match parts[2] {
                        "monotonic" | "relaxed" => ProvedAtomicOrder::Monotonic,
                        "acquire" => ProvedAtomicOrder::Acquire,
                        "release" => ProvedAtomicOrder::Release,
                        "acq_rel" => ProvedAtomicOrder::AcqRel,
                        _ => return Err(format!("{path}: unknown atomic_order in `{line}`")),
                    };
                    entry.atomic_order = Some(order);
                }
                _ => return Err(format!("{path}: unknown proof fact `{line}`")),
            }
        }
        Ok(())
    }

    fn entry_mut(&mut self, target: &str) -> &mut FnProofFacts {
        if target.contains("::") {
            let segments: Vec<&str> = target.split("::").collect();
            let id = crate::program::item_id(&segments);
            self.by_id.entry(id).or_default()
        } else if let Some(hex) = target.strip_prefix("0x") {
            if let Ok(id) = u64::from_str_radix(hex, 16) {
                return self.by_id.entry(id).or_default();
            }
            self.by_name.entry(target.to_string()).or_default()
        } else {
            self.by_name.entry(target.to_string()).or_default()
        }
    }

    pub fn lookup(&self, id: ItemId, full_path: &str) -> Option<&FnProofFacts> {
        if let Some(f) = self.by_id.get(&id) {
            return Some(f);
        }
        let short = full_path.rsplit("::").next().unwrap_or(full_path);
        self.by_name.get(short)
    }
}

fn parse_range(path: &str, line: &str, lo: &str, hi: &str, sign: &str) -> Result<IntRange, String> {
    let lo: i128 = lo.parse().map_err(|_| format!("{path}: invalid lo in `{line}`"))?;
    let hi_incl: i128 = hi.parse().map_err(|_| format!("{path}: invalid hi in `{line}`"))?;
    let signed = match sign {
        "s" => true,
        "u" => false,
        _ => return Err(format!("{path}: invalid sign `{sign}` in `{line}`")),
    };
    if lo > hi_incl {
        return Err(format!("{path}: lo > hi in `{line}`"));
    }
    Ok(IntRange { lo, hi_incl, signed })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_all_proof_fact_kinds() {
        let mut facts = ProofFacts::default();
        facts
            .add(
                "test.pfacts",
                "format 1\n\
                 # comment\n\
                 no_overflow registry::sqlite_wal_hash\n\
                 ret_range registry::sqlite_wal_hash 0 8191 s\n\
                 param_range sqlite_logest_add 0 -32768 32767 s\n\
                 param_pow2 danger_pcache1_fetch_lookup 1\n\
                 param_nonzero danger_pcache1_fetch_lookup 1\n\
                 unreachable_trap sqlite_wal_hash\n\
                 atomic_order danger_wal_find_frame monotonic\n",
            )
            .unwrap();
        let id = crate::program::item_id(&["registry", "sqlite_wal_hash"]);
        let f = facts.lookup(id, "registry::sqlite_wal_hash").unwrap();
        assert!(f.no_overflow);
        assert!(f.ret_range == Some(IntRange { lo: 0, hi_incl: 8191, signed: true }));
        let f2 = facts.lookup(999, "registry::danger_pcache1_fetch_lookup").unwrap();
        assert_eq!(f2.param_facts.len(), 2);
        let f3 = facts.lookup(888, "registry::danger_wal_find_frame").unwrap();
        assert_eq!(f3.atomic_order, Some(ProvedAtomicOrder::Monotonic));
    }
}

#[test]
fn external_facts_cannot_change_codegen_by_name_or_id() {
    let path = std::env::temp_dir().join(format!("danger-facts-{}.txt", std::process::id()));
    let mut facts = ProofFacts::default();
    for line in [
        "atomic_order queue::publish relaxed",
        "no_overflow 0x123",
        "unreachable_trap read",
        "param_nonzero read 0",
        "ret_range read 1 2 u",
    ] {
        std::fs::write(&path, format!("format 1\n{line}\n")).unwrap();
        let why = facts.read_file(path.to_str().unwrap()).unwrap_err();
        assert!(why.contains("not bound"), "{why}");
        assert!(facts.by_id.is_empty() && facts.by_name.is_empty());
    }
    std::fs::remove_file(path).unwrap();
}
