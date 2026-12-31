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
    pub mir_sha256: Option<String>,
    pub no_overflow: bool,
    pub unreachable_trap: bool,
    pub ret_range: Option<IntRange>,
    pub param_facts: Vec<(usize, ParamFact)>,
    pub atomic_order: Option<ProvedAtomicOrder>,
    pub loop_bound: Option<u32>,
    /// Proved by `proofs/src/PointerAttributes.antt::proj_inbounds_sound` and
    /// `elem_inbounds_sound`: field/element projections stay inside one live allocation.
    pub inbounds_proj: bool,
    /// MIR parameter indices proved disjoint from other pointer parameters
    /// (`proofs/src/PointerAttributes.antt::disjoint_args_noalias_sound`).
    pub param_noalias: Vec<usize>,
    /// Indirect `Pass::Pointer` return buffer (`%result`) is proved disjoint from inputs.
    pub sret_noalias: bool,
}

#[derive(Debug, Default)]
pub struct ProofFacts {
    by_id: HashMap<ItemId, FnProofFacts>,
    by_name: HashMap<String, FnProofFacts>,
}

impl ProofFacts {
    /// Computes the canonical lowercase hex SHA-256 digest of a decoded MIR
    /// function's structure (generics, parameters, return type, locals, entry,
    /// and body operations).
    pub fn function_mir_sha256(function: &crate::mir::Function) -> String {
        crate::sha256::hex_digest(&crate::encode::packed_function(function))
    }

    pub fn read_file(&mut self, path: &str) -> Result<(), String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        let header = text
            .lines()
            .map(str::trim)
            .find(|l| !l.is_empty() && !l.starts_with('#'));
        match header {
            Some("format 1") => {
                // Untrusted format 1 files are only summaries. They can name a
                // different function with the same short name, or assert an
                // arbitrary ordering without a memory-model proof. Never install
                // these entries, even if the MIR itself has a valid verdict.
                let mut candidate = Self::default();
                candidate.add(path, &text)?;
                if !candidate.by_id.is_empty() || !candidate.by_name.is_empty() {
                    return Err(format!(
                        "{path}: format 1 proof facts are not bound to a checked MIR derivation"
                    ));
                }
                Ok(())
            }
            Some("format 2") => self.add(path, &text),
            _ => Err(format!("{path}: expected `format 1` or `format 2` header")),
        }
    }

    /// Format:
    ///   format 1 | format 2
    ///   bind <path_or_name> mir_sha256 <64-hex>        (format 2 required per target)
    ///   no_overflow <path_or_name>
    ///   unreachable_trap <path_or_name>
    ///   ret_range <path_or_name> <lo> <hi_incl> <s|u>
    ///   param_range <path_or_name> <param_idx> <lo> <hi_incl> <s|u>
    ///   param_pow2 <path_or_name> <param_idx>
    ///   param_nonzero <path_or_name> <param_idx>
    ///   atomic_order <path_or_name> <monotonic|acquire|release|acq_rel>
    ///   loop_bound <path_or_name> <1..=1024>
    ///   inbounds_proj <path_or_name>
    ///   param_noalias <path_or_name> <param_idx>
    ///   sret_noalias <path_or_name>
    pub fn add(&mut self, path: &str, text: &str) -> Result<(), String> {
        let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#'));
        let version = match lines.next() {
            Some("format 1") => 1u8,
            Some("format 2") => 2u8,
            _ => return Err(format!("{path}: expected `format 1` or `format 2` header")),
        };
        let mut candidate = Self::default();
        let mut targets: Vec<String> = Vec::new();
        for line in lines {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let Some(&kind) = parts.first() else { continue };
            if parts.len() < 2 {
                return Err(format!("{path}: malformed proof fact `{line}`"));
            }
            let target = parts[1];
            if !targets.iter().any(|t| t == target) {
                targets.push(target.to_string());
            }
            let entry = candidate.entry_mut(target);
            match kind {
                "bind" if parts.len() == 4 && parts[2] == "mir_sha256" => {
                    if version < 2 {
                        return Err(format!("{path}: `bind` requires `format 2` in `{line}`"));
                    }
                    let digest = parts[3];
                    if !is_valid_sha256_hex(digest) {
                        return Err(format!("{path}: invalid mir_sha256 digest `{digest}` in `{line}`"));
                    }
                    let digest = digest.to_ascii_lowercase();
                    if let Some(existing) = &entry.mir_sha256 {
                        if existing != &digest {
                            return Err(format!(
                                "{path}: conflicting mir_sha256 bind for `{target}`"
                            ));
                        }
                    } else {
                        entry.mir_sha256 = Some(digest);
                    }
                }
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
                "loop_bound" if parts.len() == 3 => {
                    let bound: u32 = parts[2]
                        .parse()
                        .map_err(|_| format!("{path}: invalid loop_bound in `{line}`"))?;
                    if bound == 0 || bound > 1024 {
                        return Err(format!("{path}: loop_bound out of range (1..=1024) in `{line}`"));
                    }
                    entry.loop_bound = Some(entry.loop_bound.map_or(bound, |b| b.min(bound)));
                }
                "inbounds_proj" if parts.len() == 2 => {
                    entry.inbounds_proj = true;
                }
                "param_noalias" if parts.len() == 3 => {
                    let idx: usize = parts[2]
                        .parse()
                        .map_err(|_| format!("{path}: invalid param index in `{line}`"))?;
                    if !entry.param_noalias.contains(&idx) {
                        entry.param_noalias.push(idx);
                    }
                }
                "sret_noalias" if parts.len() == 2 => {
                    entry.sret_noalias = true;
                }
                _ => return Err(format!("{path}: unknown proof fact `{line}`")),
            }
        }
        if version == 2 {
            for target in &targets {
                let entry = candidate.entry_ref(target);
                if entry.is_some_and(|e| e.mir_sha256.is_none()) {
                    return Err(format!(
                        "{path}: proof facts for `{target}` are not bound to a mir_sha256 digest"
                    ));
                }
            }
        }
        self.merge(path, candidate)
    }

    fn merge(&mut self, path: &str, other: Self) -> Result<(), String> {
        for (id, incoming) in &other.by_id {
            if let Some(existing) = self.by_id.get(id)
                && let (Some(a), Some(b)) = (&existing.mir_sha256, &incoming.mir_sha256)
                && a != b
            {
                return Err(format!(
                    "{path}: conflicting mir_sha256 bind for item {id:#x}"
                ));
            }
        }
        for (name, incoming) in &other.by_name {
            if let Some(existing) = self.by_name.get(name)
                && let (Some(a), Some(b)) = (&existing.mir_sha256, &incoming.mir_sha256)
                && a != b
            {
                return Err(format!(
                    "{path}: conflicting mir_sha256 bind for `{name}`"
                ));
            }
        }
        for (id, incoming) in other.by_id {
            merge_fn_facts(self.by_id.entry(id).or_default(), incoming);
        }
        for (name, incoming) in other.by_name {
            merge_fn_facts(self.by_name.entry(name).or_default(), incoming);
        }
        Ok(())
    }

    fn entry_ref(&self, target: &str) -> Option<&FnProofFacts> {
        if target.contains("::") {
            let segments: Vec<&str> = target.split("::").collect();
            let id = crate::program::item_id(&segments);
            self.by_id.get(&id)
        } else if let Some(hex) = target.strip_prefix("0x") {
            if let Ok(id) = u64::from_str_radix(hex, 16) {
                return self.by_id.get(&id);
            }
            self.by_name.get(target)
        } else {
            self.by_name.get(target)
        }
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

    pub fn target_names(&self) -> Vec<String> {
        let mut names: Vec<String> = self.by_name.keys().cloned().collect();
        names.sort();
        names
    }

    pub fn lookup_by_name_substring(&self, llvm_fn_name: &str) -> Option<FnProofFacts> {
        // Match exact short name, or `crate::short#hash` -> `short`
        let base = llvm_fn_name.split('#').next().unwrap_or(llvm_fn_name);
        let short = base.rsplit("::").next().unwrap_or(base);
        if let Some(f) = self.by_name.get(short) {
            return Some(f.clone());
        }
        if let Some(f) = self.by_name.get(base) {
            return Some(f.clone());
        }
        for (k, v) in &self.by_name {
            if short == k || llvm_fn_name.contains(k.as_str()) {
                return Some(v.clone());
            }
        }
        None
    }

    /// Looks up proof facts for `function` and verifies that they carry a
    /// `mir_sha256` binding matching `function`'s actual decoded MIR digest.
    /// Returns `Err` if facts exist for this function without a binding or
    /// with a mismatched digest.
    pub fn lookup_for_function(
        &self,
        id: ItemId,
        full_path: &str,
        function: &crate::mir::Function,
    ) -> Result<Option<&FnProofFacts>, String> {
        let Some(facts) = self.lookup(id, full_path) else {
            return Ok(None);
        };
        let Some(expected) = facts.mir_sha256.as_deref() else {
            return Err(format!(
                "proof facts for `{full_path}` are not bound to a mir_sha256 digest"
            ));
        };
        let actual = Self::function_mir_sha256(function);
        if actual != expected {
            return Err(format!(
                "proof facts for `{full_path}` have mir_sha256 mismatch: expected {expected}, got {actual}"
            ));
        }
        Ok(Some(facts))
    }

    /// Verifies that every function in `program` that matches an installed
    /// proof-fact entry satisfies its `mir_sha256` binding.
    pub fn verify_program(&self, program: &crate::program::Program) -> Result<(), String> {
        if self.by_id.is_empty() && self.by_name.is_empty() {
            return Ok(());
        }
        for (&id, (full_path, function)) in &program.functions {
            let _ = self.lookup_for_function(id, full_path, function)?;
        }
        Ok(())
    }
}

fn merge_fn_facts(dst: &mut FnProofFacts, src: FnProofFacts) {
    if dst.mir_sha256.is_none() {
        dst.mir_sha256 = src.mir_sha256;
    }
    dst.no_overflow |= src.no_overflow;
    dst.unreachable_trap |= src.unreachable_trap;
    if src.ret_range.is_some() {
        dst.ret_range = src.ret_range;
    }
    dst.param_facts.extend(src.param_facts);
    if src.atomic_order.is_some() {
        dst.atomic_order = src.atomic_order;
    }
    if let Some(b) = src.loop_bound {
        dst.loop_bound = Some(dst.loop_bound.map_or(b, |a| a.min(b)));
    }
    dst.inbounds_proj |= src.inbounds_proj;
    for idx in src.param_noalias {
        if !dst.param_noalias.contains(&idx) {
            dst.param_noalias.push(idx);
        }
    }
    dst.sret_noalias |= src.sret_noalias;
}

fn is_valid_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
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

    fn sample_fn() -> crate::mir::Function {
        use crate::mir::*;
        Function {
            generics: Generics::default(),
            parameters: vec![Ty::Int(IntTy::I32)],
            result: Ty::Int(IntTy::I32),
            variables: vec![Ty::Int(IntTy::I32)],
            entry: Entry::Start,
            body: vec![
                Statement::Assign(
                    1,
                    Rvalue::Binary(
                        BinaryOp::Add(Mode::Wrapping),
                        Ty::Int(IntTy::I32),
                        Operand::Copy(0),
                        Operand::Constant(Ty::Int(IntTy::I32), 1),
                    ),
                ),
                Statement::Return(Operand::Copy(1)),
            ],
        }
    }

    fn flip_one_bit(hex: &str) -> String {
        let mut bytes = hex.as_bytes().to_vec();
        bytes[0] = match bytes[0] {
            b'0' => b'1',
            b'1' => b'0',
            b'2' => b'3',
            b'3' => b'2',
            b'4' => b'5',
            b'5' => b'4',
            b'6' => b'7',
            b'7' => b'6',
            b'8' => b'9',
            b'9' => b'8',
            b'a' => b'b',
            b'b' => b'a',
            b'c' => b'd',
            b'd' => b'c',
            b'e' => b'f',
            _ => b'e',
        };
        String::from_utf8(bytes).unwrap()
    }

    #[test]
    fn format2_requires_bind_and_verifies_mir_sha256() {
        let f = sample_fn();
        let digest = ProofFacts::function_mir_sha256(&f);
        assert_eq!(digest.len(), 64);

        let path = std::env::temp_dir().join(format!("danger-facts-v2-{}.pfacts", std::process::id()));

        // Missing bind line in format 2 must be rejected.
        std::fs::write(&path, "format 2\nno_overflow app::inc\n").unwrap();
        let mut facts = ProofFacts::default();
        let err = facts.read_file(path.to_str().unwrap()).unwrap_err();
        assert!(err.contains("not bound"), "{err}");
        assert!(facts.by_id.is_empty() && facts.by_name.is_empty());

        // Matching bind line in format 2 is accepted and verifies against `f`.
        std::fs::write(
            &path,
            format!(
                "format 2\n\
                 bind app::inc mir_sha256 {digest}\n\
                 no_overflow app::inc\n\
                 ret_range app::inc 1 100 s\n"
            ),
        )
        .unwrap();
        facts.read_file(path.to_str().unwrap()).unwrap();
        let id = crate::program::item_id(&["app", "inc"]);
        let verified = facts.lookup_for_function(id, "app::inc", &f).unwrap().unwrap();
        assert!(verified.no_overflow);
        assert_eq!(verified.mir_sha256.as_deref(), Some(digest.as_str()));

        // 1-bit flipped digest must be rejected when verifying against `f`.
        let flipped = flip_one_bit(&digest);
        std::fs::write(
            &path,
            format!(
                "format 2\n\
                 bind app::inc mir_sha256 {flipped}\n\
                 no_overflow app::inc\n"
            ),
        )
        .unwrap();
        let mut bad_facts = ProofFacts::default();
        bad_facts.read_file(path.to_str().unwrap()).unwrap();
        let err = bad_facts.lookup_for_function(id, "app::inc", &f).unwrap_err();
        assert!(err.contains("mir_sha256 mismatch"), "{err}");

        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn loop_bound_requires_bind_and_merges_min() {
        let f = sample_fn();
        let digest = ProofFacts::function_mir_sha256(&f);
        let path = std::env::temp_dir().join(format!("danger-loop-bound-{}.pfacts", std::process::id()));

        std::fs::write(
            &path,
            format!(
                "format 2\n\
                 bind app::inc mir_sha256 {digest}\n\
                 loop_bound app::inc 8\n"
            ),
        )
        .unwrap();
        let mut facts = ProofFacts::default();
        facts.read_file(path.to_str().unwrap()).unwrap();
        let id = crate::program::item_id(&["app", "inc"]);
        let verified = facts.lookup_for_function(id, "app::inc", &f).unwrap().unwrap();
        assert_eq!(verified.loop_bound, Some(8));

        // Out-of-range loop_bound (0 or >1024) must be rejected.
        std::fs::write(
            &path,
            format!(
                "format 2\n\
                 bind app::inc mir_sha256 {digest}\n\
                 loop_bound app::inc 0\n"
            ),
        )
        .unwrap();
        let mut bad = ProofFacts::default();
        assert!(bad.read_file(path.to_str().unwrap()).is_err());

        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn pointer_attributes_require_format2_bind() {
        let f = sample_fn();
        let digest = ProofFacts::function_mir_sha256(&f);
        let path = std::env::temp_dir().join(format!("danger-ptr-attr-{}.pfacts", std::process::id()));

        std::fs::write(
            &path,
            format!(
                "format 2\n\
                 bind app::proj mir_sha256 {digest}\n\
                 inbounds_proj app::proj\n\
                 param_noalias app::proj 0\n\
                 param_noalias app::proj 1\n\
                 sret_noalias app::proj\n"
            ),
        )
        .unwrap();
        let mut facts = ProofFacts::default();
        facts.read_file(path.to_str().unwrap()).unwrap();
        let id = crate::program::item_id(&["app", "proj"]);
        let verified = facts.lookup_for_function(id, "app::proj", &f).unwrap().unwrap();
        assert!(verified.inbounds_proj);
        assert_eq!(verified.param_noalias, vec![0, 1]);
        assert!(verified.sret_noalias);

        // Unbound format 1 must be refused.
        std::fs::write(&path, "format 1\ninbounds_proj app::proj\nparam_noalias app::proj 0\n").unwrap();
        let mut rejected = ProofFacts::default();
        assert!(rejected.read_file(path.to_str().unwrap()).is_err());
        assert!(rejected.by_id.is_empty() && rejected.by_name.is_empty());

        std::fs::remove_file(path).unwrap();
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
