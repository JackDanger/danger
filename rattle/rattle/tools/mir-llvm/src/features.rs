// Modified by Jack Danger for Danger, 2026.
use crate::fx::FxHashMap;
use crate::mir::ItemId;
use crate::target::Target;
use std::collections::BTreeSet;

#[derive(Debug)]
pub struct Features {
    target: Target,
    cpu: Option<String>,
    own: FxHashMap<ItemId, BTreeSet<String>>,
    baseline: BTreeSet<String>,
    global: Vec<String>,
    sets: Vec<BTreeSet<String>>,
}

impl Features {
    pub fn plain(target: Target) -> Features {
        let baseline = closure(target, &cpu_features(target, None).iter().map(|f| f.to_string()).collect());
        Features { target, cpu: None, own: FxHashMap::default(), baseline, global: Vec::new(), sets: vec![BTreeSet::new()] }
    }

    pub fn new(target: Target, cpu: Option<&str>, global: &[String]) -> Result<Features, String> {
        let valid = |word: &str| !word.is_empty() && word.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'+'));
        if cpu.is_some_and(|name| !valid(name)) {
            return Err("invalid target CPU name".into());
        }
        let mut baseline: BTreeSet<String> = cpu_features(target, cpu).iter().map(|f| f.to_string()).collect();
        let mut kept = Vec::new();
        for flag in global {
            let (sign, name) = flag.split_at(flag.find(|c: char| c != '+' && c != '-').unwrap_or(flag.len()));
            if !valid(name) || !matches!(sign, "+" | "-") {
                return Err(format!("a target feature is +NAME or -NAME: {flag}"));
            }
            if sign == "+" {
                baseline.insert(name.to_string());
            } else {
                baseline.remove(name);
            }
            kept.push(flag.clone());
        }
        let baseline = closure(target, &baseline);
        Ok(Features { target, cpu: cpu.map(str::to_string), own: FxHashMap::default(), baseline, global: kept, sets: vec![BTreeSet::new()] })
    }

    pub fn read(&mut self, paths: &[String]) -> Result<(), String> {
        for path in paths {
            let beside = format!("{path}.features");
            if std::path::Path::new(&beside).exists() {
                self.read_file(&beside)?;
            }
        }
        Ok(())
    }

    pub fn read_file(&mut self, path: &str) -> Result<(), String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        self.add(path, &text)
    }

    pub(crate) fn add(&mut self, path: &str, text: &str) -> Result<(), String> {
        for line in text.lines().filter(|line| !line.trim().is_empty()) {
            let mut words = line.split_whitespace();
            let (Some("features"), Some(id), Some(names), None) = (words.next(), words.next(), words.next(), words.next()) else {
                return Err(format!("{path}: not `features ID NAMES`: {line}"));
            };
            let id = u64::from_str_radix(id.trim_start_matches("0x"), 16).map_err(|_| format!("{path}: not an id: {line}"))?;
            let mut set = BTreeSet::new();
            for name in names.split(',') {
                let Some(llvm) = llvm_names(self.target, name) else {
                    if other_targets(self.target).iter().any(|&other| llvm_names(other, name).is_some()) {
                        continue;
                    }
                    return Err(format!("{path}: no {} feature {name}", self.target.triple()));
                };
                set.extend(llvm.iter().map(|feature| feature.to_string()));
            }
            if self.own.insert(id, set).is_some() {
                return Err(format!("{path}: {id:#x} has two lines"));
            }
        }
        Ok(())
    }

    pub fn own(&self, id: ItemId) -> Option<&BTreeSet<String>> {
        self.own.get(&id)
    }

    pub fn intern(&mut self, set: BTreeSet<String>) -> u32 {
        if let Some(index) = self.sets.iter().position(|known| *known == set) {
            return index as u32;
        }
        self.sets.push(set);
        (self.sets.len() - 1) as u32
    }

    pub fn joined(&mut self, set: u32, id: ItemId) -> u32 {
        let Some(own) = self.own.get(&id) else { return set };
        let mut union = self.sets[set as usize].clone();
        union.extend(own.iter().cloned());
        self.intern(union)
    }

    pub fn has(&self, set: u32, feature: &str) -> bool {
        if self.baseline.contains(feature) {
            return true;
        }
        let set = &self.sets[set as usize];
        !set.is_empty() && closure(self.target, set).contains(feature)
    }

    pub fn has_all(&self, set: u32, needs: &[&str]) -> bool {
        needs.iter().all(|need| self.has(set, need))
    }

    pub fn attribute(&self, set: u32) -> Option<String> {
        let set = &self.sets[set as usize];
        if set.is_empty() {
            return None;
        }
        let mut flags = self.global.clone();
        flags.extend(set.iter().map(|feature| format!("+{feature}")));
        Some(format!("\"target-features\"=\"{}\"", flags.join(",")))
    }

    pub fn base_attributes(&self) -> String {
        let mut out = String::new();
        // The driver resolves native locally. Architecture names used by
        // clang -march are not LLVM processor names on ARM or RISC-V.
        if let Some(cpu) = self.cpu.as_deref().filter(|cpu| {
            *cpu != "native" && !cpu.contains('+') && !matches!((self.target, *cpu),
                (Target::Aarch64, arch) if arch.starts_with("armv"))
                && !matches!((self.target, *cpu), (Target::Riscv64, arch) if arch.starts_with("rv64"))
        }) {
            out.push_str(&format!(" \"target-cpu\"=\"{cpu}\""));
        }
        if !self.global.is_empty() {
            out.push_str(&format!(" \"target-features\"=\"{}\"", self.global.join(",")));
        }
        out
    }

    pub fn needs_attribute(&self, needs: &[&str]) -> String {
        let mut flags = self.global.clone();
        flags.extend(needs.iter().map(|feature| format!("+{feature}")));
        format!("\"target-features\"=\"{}\"", flags.join(","))
    }
}

/// The architectures whose `#[target_feature]` names a cross build also meets: a crate gives a
/// function for each, and the one for another architecture is never called on this one.
fn other_targets(target: Target) -> &'static [Target] {
    match target {
        Target::X86_64 => &[Target::Aarch64],
        Target::Aarch64 => &[Target::X86_64],
        Target::Riscv64 => &[Target::X86_64, Target::Aarch64],
    }
}

pub fn llvm_names(target: Target, rust: &str) -> Option<&'static [&'static str]> {
    let names: &'static [&'static str] = match (target, rust) {
        (Target::X86_64, "pclmulqdq") => &["pclmul"],
        (Target::X86_64, "rdrand") => &["rdrnd"],
        (Target::X86_64, "bmi1") => &["bmi"],
        (Target::X86_64, "cmpxchg16b") => &["cx16"],
        (Target::X86_64, "lahfsahf") => &["sahf"],
        (Target::X86_64, "abm") => &["lzcnt", "popcnt"],
        (Target::X86_64, "avx512f") => &["avx512f", "evex512"],
        (Target::X86_64, name) => X86_NAMES.iter().find(|known| **known == name).map(std::slice::from_ref)?,
        (Target::Aarch64, "fp16") => &["fullfp16"],
        (Target::Aarch64, "rcpc2") => &["rcpc-immo"],
        (Target::Aarch64, "dpb") => &["ccpp"],
        (Target::Aarch64, "dpb2") => &["ccdp"],
        (Target::Aarch64, "frintts") => &["fptoint"],
        (Target::Aarch64, "fcma") => &["complxnum"],
        (Target::Aarch64, "pmuv3") => &["perfmon"],
        (Target::Aarch64, "paca" | "pacg") => &["pauth"],
        (Target::Aarch64, "aes") => &["aes", "neon"],
        (Target::Aarch64, "sha2") => &["sha2", "neon"],
        // The front end takes the names of the other two only.
        (Target::Riscv64, _) => return None,
        (Target::Aarch64, name) => AARCH64_NAMES.iter().find(|known| **known == name).map(std::slice::from_ref)?,
    };
    Some(names)
}

const X86_NAMES: &[&str] = &[
    "fxsr", "sse", "sse2", "sse3", "ssse3", "sse4.1", "sse4.2", "sse4a", "aes", "sha", "popcnt", "lzcnt", "tbm", "bmi2", "adx",
    "movbe", "xsave", "xsaveopt", "xsavec", "xsaves", "rdseed", "avx", "avx2", "fma", "f16c", "vaes", "vpclmulqdq", "gfni",
    "avx512f", "avx512cd", "avx512dq", "avx512bw", "avx512vl", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vnni",
    "avx512bitalg", "avx512vpopcntdq", "avx512bf16", "avx512fp16", "avxvnni", "sha512", "sm3", "sm4",
];

const AARCH64_NAMES: &[&str] = &[
    "neon", "crc", "lse", "lse2", "rdm", "rcpc", "rcpc3", "dotprod", "sha3", "sm4", "fhm", "flagm", "ssbs", "sb", "bti", "mte",
    "sve", "sve2", "sve2-aes", "sve2-sm4", "sve2-sha3", "sve2-bitperm", "i8mm", "bf16", "f32mm", "f64mm", "jsconv", "fp",
];

fn implied(target: Target, feature: &str) -> &'static [&'static str] {
    match (target, feature) {
        (Target::X86_64, "avx512f") => &["avx2", "fma", "f16c", "evex512"],
        (Target::X86_64, "avx512cd" | "avx512dq" | "avx512bw" | "avx512vl" | "avx512ifma" | "avx512vbmi" | "avx512vnni") => &["avx512f"],
        (Target::X86_64, "avx512vbmi2" | "avx512bitalg" | "avx512vpopcntdq" | "avx512bf16" | "avx512fp16") => &["avx512bw"],
        (Target::X86_64, "avx2" | "fma" | "f16c" | "avxvnni") => &["avx"],
        (Target::X86_64, "vaes") => &["aes", "avx"],
        (Target::X86_64, "vpclmulqdq") => &["pclmul", "avx"],
        (Target::X86_64, "avx") => &["sse4.2", "xsave"],
        (Target::X86_64, "sse4.2") => &["sse4.1"],
        (Target::X86_64, "sse4.1") => &["ssse3"],
        (Target::X86_64, "ssse3" | "sse4a") => &["sse3"],
        (Target::X86_64, "sse3" | "pclmul" | "aes" | "sha" | "gfni") => &["sse2"],
        (Target::X86_64, "sse2") => &["sse"],
        (Target::X86_64, "xsaveopt" | "xsavec" | "xsaves") => &["xsave"],
        (Target::Aarch64, "aes" | "sha2" | "sha3" | "sm4" | "rdm" | "dotprod" | "i8mm" | "bf16" | "fhm" | "sve") => &["neon"],
        (Target::Aarch64, "sve2") => &["sve"],
        (Target::Aarch64, "neon") => &["fp-armv8"],
        _ => &[],
    }
}

fn closure(target: Target, set: &BTreeSet<String>) -> BTreeSet<String> {
    let mut all = set.clone();
    let mut pending: Vec<String> = set.iter().cloned().collect();
    while let Some(feature) = pending.pop() {
        for next in implied(target, &feature) {
            if all.insert(next.to_string()) {
                pending.push(next.to_string());
            }
        }
    }
    all
}

fn cpu_features(target: Target, cpu: Option<&str>) -> &'static [&'static str] {
    const V1: &[&str] = &["fxsr", "sse", "sse2"];
    const V2: &[&str] = &["fxsr", "sse", "sse2", "sse3", "ssse3", "sse4.1", "sse4.2", "popcnt", "cx16", "sahf"];
    const V3: &[&str] = &[
        "fxsr", "sse", "sse2", "sse3", "ssse3", "sse4.1", "sse4.2", "popcnt", "cx16", "sahf", "avx", "avx2", "bmi", "bmi2", "f16c",
        "fma", "lzcnt", "movbe", "xsave",
    ];
    const V3_CLMUL: &[&str] = &[
        "fxsr", "sse", "sse2", "sse3", "ssse3", "sse4.1", "sse4.2", "popcnt", "cx16", "sahf", "avx", "avx2", "bmi", "bmi2", "f16c",
        "fma", "lzcnt", "movbe", "xsave", "pclmul", "aes",
    ];
    const V4: &[&str] = &[
        "fxsr", "sse", "sse2", "sse3", "ssse3", "sse4.1", "sse4.2", "popcnt", "cx16", "sahf", "avx", "avx2", "bmi", "bmi2", "f16c",
        "fma", "lzcnt", "movbe", "xsave", "evex512", "avx512f", "avx512bw", "avx512cd", "avx512dq", "avx512vl",
    ];
    const ARMV8: &[&str] = &["neon", "fp-armv8"];
    const SERVER_ARM: &[&str] = &["neon", "fp-armv8", "aes", "sha2", "crc", "lse", "rcpc", "dotprod", "rdm"];
    match (target, cpu.unwrap_or("")) {
        (Target::X86_64, "x86-64-v2") => V2,
        (Target::X86_64, "x86-64-v3") => V3,
        (Target::X86_64, "x86-64-v4" | "znver4" | "znver5" | "sapphirerapids" | "emeraldrapids" | "graniterapids") => V4,
        (Target::X86_64, "haswell" | "broadwell" | "skylake" | "alderlake" | "raptorlake" | "meteorlake" | "znver1" | "znver2" | "znver3") => V3_CLMUL,
        (Target::X86_64, _) => V1,
        (Target::Aarch64, "neoverse-n1" | "neoverse-n2" | "neoverse-v1" | "neoverse-v2" | "neoverse-v3" | "apple-m1" | "apple-m2" | "apple-m3" | "apple-m4" | "apple-m5") => SERVER_ARM,
        (Target::Aarch64, _) => ARMV8,
        (Target::Riscv64, _) => &["a", "c", "d", "f", "m", "zicsr", "zifencei"],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn features(text: &str) -> Result<Features, String> {
        let mut features = Features::new(Target::X86_64, Some("x86-64-v3"), &[])?;
        features.add("test.features", text)?;
        Ok(features)
    }

    #[test]
    fn reads_rust_names_as_llvm_names() {
        let mut features = features("features 0x1f pclmulqdq,sse4.1\nfeatures 0x2 avx2\n").unwrap();
        let set = features.joined(0, 0x1f);
        assert_eq!(features.attribute(set).unwrap(), "\"target-features\"=\"+pclmul,+sse4.1\"");
        assert!(features.has(set, "pclmul"));
        assert!(features.has(set, "sse2"));
        assert!(!features.has(0, "pclmul"));
        assert!(features.has(0, "avx2"));
        assert_eq!(features.joined(0, 0x3), 0);
    }

    #[test]
    fn refuses_unknown_names_and_lines() {
        assert!(features("features 0x1 warp9\n").is_err());
        assert!(features("feature 0x1 sse2\n").is_err());
        assert!(features("features 0x1 sse2\nfeatures 0x1 avx\n").is_err());
    }

    #[test]
    fn ignores_the_other_architectures_names() {
        let mut features = features("features 0x1 neon,crc\nfeatures 0x2 pclmulqdq,neon\n").unwrap();
        assert_eq!(features.own(0x1).map(|set| set.len()), Some(0));
        let set = features.joined(0, 0x2);
        assert!(features.has(set, "pclmul"));
        assert!(!features.has(set, "neon"));
        let mut arm = Features::new(Target::Aarch64, None, &[]).unwrap();
        arm.add("arm.features", "features 0x3 ssse3,pclmulqdq,crc\n").unwrap();
        assert_eq!(arm.own(0x3).map(|set| set.iter().cloned().collect::<Vec<_>>()), Some(vec!["crc".to_string()]));
    }

    #[test]
    fn plain_x86_64_has_only_sse2() {
        let features = Features::new(Target::X86_64, None, &["+ssse3".to_string()]).unwrap();
        assert!(features.has(0, "ssse3"));
        assert!(features.has(0, "sse3"));
        assert!(!features.has(0, "sse4.1"));
        let features = Features::new(Target::X86_64, Some("x86-64-v3"), &["-avx2".to_string()]).unwrap();
        assert!(!features.has(0, "avx2"));
        assert!(Features::new(Target::X86_64, None, &["avx".to_string()]).is_err());
    }

    #[test]
    fn architecture_flags_do_not_become_processor_names() {
        for (target, cpu) in [(Target::Aarch64, "armv8-a"), (Target::Riscv64, "rv64gc"), (Target::X86_64, "native")] {
            assert!(Features::new(target, Some(cpu), &[]).unwrap().base_attributes().is_empty());
        }
        assert!(Features::new(Target::X86_64, Some("zen\""), &[]).is_err());
        assert!(Features::new(Target::Aarch64, Some("apple-m1"), &[]).unwrap().base_attributes().contains("apple-m1"));
    }

    #[test]
    fn a_global_flag_leads_every_attribute() {
        let mut features = Features::new(Target::Aarch64, None, &["+rcpc".to_string()]).unwrap();
        features.add("test.features", "features 0x5 aes\n").unwrap();
        let set = features.joined(0, 0x5);
        assert_eq!(features.attribute(set).unwrap(), "\"target-features\"=\"+rcpc,+aes,+neon\"");
        assert!(features.has(set, "neon"));
        assert!(!features.has(0, "aes"));
    }
}
