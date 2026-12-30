//! Translation validation for the native, ahead-of-time library path.
//! Nothing is published until all three comparisons and AnTT succeed.
mod abi;
mod asm_tv;
#[cfg(test)]
mod atomic_case;
mod bundle;
mod certificate;
mod contract;
mod ir_tv;
mod mir_tv;
mod native_cert;
mod refine;
mod smt;
mod standalone;
mod sym;
pub(crate) use standalone::run as standalone;
#[cfg(test)]
mod test_tools;

use crate::{emit::Module, program::Program};
pub(crate) use bundle::{Bundle, Config, Verdict, replay};
use certificate::Certificates;
use contract::Contracts;

const MAX_BACKEDGES: u32 = 32;

/// Default to six workers on a machine with at least six available CPUs.
/// Keep either environment override independent of the other pool.
#[derive(Debug, PartialEq)]
struct Workers {
    solvers: usize,
    antt: usize,
}

impl Workers {
    fn for_host(cpus: usize, solvers: Option<usize>, antt: Option<usize>) -> Self {
        if cpus >= 6 && solvers.is_none() && antt.is_none() {
            return Self {
                solvers: 3,
                antt: 3,
            };
        }
        Self {
            solvers: solvers.unwrap_or(cpus.clamp(1, 4)),
            antt: antt.unwrap_or(2),
        }
    }

    fn read() -> Result<Self, String> {
        fn setting(key: &str) -> Result<Option<usize>, String> {
            std::env::var_os(key)
                .map(|s| {
                    s.to_str()
                        .and_then(|s| s.parse().ok())
                        .filter(|n| (1..=128).contains(n))
                        .ok_or_else(|| format!("{key} requires a worker count from 1 to 128"))
                })
                .transpose()
        }
        Ok(Self::for_host(
            std::thread::available_parallelism().map_or(1, usize::from),
            setting("DANGER_TV_JOBS")?,
            setting("DANGER_TV_ANTT_JOBS")?,
        ))
    }
}

#[test]
fn balance_six_workers_without_increasing_the_budget_or_overriding_limits() {
    let counts = |cpus, solvers, antt| {
        let w = Workers::for_host(cpus, solvers, antt);
        (w.solvers, w.antt)
    };
    for n in 1..=5 {
        assert_eq!(counts(n, None, None), (n.min(4), 2));
    }
    for n in [6, 8, 16, 256] {
        assert_eq!(counts(n, None, None), (3, 3));
        assert_eq!(counts(n, Some(1), None), (1, 2));
        assert_eq!(counts(n, None, Some(1)), (4, 1));
        assert_eq!(counts(n, Some(4), Some(2)), (4, 2));
    }
}

pub(crate) struct Validation {
    bundle: Bundle,
    contracts: Contracts,
    pub(crate) root: String,
}

impl Validation {
    pub(crate) fn prepare(
        bundle: Bundle,
        program: &mut Program,
        krate: &str,
        files: &[String],
        selected: &[String],
    ) -> Result<Self, String> {
        let contracts = Contracts::load(program, krate, files, selected)?;
        let root = contracts.root(program, krate)?;
        Ok(Self {
            bundle,
            contracts,
            root,
        })
    }
    pub(crate) fn lower(&mut self, module: &mut Module<'_>) {
        module.proof_facts = std::mem::take(&mut self.contracts.lowering);
    }
    pub(crate) fn verify(self, program: &Program, text: String) -> Result<(), String> {
        let abi = self.bundle.abi;
        let raw = abi.export(text, &self.contracts)?;
        let (opt, bytes, disassembly) = self.bundle.compile(&raw)?;
        let assembly = asm_tv::bind_object(&disassembly, &bytes, abi.target, abi.darwin)?;
        let code = refine::Code {
            abi,
            raw: &raw,
            optimized: &opt,
            assembly: &assembly,
        };
        let mut certificates = Certificates::new(&self.bundle, &raw, &opt, &bytes, &disassembly)?;
        let mut pending = Vec::new();
        for spec in self.contracts.specs.values() {
            let sample = self.bundle.replay_sample(spec)?;
            let goals = refine::obligations(program, &self.contracts, spec, &code, sample)
                .map_err(|e| format!("TV {}: {e}", spec.path))?;
            pending.push((spec, goals));
        }
        let proof = smt::discharge(&pending, |jobs| {
            for (spec, checker) in &pending {
                certificates.record(program, spec, checker)?;
            }
            certificates.check(jobs)
        })?;
        Certificates::publish(proof)
    }
}

/// Never let another option consume the verification flag as its operand.
/// Only inputs captured in the replay manifest are accepted for this path.
pub(crate) fn check_arguments(args: &[String]) -> Result<(), String> {
    let mut seen = std::collections::BTreeSet::new();
    let mut words = args.iter();
    while let Some(arg) = words.next() {
        if !arg.starts_with('-') {
            continue;
        }
        if !matches!(
            arg.as_str(),
            "--proof-facts" | "--references" | "--verify-codegen-fn"
        ) && !seen.insert(arg.as_str())
        {
            return Err(format!("pass {arg} only once for --verify-codegen"));
        }
        match arg.as_str() {
            "--verify-codegen" | "--lib" | "--hosted" => (),
            "--crate"
            | "--verified"
            | "--sha256"
            | "--references"
            | "--target"
            | "--target-triple"
            | "--target-datalayout"
            | "--machine"
            | "--verify-codegen-fn"
            | "--proof-facts"
            | "--output" => {
                if words
                    .next()
                    .is_none_or(|v| v.is_empty() || v.starts_with('-'))
                {
                    return Err(format!("{arg} requires a value for --verify-codegen"));
                }
            }
            _ => return Err(format!("unsupported --verify-codegen option {arg}")),
        }
    }
    if seen.contains("--verified") != seen.contains("--sha256")
        || (seen.contains("--verified")
            && ["--hosted", "--lib", "--crate"]
                .iter()
                .any(|k| seen.contains(*k)))
    {
        return Err(
            "TV requires --verified and --sha256 together without --crate, --hosted or --lib"
                .into(),
        );
    }
    Ok(())
}

#[test]
fn conflicting_or_untracked_options_never_disable_validation() {
    let check = |args: &str| {
        check_arguments(
            &args
                .split_whitespace()
                .map(String::from)
                .collect::<Vec<_>>(),
        )
    };
    check("--proof-facts a --verify-codegen --proof-facts b --output a.o x.rtm").unwrap();
    check("--verified program --sha256 hash --verify-codegen --references a --references b")
        .unwrap();
    for bad in [
        "--verified program --sha256 hash --verify-codegen --hosted",
        "--verified program --sha256 hash --verify-codegen --crate other",
        "--sha256 hash --verify-codegen",
        "--proof-facts --verify-codegen",
        "--output --verify-codegen",
        "--verify-codegen --output first.o --output second.o",
        "--verify-codegen --shard-cache cache",
        "--verify-codegen --shard-copies",
        "--verify-codegen --shards 64",
        "--verify-codegen --target x86_64 --target aarch64",
        "--verify-codegen --verified proof",
        "--verify-codegen --target-cpu host",
        "--verify-codegen --verify-codegen",
    ] {
        assert!(check(bad).is_err(), "{bad}");
    }
}
