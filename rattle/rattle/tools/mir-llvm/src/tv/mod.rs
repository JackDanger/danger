//! Translation validation for the native, ahead-of-time library path.
//! Nothing is published until all three comparisons and AnTT succeed.
mod abi;
mod asm_tv;
#[cfg(test)]
mod atomic_case;
mod bundle;
mod cache;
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
pub(crate) use cache::{BuildFlags, CacheMode};
use cache::{CacheLookup, CacheStats, CachedFunctionProof};
use certificate::{AnTTTool, Certificates};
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
        // Always resolve the AnTT checker and compute its content-addressed
        // identity before consulting any cache, so missing/relocated checkers
        // or modified AnTT libraries are never bypassed.
        let antt_tool = AnTTTool::resolve()?;
        let cache_dir = self.bundle.cache_dir();
        let antt_identity = if cache_dir.is_some() {
            Some(antt_tool.identity_sha256()?)
        } else {
            None
        };
        let trace = std::env::var_os("DANGER_TV_TRACE").is_some();

        enum Work {
            Cached(CachedFunctionProof),
            Fresh {
                cache_key: Option<String>,
                checker: smt::Checker,
            },
        }

        let mut items = Vec::new();
        let mut stats = CacheStats {
            enabled: cache_dir.is_some(),
            ..CacheStats::default()
        };

        for spec in self.contracts.specs.values() {
            let sample = self.bundle.replay_sample(spec)?;
            let mut hit = None;
            let mut computed_key = None;
            if let (Some(dir), Some(identity), Some(flags)) =
                (&cache_dir, &antt_identity, &self.bundle.build_flags)
            {
                let key = cache::function_key(
                    program,
                    &self.contracts,
                    spec,
                    flags,
                    &raw,
                    &opt,
                    &assembly,
                    identity,
                )?;
                match cache::load(dir, &key) {
                    CacheLookup::Hit(entry)
                        if sample.as_ref().is_none_or(|s| s == &entry.sample) =>
                    {
                        if trace {
                            eprintln!("tv cache hit {} ({})", spec.path, &key[..12]);
                        }
                        stats.hits += 1;
                        stats.cached_queries += entry.obligations.len();
                        hit = Some(entry);
                    }
                    CacheLookup::Hit(_) => {
                        if trace {
                            eprintln!(
                                "tv cache miss {} ({}: recorded sample differs)",
                                spec.path,
                                &key[..12]
                            );
                        }
                    }
                    CacheLookup::Miss => {
                        if trace {
                            eprintln!("tv cache miss {} ({})", spec.path, &key[..12]);
                        }
                    }
                    CacheLookup::Corrupt(reason) => {
                        if trace {
                            eprintln!(
                                "tv cache corrupt {} ({}: {reason})",
                                spec.path,
                                &key[..12]
                            );
                        }
                    }
                }
                computed_key = Some(key);
            }
            if let Some(entry) = hit {
                items.push((spec, Work::Cached(entry)));
            } else {
                let goals = refine::obligations(program, &self.contracts, spec, &code, sample)
                    .map_err(|e| format!("TV {}: {e}", spec.path))?;
                stats.misses += 1;
                stats.rechecked_queries += goals.obligations().len();
                items.push((
                    spec,
                    Work::Fresh {
                        cache_key: computed_key,
                        checker: goals,
                    },
                ));
            }
        }

        let mut certificates = Certificates::new(&self.bundle, &raw, &opt, &bytes, &disassembly)?;
        let fresh_batches: Vec<_> = items
            .iter()
            .filter_map(|(spec, work)| match work {
                Work::Fresh { checker, .. } => Some((*spec, checker)),
                Work::Cached(_) => None,
            })
            .collect();

        let proof = if fresh_batches.is_empty() {
            smt::discharge_cached(|| {
                for (spec, work) in &items {
                    if let Work::Cached(entry) = work {
                        certificates.record_cached(program, spec, entry)?;
                    }
                }
                certificates.check_with_tool(&antt_tool, 1)
            })?
        } else {
            smt::discharge_refs(&fresh_batches, |jobs| {
                for (spec, work) in &items {
                    match work {
                        Work::Cached(entry) => certificates.record_cached(program, spec, entry)?,
                        Work::Fresh { checker, .. } => certificates.record(program, spec, checker)?,
                    }
                }
                certificates.check_with_tool(&antt_tool, jobs)
            })?
        };

        // Atomically persist newly verified functions only after BOTH Z3 and
        // AnTT have succeeded for the entire batch.
        if let Some(dir) = &cache_dir {
            for (_, work) in &items {
                if let Work::Fresh {
                    cache_key: Some(key),
                    checker,
                } = work
                {
                    let entry = CachedFunctionProof::from_checker(key.clone(), checker)?;
                    cache::store(dir, &entry)?;
                }
            }
        }

        Certificates::publish(proof, stats)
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
            "--verify-codegen" | "--lib" | "--hosted" | "--no-cache" => (),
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
            | "--cache-dir"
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
    if seen.contains("--cache-dir") && seen.contains("--no-cache") {
        return Err("pass at most one of --cache-dir or --no-cache".into());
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
    check("--verify-codegen --cache-dir /tmp/tv-cache --output a.o x.rtm").unwrap();
    check("--verify-codegen --no-cache --output a.o x.rtm").unwrap();
    for bad in [
        "--verified program --sha256 hash --verify-codegen --hosted",
        "--verified program --sha256 hash --verify-codegen --crate other",
        "--sha256 hash --verify-codegen",
        "--proof-facts --verify-codegen",
        "--output --verify-codegen",
        "--verify-codegen --output first.o --output second.o",
        "--verify-codegen --cache-dir",
        "--verify-codegen --cache-dir --output a.o",
        "--verify-codegen --cache-dir a --cache-dir b --output a.o",
        "--verify-codegen --cache-dir a --no-cache --output a.o",
        "--verify-codegen --no-cache --no-cache --output a.o",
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
