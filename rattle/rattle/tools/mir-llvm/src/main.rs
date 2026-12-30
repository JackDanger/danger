// Modified by Jack Danger for Danger, 2026.
mod decode;
mod emit;
mod encode;
mod features;
mod foreign;
mod hints;
mod layout;
#[allow(dead_code)]
mod mir;
mod ops_test;
mod program;
mod proofs;
mod sections;
mod sha256;
mod shard;
mod system_calls;
mod target;
mod terms;
mod tv;
mod unwind;
mod weak;

use mir::ItemId;
use program::{Program, item_id};
use target::Target;

const USAGE: &str = "usage:
  mir-llvm emit --crate NAME [--target x86_64|aarch64|riscv64] [--no-alias-attributes] [--unwind]
                [--no-inline-hints] [--machine acquire-release|weak] [--target-cpu NAME]
                [--target-feature +NAME,-NAME..] [--hosted [--shims FILE]] --output FILE.ll MIR...
      write an LLVM module for the program whose main is NAME::main, from every crate's MIR;
      --no-alias-attributes leaves noalias and readonly off reference parameters. Each MIR's
      MIR.inline, which `rattle mir` writes, gives its functions rustc's inline and cold
      attributes; --no-inline-hints is for MIR from a compiler that writes none. --unwind is for
      MIR from `rattle mir --panic unwind`: a panic unwinds, and each MIR's facts, MIR.unwind, say
      where it aborts instead. Every atomic keeps MIR's acquire, release and seq_cst, a Rust
      `Relaxed` one included, since Rattle's machine has no relaxed mode. --machine weak is for a
      build whose semantics include `Weak`, Rattle's machine with a relaxed mode: in each function
      of Weak's core_relaxing_ids the access is relaxed, so a store is a plain monotonic one (`str`
      on AArch64), and each of core's four fence functions takes LLVM's fence of its ordering first.
      Each MIR's MIR.features, which `rattle mir` writes when a function has #[target_feature],
      gives that function LLVM's target-features; --target-cpu and --target-feature name what
      clang's -march and -target-feature give the whole program, so that every such function keeps
      them and a vector operation uses an instruction only where the function's features have it
      --hosted is for a program that libc starts and links with foreign code, with runtime/hosted.c
      in place of runtime/runtime.c: exit_group becomes libc's exit, and a call of an extern \"Rust\"
      or extern \"C\" import calls its symbol in the C convention, a slice as its start and length and
      an opaque Rust value as its Box. An extern \"Rust\" import's symbol is its rattle_shim_ function,
      which `rattle shims` writes; with --shims FILE it is the one FILE defines for the import's path,
      and the emit fails if the MIR names another
  mir-llvm emit --verified PROGRAM --sha256 HEX [--references FILE]... [--features FILE]... [--hints FILE]...
                [--target ..] [--target-cpu NAME] [--target-feature ..] [--no-alias-attributes]
                [--machine acquire-release|weak] --output FILE.ll
      the same, from the whole program that `rattle verdict --mir` verified, and from nothing else;
      it refuses the file unless its SHA-256 is HEX and the checksum the verdict wrote at its end
      holds. The `.references` files, which `rattle mir` writes for each crate, give reference
      parameters their alias attributes, its `.features` files their target features, and
      --hints accepts `.inline` files for inline and cold attributes unless --no-inline-hints
      is set. --machine weak lowers core's relaxed stores to monotonic (`str` on AArch64) when
      the verdict's provenance records `machine=weak`
  mir-llvm dump FILTER MIR...
      print the functions and declarations whose names contain FILTER
  mir-llvm ops-test --crate NAME --template MIR --output FILE.rtm
      write a crate whose main runs the MIR operations that no source program reaches, writing each
      result's bytes to stdout; the template is any program's MIR, whose header and versions it keeps
  mir-llvm erase UNWIND_MIR ABORT_MIR
      take each function of a crate's `rattle mir --panic unwind` MIR, erase its checks after calls,
      with their tails and the variables only they read, and compare its encoding with the same
      function in the crate's abort MIR; it fails if any differs. Functions that only the unwind
      MIR has, such as core::panicking::unwind's, are counted apart
  mir-llvm roundtrip MIR...
      decode and encode every function again, and count those whose bytes differ";

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let outcome = match arguments.first().map(String::as_str) {
        Some("emit") => emit_command(&arguments[1..]),
        Some("verify-codegen") => verify_codegen_command(&arguments[1..]),
        Some("dump") if arguments.len() >= 2 => dump_command(&arguments[1], &arguments[2..]),
        Some("erase") if arguments.len() == 3 => erase_command(&arguments[1], &arguments[2]),
        Some("roundtrip") => roundtrip_command(&arguments[1..]),
        Some("ops-test") => ops_test_command(&arguments[1..]),
        _ => Err(USAGE.to_string()),
    };
    if let Err(error) = outcome {
        eprintln!("{error}");
        std::process::exit(1);
    }
}

fn emit_command(arguments: &[String]) -> Result<(), String> {
    let mut crate_name = None;
    let mut verdict = None;
    let mut sha256 = None;
    let mut references = Vec::new();
    let mut feature_files = Vec::new();
    let mut hint_files = Vec::new();
    let mut proof_fact_files = Vec::new();
    let mut verify_codegen = false;
    let mut verify_codegen_fns = Vec::new();
    let mut target_cpu = None;
    let mut target_features = Vec::new();
    let mut target_triple = None;
    let mut target_datalayout = None;
    let mut output = None;
    let mut shard_dir = None;
    let mut shards: usize = 64;
    let mut shard_cache = None;
    let mut cache_salt = String::new();
    let mut target = Target::X86_64;
    let mut alias_attributes = true;
    let mut unwinds = false;
    let mut inline_hints = true;
    let mut machine = emit::Machine::AcquireRelease;
    let mut hosted = false;
    let mut library = false;
    let mut shims = None;
    let mut inputs = Vec::new();
    let mut words = arguments.iter();
    while let Some(word) = words.next() {
        match word.as_str() {
            "--crate" => crate_name = words.next().cloned(),
            "--verified" => verdict = words.next().cloned(),
            "--sha256" => sha256 = words.next().map(|hex| hex.to_ascii_lowercase()),
            "--references" => references.push(words.next().ok_or(USAGE)?.clone()),
            "--features" => feature_files.push(words.next().ok_or(USAGE)?.clone()),
            "--hints" => hint_files.push(words.next().ok_or(USAGE)?.clone()),
            "--proof-facts" => proof_fact_files.push(words.next().ok_or(USAGE)?.clone()),
            "--verify-codegen" => verify_codegen = true,
            "--verify-codegen-fn" => verify_codegen_fns.push(words.next().ok_or(USAGE)?.clone()),
            "--target-cpu" => target_cpu = Some(words.next().ok_or(USAGE)?.clone()),
            "--target-triple" => target_triple = Some(words.next().ok_or(USAGE)?.clone()),
            "--target-datalayout" => target_datalayout = Some(words.next().ok_or(USAGE)?.clone()),
            "--target-feature" => {
                let flags = words.next().ok_or(USAGE)?;
                target_features.extend(flags.split(',').filter(|flag| !flag.is_empty()).map(str::to_string));
            }
            "--output" => output = words.next().cloned(),
            "--shard-dir" => shard_dir = words.next().cloned(),
            "--shard-cache" => shard_cache = words.next().cloned(),
            "--cache-salt" => cache_salt = words.next().ok_or(USAGE)?.clone(),
            "--shards" => {
                let n = words.next().ok_or(USAGE)?;
                shards = n.parse().map_err(|_| format!("invalid --shards {n}\n{USAGE}"))?;
                if shards == 0 {
                    return Err(format!("--shards must be at least 1\n{USAGE}"));
                }
            }
            "--no-alias-attributes" => alias_attributes = false,
            "--unwind" => unwinds = true,
            "--hosted" => hosted = true,
            "--lib" => library = true,
            "--shims" => shims = Some(words.next().ok_or(USAGE)?.clone()),
            "--no-inline-hints" => inline_hints = false,
            "--machine" => {
                machine = match words.next().map(String::as_str) {
                    Some("acquire-release") => emit::Machine::AcquireRelease,
                    Some("weak") => emit::Machine::Weak,
                    other => return Err(format!("no machine {}\n{USAGE}", other.unwrap_or("given"))),
                };
            }
            "--target" => {
                let name = words.next().ok_or(USAGE)?;
                target = Target::parse(name).ok_or_else(|| format!("no target {name}"))?;
            }
            _ => inputs.push(word.clone()),
        }
    }
    if output.is_none() && shard_dir.is_none() {
        return Err(USAGE.to_string());
    }
    let verified = verdict.is_some();
    if shims.is_some() && !hosted {
        return Err(format!("--shims goes with --hosted\n{USAGE}"));
    }
    if hosted && (verified || unwinds) {
        return Err(format!("--hosted takes neither --verified nor --unwind: no verdict covers foreign code here, and hosted.c has no unwinder\n{USAGE}"));
    }
    if library && verified {
        return Err(format!("--lib cannot be combined with --verified\n{USAGE}"));
    }
    let lib_crate = if library {
        crate_name.clone()
    } else {
        None
    };
    let (program, main) = match verdict {
        Some(path) => {
            if crate_name.is_some() || !inputs.is_empty() {
                return Err(format!("--verified takes the whole program from {path}, so no --crate or MIR\n{USAGE}"));
            }
            let sha256 = sha256.ok_or_else(|| format!("--verified needs the --sha256 that the verdict's file had\n{USAGE}"))?;
            verified_program(&path, &sha256, &references)?
        }
        None => {
            if sha256.is_some() || !references.is_empty() || !feature_files.is_empty() || !hint_files.is_empty() {
                return Err(format!("--sha256, --references, --features and --hints go with --verified\n{USAGE}"));
            }
            let crate_name = crate_name.ok_or(USAGE)?;
            let main = item_id(&[&crate_name, "main"]);
            (Program::load(&inputs)?, main)
        }
    };
    if lib_crate.is_none() && !program.functions.contains_key(&main) {
        return Err(format!("no main, {main:#x}, in the MIR"));
    }
    let mut module = emit::Module::new(&program, target);
    module.alias_attributes = alias_attributes;
    module.machine = machine;
    module.target_triple = target_triple;
    module.target_datalayout = target_datalayout;
    module.features = features::Features::new(target, target_cpu.as_deref(), &target_features)?;
    if verified {
        for path in &feature_files {
            module.features.read_file(path)?;
        }
    } else {
        module.features.read(&inputs)?;
        module.sections.read(&inputs)?;
    }
    if hosted {
        let shims = shims.as_deref().map(foreign::Shims::read).transpose()?;
        module.foreign = Some(foreign::Foreign::new(&program, shims.as_ref())?);
    }
    if inline_hints {
        if verified {
            for path in &hint_files {
                module.hints.read_file(path)?;
            }
        } else {
            module.hints = hints::Hints::read(&inputs)?;
        }
    }
    for path in &proof_fact_files {
        module.proof_facts.read_file(path)?;
    }
    module.proof_facts.verify_program(&program)?;
    if unwinds {
        if verified {
            return Err(format!("--unwind takes MIR from `rattle mir --panic unwind`, not a verdict\n{USAGE}"));
        }
        module.unwind = Some(unwind::Facts::read(&inputs)?);
    }
    if let Some(dir) = shard_dir.as_deref() {
        let dir = std::path::Path::new(dir);
        let cache = shard_cache.as_deref().map(|c| shard::ShardCache {
            dir: std::path::Path::new(c),
            salt: &cache_salt,
        });
        match lib_crate.as_deref() {
            Some(name) => module.emit_library_sharded(name, dir, shards, cache.as_ref())?,
            None => module.emit_program_sharded(main, dir, shards, cache.as_ref())?,
        }
    } else {
        let output = output.unwrap();
        let text = match lib_crate.as_deref() {
            Some(name) => module.emit_library(name)?,
            None => module.emit_program(main)?,
        };
        std::fs::write(&output, text).map_err(|e| format!("{output}: {e}"))?;
        if verify_codegen {
            let cert = tv::verify_codegen_file(
                std::path::Path::new(&output),
                target,
                &module.proof_facts,
                &verify_codegen_fns,
            )?;
            eprintln!(
                "mir-llvm: verify-codegen OK ({} function(s) proved in Z3, digest={})",
                cert.functions.len(),
                &cert.overall_digest[..16],
            );
        }
    }
    if !module.intrinsic_fallbacks.is_empty() {
        let sites: Vec<String> = module
            .intrinsic_fallbacks
            .iter()
            .map(|fb| {
                let needs: Vec<String> = fb.missing_features.iter().map(|f| format!("+{f}")).collect();
                format!("{} -> {} (missing {})", fb.caller_path, fb.intrinsic_path, needs.join(","))
            })
            .collect();
        eprintln!(
            "mir-llvm: note: {} intrinsic call(s) fell back to portable body due to missing #[target_feature]: {}",
            module.intrinsic_fallbacks.len(),
            sites.join("; ")
        );
    }
    if !module.failures.is_empty() {
        for failure in &module.failures {
            eprintln!("unsupported: {failure}");
        }
        eprintln!("{} functions are stubs that stop the program if they are called", module.failures.len());
    }
    Ok(())
}

fn verify_codegen_command(arguments: &[String]) -> Result<(), String> {
    let mut ll_path = None;
    let mut target = Target::Aarch64;
    let mut proof_fact_files = Vec::new();
    let mut filter_fns = Vec::new();
    let mut words = arguments.iter();
    while let Some(word) = words.next() {
        match word.as_str() {
            "--ll" => ll_path = words.next().cloned(),
            "--target" => {
                let name = words.next().ok_or(USAGE)?;
                target = Target::parse(name).ok_or_else(|| format!("no target {name}"))?;
            }
            "--proof-facts" => proof_fact_files.push(words.next().ok_or(USAGE)?.clone()),
            "--fn" => filter_fns.push(words.next().ok_or(USAGE)?.clone()),
            _ => {
                if ll_path.is_none() {
                    ll_path = Some(word.clone());
                } else {
                    filter_fns.push(word.clone());
                }
            }
        }
    }
    let ll_path = ll_path.ok_or("usage: mir-llvm verify-codegen FILE.ll [--target aarch64|x86_64] [--proof-facts FILE] [--fn NAME]...")?;
    let mut facts = proofs::ProofFacts::default();
    for path in &proof_fact_files {
        facts.read_file(path)?;
    }
    let cert = tv::verify_codegen_file(std::path::Path::new(&ll_path), target, &facts, &filter_fns)?;
    println!("{}", cert.to_json());
    Ok(())
}

fn verified_program(path: &str, sha256: &str, references: &[String]) -> Result<(Program, ItemId), String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let digest = sha256::hex_digest(&bytes);
    if digest != sha256 {
        return Err(format!("{path}: its SHA-256 is {digest}, not {sha256}"));
    }
    let whole = decode::whole_program(&bytes).map_err(|e| format!("{path}: {e}"))?;
    Ok((Program::from_verdict(whole.crates, whole.steps, references)?, whole.main))
}

fn dump_command(filter: &str, paths: &[String]) -> Result<(), String> {
    for path in paths {
        let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        let unit = decode::unit(&bytes).map_err(|e| format!("{path}: {e}"))?;
        for (id, name, function) in &unit.functions {
            if name.contains(filter) {
                println!("fn {name} {id:#x}\n{function:#?}");
            }
        }
        for (id, name, declaration) in &unit.declarations {
            if name.contains(filter) {
                println!("decl {name} {id:#x}\n{declaration:#?}");
            }
        }
    }
    Ok(())
}

fn roundtrip_command(paths: &[String]) -> Result<(), String> {
    let mut differing = 0;
    let mut total = 0;
    for path in paths {
        let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        if !encode::checksum_matches(&bytes)? {
            return Err(format!("{path}: the checksum differs from the encoder's"));
        }
        for (_, name, packed) in decode::entries(&bytes)?.functions {
            total += 1;
            let function = decode::function(packed).map_err(|e| format!("{name}: {e}"))?;
            if encode::packed_function(&function) != packed {
                differing += 1;
                if differing <= 5 {
                    eprintln!("differs: {name}");
                }
            }
        }
    }
    println!("{total} functions, {differing} differ after encoding");
    if differing == 0 { Ok(()) } else { Err("the encoder does not reproduce the files".into()) }
}

fn erase_command(unwind_path: &str, abort_path: &str) -> Result<(), String> {
    let unwind_bytes = std::fs::read(unwind_path).map_err(|e| format!("{unwind_path}: {e}"))?;
    let abort_bytes = std::fs::read(abort_path).map_err(|e| format!("{abort_path}: {e}"))?;
    let abort: std::collections::HashMap<ItemId, &[u8]> =
        decode::entries(&abort_bytes)?.functions.into_iter().map(|(id, _, packed)| (id, packed)).collect();
    let (mut total, mut differing, mut only_unwind) = (0, 0, 0);
    for (id, name, packed) in decode::entries(&unwind_bytes)?.functions {
        total += 1;
        let Some(expected) = abort.get(&id) else {
            only_unwind += 1;
            continue;
        };
        let mut function = decode::function(packed).map_err(|e| format!("{name}: {e}"))?;
        unwind::erase(&mut function);
        if encode::packed_function(&function) != *expected {
            differing += 1;
            if differing <= 10 {
                eprintln!("differs after erasure: {name}");
            }
        }
    }
    println!("{total} functions, {only_unwind} only in the unwind MIR, {differing} differ from the abort MIR after erasure");
    if differing == 0 { Ok(()) } else { Err("erasing the checks does not give the abort MIR".into()) }
}

fn ops_test_command(arguments: &[String]) -> Result<(), String> {
    let (mut crate_name, mut template, mut output) = (None, None, None);
    let mut words = arguments.iter();
    while let Some(word) = words.next() {
        match word.as_str() {
            "--crate" => crate_name = words.next().cloned(),
            "--template" => template = words.next().cloned(),
            "--output" => output = words.next().cloned(),
            _ => return Err(USAGE.to_string()),
        }
    }
    let (crate_name, template, output) = (crate_name.ok_or(USAGE)?, template.ok_or(USAGE)?, output.ok_or(USAGE)?);
    let template_bytes = std::fs::read(&template).map_err(|e| format!("{template}: {e}"))?;
    let file = encode::unit_file(&template_bytes, &ops_test::program(&crate_name))?;
    std::fs::write(&output, file).map_err(|e| format!("{output}: {e}"))
}
