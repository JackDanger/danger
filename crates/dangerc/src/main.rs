mod ast;
mod backend;
mod cargo;
mod diag;
mod gen;
mod lexer;
mod model;
mod native;
mod ops;
mod parser;
mod sema;
mod sugar;
#[cfg(test)]
mod tests;

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use ast::{Program, Verdict};
use backend::{Backend, Target};

const USAGE: &str = "usage:
  danger check <file.dg> [--variant NAME]... [--model NAME] [--spec NAME] [--fine] [-- checker options]
      Model-check the program: explore every interleaving of its step semantics. --variant selects
      a `variant`; --model picks a named `model` block of params; --spec explores one of the
      file's specs on its own, as TLC would. --fine gives every send and unlock its own transition
      instead of folding it into the step before it; verdicts must not change, which checks the
      reduction the default relies on. Checker options: --max-states N, --no-liveness.
  danger test <file.dg> [--quick] [-- checker options]
      Check every `expect` in the file in both atomicity modes, and each spec that states
      properties of its own. --quick skips expectations marked #[slow].
  danger run <file.dg> [--variant NAME]... [--backend NAME] [--target NAME] [--release]
             [--verdict | --unproved]
      Build the native program (real threads, real atomics, aux code erased) and run it. An
      AArch64 build runs under qemu-aarch64.
  danger build <file.dg> [--variant NAME]... [--backend NAME] [--target NAME] [--release]
               [--verdict | --unproved] [--target-cpu NAME] [--output PATH]
      Build the native program and print the executable's path. An integer overflow panics, unless
      --release makes it wrap, as Rust's release builds do. `danger check` reports an overflow
      either way. --target-cpu picks the instructions rustc and llvm may use, such as x86-64-v3 or
      native; by default rustc targets baseline x86-64 and llvm x86-64-v3. The program is one Rust
      file, which every back end compiles unchanged:
        rustc      rustc -O, here (the default)
        rattle     the Rattle fork's own back end, unoptimized
        rattle-o3  the Rattle fork's own back end at -O3
        llvm       the fork's MIR, through tools/mir-llvm and clang-19; --target aarch64 too
      The Rattle back ends build on the build host: DANGER_BUILD_HOST is a shell command that runs
      the bash script on its standard input there, default:
        {build_host}
      scripts/rattle-build.sh --help lists the paths it uses on that host.
      --verdict has Rattle prove the program safe on the build host, with the trusted compiler and
      the proved standard library that scripts/rattle-proof-kit.sh pins there, and fails the build
      if the proof fails. For rattle and rattle-o3 the executable is the one the verdict compiles.
      For llvm, tools/mir-llvm compiles the whole-program MIR the verdict wrote, checked by its
      SHA-256, and the build then also trusts mir-llvm, clang and the unproved alias facts that
      docs/power.md lists. --verdict --backend llvm --target aarch64 compiles that MIR
      for AArch64, whose runtime converts system calls to the verdict's x86-64 table and refuses
      pages other than 4 KiB. A --release build on
      x86-64 with any back end but rustc has a verdict unless --unproved is given, and links a
      library proved without debug assertions; the library's own arithmetic, such as an integer
      sum, still panics on overflow, which Rust's rule also allows.
  danger build <Cargo.toml or folder> [--bin NAME | --lib] [--backend NAME] [--release]
               [--target-cpu NAME] [--features LIST] [--no-default-features] [--output PATH]
  danger run <Cargo.toml or folder> [same options] [-- program arguments]
      Build a Cargo package, unproved, with every crate it depends on. Cargo vendors the
      dependencies, as Cargo.lock pins them, and runs their build scripts (cargo check); each
      script's cfgs, environment and OUT_DIR reach the fork. Procedural macros run on this host,
      compiled by rustc against proc-macro2, and the fork reads what they write. The fork then
      compiles every crate on the build host with rattle, rattle-o3 or llvm; rustc is plain
      `cargo build`. --lib compiles the package's library and links nothing.
      docs/rust-reach.md describes it, and what it can't build.
  danger emit <file.dg> [--variant NAME]... [--model NAME]
      Write the generated Rust for both builds and print where it went.";

fn usage() -> String {
    USAGE.replace("{build_host}", backend::DEFAULT_BUILD_HOST)
}

struct Invocation {
    command: String,
    file: PathBuf,
    variants: Vec<String>,
    model: Option<String>,
    spec: Option<String>,
    fine: bool,
    quick: bool,
    backend: Backend,
    target: Target,
    release: bool,
    target_cpu: Option<String>,
    verdict: Option<bool>,
    output: Option<PathBuf>,
    bin: Option<String>,
    lib: bool,
    selection: cargo::Selection,
    passthrough: Vec<String>,
}

fn parse_args() -> Result<Invocation, String> {
    let mut args = std::env::args().skip(1);
    let command = args.next().ok_or_else(usage)?;
    if !matches!(command.as_str(), "check" | "test" | "run" | "build" | "emit") {
        return Err(usage());
    }
    let file = PathBuf::from(args.next().ok_or_else(usage)?);
    let mut invocation = Invocation {
        command,
        file,
        variants: Vec::new(),
        model: None,
        spec: None,
        fine: false,
        quick: false,
        backend: Backend::Rustc,
        target: Target::X86_64,
        release: false,
        target_cpu: None,
        verdict: None,
        output: None,
        bin: None,
        lib: false,
        selection: cargo::Selection::default(),
        passthrough: Vec::new(),
    };
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--variant" => invocation.variants.push(args.next().ok_or("--variant takes a name")?),
            "--model" => invocation.model = Some(args.next().ok_or("--model takes a name")?),
            "--spec" => invocation.spec = Some(args.next().ok_or("--spec takes a name")?),
            "--fine" => invocation.fine = true,
            "--quick" => invocation.quick = true,
            "--backend" => invocation.backend = Backend::parse(&args.next().ok_or("--backend takes a name")?)?,
            "--target" => invocation.target = Target::parse(&args.next().ok_or("--target takes a name")?)?,
            "--release" => invocation.release = true,
            "--verdict" => invocation.verdict = Some(true),
            "--unproved" => invocation.verdict = Some(false),
            "--target-cpu" => invocation.target_cpu = Some(args.next().ok_or("--target-cpu takes a name")?),
            "--output" => invocation.output = Some(PathBuf::from(args.next().ok_or("--output takes a path")?)),
            "--bin" => invocation.bin = Some(args.next().ok_or("--bin takes a name")?),
            "--lib" => invocation.lib = true,
            "--features" => invocation.selection.features.push(args.next().ok_or("--features takes a list")?),
            "--no-default-features" => invocation.selection.no_default_features = true,
            "--" => invocation.passthrough.extend(args.by_ref()),
            other => return Err(format!("unknown option {other}\n{}", usage())),
        }
    }
    Ok(invocation)
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().and_then(Path::parent).expect("crate lives in crates/dangerc").to_path_buf()
}

fn main() -> ExitCode {
    match drive() {
        Ok(code) => code,
        Err(message) => {
            eprintln!("error: {message}");
            ExitCode::from(2)
        }
    }
}

/// A parsed `.dg` file and where its generated crate lives.
struct Source {
    display: String,
    stem: String,
    program: Program,
    variants: Vec<String>,
    crate_dir: PathBuf,
}

impl Source {
    fn load(file: &Path) -> Result<Source, String> {
        let text = std::fs::read_to_string(file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        let stem = file.file_stem().and_then(|s| s.to_str()).ok_or("bad file name")?.replace('-', "_");
        let display = file.display().to_string();
        let tokens = lexer::lex(&text).map_err(|e| format!("{display}:{e}"))?;
        let program = parser::parse(tokens).map_err(|e| format!("{display}:{e}"))?;
        let mut variants: Vec<String> = program.variants.iter().map(|v| v.name.clone()).collect();
        variants.sort();
        let crate_dir = repo_root().join("target").join("danger").join(&stem);
        Ok(Source { display, stem, program, variants, crate_dir })
    }

    /// Generates both builds, with the params of `model` (the unnamed `model` block when `None`)
    /// in the model build, and writes the crate. Returns whether the program uses an ordering
    /// weaker than `seqcst`.
    fn generate(&self, model: Option<&str>) -> Result<bool, String> {
        let located = |e: diag::Error| format!("{}:{e}", self.display);
        let started = Instant::now();
        let native_program = self.program.for_build(ast::Only::Native);
        let (native_symbols, _) = sema::analyze(&native_program).map_err(located)?;
        let native_rs = native::standalone(&native_program, &native_symbols, &self.stem);
        let mut model_program = self.program.for_build(ast::Only::Model);
        let constraints = model_program.apply_model(model).map_err(located)?;
        let (symbols, infos) = sema::analyze(&model_program).map_err(located)?;
        let model_rs = model::generate(&model_program, &symbols, &infos, &constraints, &self.stem).map_err(located)?;
        eprintln!("danger: front end {:.1} ms ({})", started.elapsed().as_secs_f64() * 1e3, self.display);

        std::fs::create_dir_all(self.crate_dir.join("src")).map_err(|e| e.to_string())?;
        let feature_table: String = self.variants.iter().map(|f| format!("{f} = []\n")).collect();
        let manifest = format!(
            "[package]\nname = \"dg_{}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[workspace]\n\n\
             [[bin]]\nname = \"{0}-check\"\npath = \"src/check.rs\"\n\n\
             [features]\n{feature_table}\n[dependencies]\ndanger-rt = {{ path = \"{}\" }}\n\n\
             [profile.release]\ndebug = 1\npanic = \"unwind\"\noverflow-checks = true\n\n\
             [profile.release.package.danger-rt]\noverflow-checks = false\n",
            self.stem,
            repo_root().join("crates").join("danger-rt").display()
        );
        write_if_changed(&self.crate_dir.join("Cargo.toml"), &manifest)?;
        write_if_changed(&self.native_source(), &native_rs)?;
        write_if_changed(&self.crate_dir.join("src").join("check.rs"), &model_rs)?;
        Ok(symbols.weak_orderings())
    }

    /// The native program, one file that every back end compiles.
    fn native_source(&self) -> PathBuf {
        self.crate_dir.join(format!("{}.rs", self.stem))
    }

    fn known_variants(&self, variants: &[String]) -> Result<(), String> {
        match variants.iter().find(|v| !self.variants.contains(v)) {
            Some(v) => Err(format!("{} declares no `variant {v};`", self.display)),
            None => Ok(()),
        }
    }

    fn build_native(&self, invocation: &Invocation) -> Result<PathBuf, String> {
        self.known_variants(&invocation.variants)?;
        let output = invocation.output.clone().unwrap_or_else(|| {
            let variants: String = invocation.variants.iter().map(|v| format!("+{v}")).collect();
            let target = if invocation.target == Target::Aarch64 { "-aarch64" } else { "" };
            let release = if invocation.release { "-release" } else { "" };
            repo_root().join("target").join("danger-build").join(format!("{}{variants}-{}{target}{release}", self.stem, invocation.backend.name()))
        });
        backend::Build {
            source: &self.native_source(),
            crate_name: &self.stem,
            variants: &invocation.variants,
            backend: invocation.backend,
            target: invocation.target,
            release: invocation.release,
            target_cpu: invocation.target_cpu.as_deref(),
            verdict: invocation.verdict.unwrap_or_else(|| backend::verdict_by_default(invocation.backend, invocation.target, invocation.release)),
            output: &output,
        }
        .run()?;
        Ok(output)
    }

    fn build_checker(&self, variants: &[String]) -> Result<PathBuf, String> {
        self.known_variants(variants)?;
        let target_dir = repo_root().join("target").join("danger-build");
        let bin = format!("{}-check", self.stem);
        let started = Instant::now();
        let mut cargo = Command::new("cargo");
        cargo
            .args(["build", "--release", "--quiet", "--bin", &bin, "--manifest-path"])
            .arg(self.crate_dir.join("Cargo.toml"))
            .env("CARGO_TARGET_DIR", &target_dir);
        if !variants.is_empty() {
            cargo.arg("--features").arg(variants.join(","));
        }
        let status = cargo.status().map_err(|e| format!("cannot run cargo: {e}"))?;
        if !status.success() {
            return Err(format!(
                "the generated Rust did not compile: rustc's borrow and type checker rejected {} (generated code in {})",
                self.display,
                self.crate_dir.display()
            ));
        }
        eprintln!("danger: checker build (rustc) {:.2} s", started.elapsed().as_secs_f64());
        Ok(target_dir.join("release").join(bin))
    }
}

/// `danger build` and `danger run` of a Cargo package.
fn drive_cargo(invocation: &Invocation, manifest: PathBuf) -> Result<ExitCode, String> {
    if !matches!(invocation.command.as_str(), "build" | "run") {
        return Err(format!("danger {} reads a .dg file; a Cargo package takes build or run", invocation.command));
    }
    if invocation.verdict == Some(true) {
        return Err("a Cargo build is unproved for now: a verdict over crates from crates.io needs proofs of their unsafe code (docs/rust-reach.md)".to_string());
    }
    if invocation.target != Target::X86_64 || !invocation.variants.is_empty() {
        return Err("a Cargo build is for x86-64 and has no variants".to_string());
    }
    if invocation.lib && (invocation.bin.is_some() || invocation.command == "run") {
        return Err("--lib builds no program, so it takes neither --bin nor run".to_string());
    }
    let request = cargo::Request {
        manifest,
        bin: invocation.bin.clone(),
        lib: invocation.lib,
        backend: invocation.backend,
        release: invocation.release,
        target_cpu: invocation.target_cpu.clone(),
        output: invocation.output.clone(),
        selection: invocation.selection.clone(),
    };
    let Some(executable) = cargo::build(&request)? else {
        println!("{}: every crate compiles", request.manifest.display());
        return Ok(ExitCode::SUCCESS);
    };
    if invocation.command == "build" {
        println!("{}", executable.display());
        return Ok(ExitCode::SUCCESS);
    }
    let status = Command::new(&executable).args(&invocation.passthrough).status().map_err(|e| format!("cannot run {}: {e}", executable.display()))?;
    Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
}

fn drive() -> Result<ExitCode, String> {
    let invocation = parse_args()?;
    if let Some(manifest) = cargo::manifest_of(&invocation.file) {
        return drive_cargo(&invocation, manifest);
    }
    let source = Source::load(&invocation.file)?;
    if invocation.command == "test" {
        return test(&source, &invocation);
    }
    source.generate(invocation.model.as_deref())?;
    if invocation.command == "emit" {
        println!("{}", source.crate_dir.display());
        return Ok(ExitCode::SUCCESS);
    }
    if invocation.command == "build" {
        println!("{}", source.build_native(&invocation)?.display());
        return Ok(ExitCode::SUCCESS);
    }
    if invocation.command == "check" && source.program.unwinds {
        print!("{}", UNWIND_NOTICE);
    }
    let mut run = if invocation.command == "check" {
        Command::new(source.build_checker(&invocation.variants)?)
    } else {
        let binary = source.build_native(&invocation)?;
        if invocation.target == Target::Aarch64 && std::env::consts::ARCH != "aarch64" {
            let mut qemu = Command::new("qemu-aarch64");
            qemu.arg(binary);
            qemu
        } else {
            Command::new(binary)
        }
    };
    run.args(&invocation.passthrough);
    if invocation.fine {
        run.arg("--fine");
    }
    if let Some(spec) = &invocation.spec {
        run.env("DANGER_SPEC", spec);
    }
    let status = run.status().map_err(|e| format!("cannot run {}: {e}", source.display))?;
    Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
}

/// One checker run of `danger test`.
struct Run {
    mode: &'static str,
    variants: Vec<String>,
    model: Option<String>,
    spec: Option<String>,
    expected: Verdict,
}

impl Run {
    fn describe(&self) -> String {
        let mut parts: Vec<String> = self.variants.iter().map(|f| format!("+{f}")).collect();
        if let Some(m) = &self.model {
            parts.push(format!("model {m}"));
        }
        if let Some(s) = &self.spec {
            parts.push(format!("spec {s}"));
        }
        if parts.is_empty() {
            "-".to_string()
        } else {
            parts.join(" ")
        }
    }
}

/// `danger test`: every expectation in both atomicity modes, then every spec with properties of its
/// own, which must pass.
fn test(source: &Source, invocation: &Invocation) -> Result<ExitCode, String> {
    if source.program.expectations.is_empty() {
        return Err(format!("{} states no `expect`", source.display));
    }
    if source.program.unwinds {
        return Ok(defer_unwind_expectations(source, invocation));
    }
    let mut runs = Vec::new();
    for e in &source.program.expectations {
        if e.slow && invocation.quick {
            continue;
        }
        for mode in ["coarse", "fine"] {
            runs.push(Run { mode, variants: e.variants.clone(), model: e.model.clone(), spec: None, expected: e.verdict.clone() });
        }
    }
    for spec in &source.program.specs {
        if !spec.invariants.is_empty() || !spec.properties.is_empty() {
            runs.push(Run { mode: "spec", variants: Vec::new(), model: None, spec: Some(spec.name.clone()), expected: Verdict::Pass });
        }
    }
    let mut failures = 0;
    let mut generated_for: Option<Option<String>> = None;
    let mut weak = false;
    for run in &runs {
        if generated_for.as_ref() != Some(&run.model) {
            weak |= source.generate(run.model.as_deref())?;
            generated_for = Some(run.model.clone());
        }
        let binary = source.build_checker(&run.variants)?;
        let started = Instant::now();
        let mut command = Command::new(binary);
        command.args(&invocation.passthrough);
        if run.mode == "fine" {
            command.arg("--fine");
        }
        if let Some(spec) = &run.spec {
            command.env("DANGER_SPEC", spec);
        }
        let output = command.output().map_err(|e| format!("cannot run the checker: {e}"))?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let found = verdict_of(&stdout);
        let ok = found.as_ref() == Some(&run.expected);
        if !ok {
            failures += 1;
        }
        let states = stdout
            .lines()
            .find_map(|l| l.strip_prefix("explored ").and_then(|r| r.split(' ').next()).map(|n| format!("{n} states")))
            .unwrap_or_default();
        println!(
            "{:<8} {:<34} {:<6} expected {:<24} got {:<24} {:>6.1}s  {states}",
            if ok { "ok" } else { "MISMATCH" },
            run.describe(),
            run.mode,
            run.expected.to_string(),
            found.map_or_else(|| if stdout.contains("NOT ROBUST") { "refused: not robust".to_string() } else { "no verdict".to_string() }, |v| v.to_string()),
            started.elapsed().as_secs_f64()
        );
        if !ok {
            let tail: Vec<&str> = stdout.lines().rev().take(12).collect();
            for line in tail.into_iter().rev() {
                println!("    | {line}");
            }
        }
    }
    if weak {
        println!("{}: uses orderings weaker than seqcst; a native run on x86-64 does not exercise their weak behaviors, only the checker does", source.display);
    }
    if failures > 0 {
        println!("{}: {failures} mismatches", source.display);
        return Ok(ExitCode::from(1));
    }
    println!("{}: every expectation holds in both atomicity modes", source.display);
    Ok(ExitCode::SUCCESS)
}

/// What the prototype prints in place of the `panics` line of an unwind verdict
/// (`docs/unwinding.md`, section 8): it runs a step under `catch_unwind` and calls every panic a
/// failure, so it cannot hold a thread partway through a tail.
const UNWIND_NOTICE: &str = concat!(
    "  meaning:    unwind (reference: MIR interpreter, compiler/interpreter)\n",
    "  panics:     unwind crate: caught panics are not explored\n",
    "              every panic is reported as a violation here; scripts/fork-model.sh judges the unwind meaning\n",
);

/// An unwind file's expectations are about the unwind meaning, which only the fork's explorer
/// gives. The prototype lists them as deferred, so a verdict it cannot give is never scored.
fn defer_unwind_expectations(source: &Source, invocation: &Invocation) -> ExitCode {
    print!("{}", UNWIND_NOTICE);
    for e in &source.program.expectations {
        if e.slow && invocation.quick {
            continue;
        }
        let run = Run { mode: "unwind", variants: e.variants.clone(), model: e.model.clone(), spec: None, expected: e.verdict.clone() };
        println!("{:<8} {:<34} {:<6} expected {:<24} judged by scripts/fork-model.sh", "deferred", run.describe(), run.mode, run.expected.to_string());
    }
    println!("{}: unwind crate: its expectations are judged by the fork's explorer", source.display);
    ExitCode::SUCCESS
}

fn verdict_of(output: &str) -> Option<Verdict> {
    for line in output.lines() {
        for kind in ["INVARIANT", "TRANSITION", "REFINEMENT", "LIVENESS"] {
            if let Some(rest) = line.strip_prefix(&format!("{kind} VIOLATED: `")) {
                let name = rest.split('`').next().unwrap_or_default();
                let name = name.split('[').next().unwrap_or_default();
                return Some(Verdict::Violates(name.to_string()));
            }
        }
        if line.starts_with("ASSERTION FAILED") {
            return Some(Verdict::Assertion);
        }
        if line.starts_with("OVERFLOW") {
            return Some(Verdict::Overflow);
        }
        if line.starts_with("DEADLOCK") {
            return Some(Verdict::Deadlock);
        }
        if line.starts_with("LEAK") {
            return Some(Verdict::Leak);
        }
        if line.starts_with("BARRIER ABORT") {
            return Some(Verdict::Barrier);
        }
        if line.starts_with("RESULT: PASS") {
            return Some(Verdict::Pass);
        }
    }
    None
}

fn write_if_changed(path: &Path, contents: &str) -> Result<(), String> {
    if std::fs::read_to_string(path).is_ok_and(|existing| existing == contents) {
        return Ok(());
    }
    std::fs::write(path, contents).map_err(|e| format!("cannot write {}: {e}", path.display()))
}
