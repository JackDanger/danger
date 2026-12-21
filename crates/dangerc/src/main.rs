mod ast;
mod backend;
mod diag;
mod gen;
mod home;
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
use home::Home;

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
      either way. --target is x86_64 or aarch64, by default this machine's; rustc builds only for
      this machine, rattle and rattle-o3 only for x86_64, and llvm for either. --target-cpu picks
      the instructions rustc and llvm may use, such as x86-64-v3 or native; by default rustc
      targets the baseline of this machine, and llvm x86-64-v3 or armv8-a. The program is one Rust
      file, which every back end compiles unchanged:
        rustc      rustc -O, here (the default)
        rattle     the Rattle fork's own back end, unoptimized
        rattle-o3  the Rattle fork's own back end at -O3
        llvm       the fork's MIR, through tools/mir-llvm and clang-19; --target aarch64 too
      The rattle, rattle-o3 and llvm back ends run the fork's toolchain. Where install.sh
      unpacked one beside this danger, they run it here. Otherwise DANGER_BUILD_HOST is a shell
      command that runs the bash script on its standard input on a host that has one, such as
      ssh HOST bash -s. scripts/rattle-build.sh --help lists the paths it uses there.
      --verdict has Rattle prove the program safe on the build host, with the trusted compiler and
      the proved standard library that scripts/rattle-proof-kit.sh pins there, and fails the build
      if the proof fails. For rattle and rattle-o3 the executable is the one the verdict compiles.
      For llvm, tools/mir-llvm compiles the whole-program MIR the verdict wrote, checked by its
      SHA-256, and the build then also trusts mir-llvm, clang and the unproved alias facts that
      docs/power.md lists. Verdicts are for x86-64. A --release build on
      x86-64 with any back end but rustc has a verdict unless --unproved is given, and links a
      library proved without debug assertions; the library's own arithmetic, such as an integer
      sum, still panics on overflow, which Rust's rule also allows.
  danger emit <file.dg> [--variant NAME]... [--model NAME]
      Write the generated Rust for both builds and print where it went.

Environment:
  DANGER_HOME        the directory holding crates/danger-rt (default: found beside this danger)
  DANGER_TARGET_DIR  where generated code and builds go (default: target/ in a checkout,
                     otherwise $XDG_CACHE_HOME/danger or ~/.cache/danger)
  DANGER_TOOLCHAIN   the fork's toolchain (default: DANGER_HOME/toolchain, when present)
  DANGER_BUILD_HOST  a shell command that runs the fork's builds elsewhere (default: none)";

fn usage() -> String {
    USAGE.to_string()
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
    passthrough: Vec<String>,
}

const COMMANDS: &str = "check, test, run, build or emit";

fn parse_args() -> Result<Invocation, String> {
    let mut args = std::env::args().skip(1);
    let command = args.next().ok_or_else(|| format!("no command given: use {COMMANDS}\n\n{}", usage()))?;
    if matches!(command.as_str(), "-h" | "--help" | "help") {
        return Err(usage());
    }
    if !matches!(command.as_str(), "check" | "test" | "run" | "build" | "emit") {
        return Err(format!("unknown command `{command}`: use {COMMANDS}\n\n{}", usage()));
    }
    let file = PathBuf::from(args.next().ok_or_else(|| format!("`danger {command}` needs a .dg file, as in `danger {command} examples/peterson.dg`"))?);
    if file.extension().is_none_or(|e| e != "dg") {
        return Err(format!(
            "`danger {command}` takes a .dg file, and {} is not one (options go after the file, as in `danger {command} FILE.dg --variant NAME`)",
            file.display()
        ));
    }
    let mut invocation = Invocation {
        command,
        file,
        variants: Vec::new(),
        model: None,
        spec: None,
        fine: false,
        quick: false,
        backend: Backend::Rustc,
        target: Target::host(),
        release: false,
        target_cpu: None,
        verdict: None,
        output: None,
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
            "--" => invocation.passthrough.extend(args.by_ref()),
            other => {
                return Err(format!(
                    "unknown option `{other}` for `danger {}`. Options for the checker itself go after `--`, as in `danger check FILE.dg -- --max-states 1000000`.\n\n{}",
                    invocation.command,
                    usage()
                ))
            }
        }
    }
    Ok(invocation)
}

fn main() -> ExitCode {
    match drive() {
        Ok(code) => code,
        Err(message) if message == usage() => {
            println!("{message}");
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("error: {message}");
            ExitCode::from(2)
        }
    }
}

/// A compile error as `FILE:LINE: MESSAGE`, followed by the line it names.
fn located(display: &str, text: &str, error: diag::Error) -> String {
    let mut message = format!("{display}:{}: {}", error.line, error.message);
    let line = (error.line as usize).checked_sub(1).and_then(|n| text.lines().nth(n)).filter(|l| !l.trim().is_empty());
    if let Some(line) = line {
        message.push_str(&format!("\n  {:>4} | {}", error.line, line.trim_end()));
    }
    message
}

/// A parsed `.dg` file and where its generated crate lives.
struct Source {
    display: String,
    text: String,
    stem: String,
    program: Program,
    variants: Vec<String>,
    crate_dir: PathBuf,
    home: Home,
}

impl Source {
    fn load(file: &Path) -> Result<Source, String> {
        let text = std::fs::read_to_string(file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        let stem = file
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| format!("{} has no usable file name", file.display()))?
            .replace('-', "_");
        if !stem.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_') || !stem.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return Err(format!(
                "{}: the file's name becomes the program's crate name, so it must be letters, digits, `_` or `-`, starting with a letter",
                file.display()
            ));
        }
        let display = file.display().to_string();
        let tokens = lexer::lex(&text).map_err(|e| located(&display, &text, e))?;
        let program = parser::parse(tokens).map_err(|e| located(&display, &text, e))?;
        let mut variants: Vec<String> = program.variants.iter().map(|v| v.name.clone()).collect();
        variants.sort();
        let home = Home::find()?;
        let crate_dir = home.work.join("danger").join(&stem);
        Ok(Source { display, text, stem, program, variants, crate_dir, home })
    }

    /// Generates both builds, with the params of `model` (the unnamed `model` block when `None`)
    /// in the model build, and writes the crate. Returns whether the program uses an ordering
    /// weaker than `seqcst`.
    fn generate(&self, model: Option<&str>) -> Result<bool, String> {
        let located = |e: diag::Error| located(&self.display, &self.text, e);
        let started = Instant::now();
        let native_program = self.program.for_build(ast::Only::Native);
        let (native_symbols, _) = sema::analyze(&native_program).map_err(located)?;
        let native_rs = native::standalone(&native_program, &native_symbols, &self.stem);
        let mut model_program = self.program.for_build(ast::Only::Model);
        let constraints = model_program.apply_model(model).map_err(located)?;
        let (symbols, infos) = sema::analyze(&model_program).map_err(located)?;
        let model_rs = model::generate(&model_program, &symbols, &infos, &constraints, &self.stem).map_err(located)?;
        eprintln!("danger: front end {:.1} ms ({})", started.elapsed().as_secs_f64() * 1e3, self.display);

        std::fs::create_dir_all(self.crate_dir.join("src")).map_err(|e| format!("cannot create {}: {e}", self.crate_dir.join("src").display()))?;
        let feature_table: String = self.variants.iter().map(|f| format!("{f} = []\n")).collect();
        let manifest = format!(
            "[package]\nname = \"dg_{}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[workspace]\n\n\
             [[bin]]\nname = \"{0}-check\"\npath = \"src/check.rs\"\n\n\
             [features]\n{feature_table}\n[dependencies]\ndanger-rt = {{ path = \"{}\" }}\n\n\
             [profile.release]\ndebug = 1\npanic = \"unwind\"\noverflow-checks = true\n\n\
             [profile.release.package.danger-rt]\noverflow-checks = false\n",
            self.stem,
            self.home.runtime().display()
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
        let Some(v) = variants.iter().find(|v| !self.variants.contains(v)) else { return Ok(()) };
        let declared = if self.variants.is_empty() {
            "it declares none".to_string()
        } else {
            format!("it declares {}", self.variants.iter().map(|d| format!("`{d}`")).collect::<Vec<_>>().join(", "))
        };
        Err(format!("{} has no `variant {v};` ({declared})", self.display))
    }

    fn build_native(&self, invocation: &Invocation) -> Result<PathBuf, String> {
        self.known_variants(&invocation.variants)?;
        let output = invocation.output.clone().unwrap_or_else(|| {
            let variants: String = invocation.variants.iter().map(|v| format!("+{v}")).collect();
            let target = if invocation.target == Target::Aarch64 { "-aarch64" } else { "" };
            let release = if invocation.release { "-release" } else { "" };
            self.home.work.join("danger-build").join(format!("{}{variants}-{}{target}{release}", self.stem, invocation.backend.name()))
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
        let target_dir = self.home.work.join("danger-build");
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
        let status = cargo.status().map_err(|e| {
            format!("cannot run cargo ({e}). `danger check` and `danger test` build the checker with Cargo: install Rust from https://rustup.rs and put cargo on PATH")
        })?;
        if !status.success() {
            return Err(format!(
                "rustc rejected the Rust that {} became, so there is nothing to check.\n  \
                 Danger's own rules passed; rustc's type and borrow checker did not. Its messages above point into {}, \
                 where the code from a process body, a function or a predicate keeps its shape: find the line rustc names there, \
                 then fix the same code in {}.",
                self.display,
                self.crate_dir.join("src").join("check.rs").display(),
                self.display
            ));
        }
        eprintln!("danger: checker build (rustc) {:.2} s", started.elapsed().as_secs_f64());
        Ok(target_dir.join("release").join(bin))
    }
}

fn drive() -> Result<ExitCode, String> {
    let invocation = parse_args()?;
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
    let mut run = if invocation.command == "check" {
        Command::new(source.build_checker(&invocation.variants)?)
    } else {
        let binary = source.build_native(&invocation)?;
        if invocation.target != Target::host() {
            let mut qemu = Command::new(format!("qemu-{}", invocation.target.name()));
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
    let status = run.status().map_err(|e| {
        if invocation.target != Target::host() && e.kind() == std::io::ErrorKind::NotFound {
            format!(
                "cannot run the {} build of {}: install qemu-user so that qemu-{} is on PATH",
                invocation.target.name(),
                source.display,
                invocation.target.name()
            )
        } else {
            format!("cannot run {}: {e}", source.display)
        }
    })?;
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
        return Err(format!(
            "{} states no `expect` line, so `danger test` has nothing to compare. Add one per variant at the end of the file, such as `expect [] => pass;`, or run `danger check`",
            source.display
        ));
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
        let output = command.output().map_err(|e| format!("cannot run the checker built for {}: {e}", source.display))?;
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
        println!("{}: uses orderings weaker than seqcst; a native run exercises none of their weak behaviors on x86-64 and only some on AArch64; the checker does", source.display);
    }
    if failures > 0 {
        println!("{}: {failures} mismatches", source.display);
        return Ok(ExitCode::from(1));
    }
    println!("{}: every expectation holds in both atomicity modes", source.display);
    Ok(ExitCode::SUCCESS)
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
