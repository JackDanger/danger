mod ast;
mod diag;
mod gen;
mod lexer;
mod model;
mod native;
mod parser;
mod sema;
mod sugar;
#[cfg(test)]
mod tests;

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use ast::{Program, Verdict};

const USAGE: &str = "usage:
  danger check <file.dg> [--feature NAME]... [--model NAME] [--spec NAME] [--fine] [-- checker options]
      Model-check the program: explore every interleaving of its step semantics. --model picks a
      named `model` block of constants; --spec explores one of the file's specs on its own, as TLC
      would. --fine gives every send and unlock its own transition instead of folding it into the
      step before it; verdicts must not change, which checks the reduction the default relies on.
      Checker options: --max-states N, --no-liveness.
  danger test <file.dg> [--quick] [-- checker options]
      Check every `expect` in the file in both atomicity modes, and each spec that states
      properties of its own. --quick skips expectations marked #[slow].
  danger run <file.dg> [--feature NAME]...
      Build the native program (real threads, real atomics, ghost code erased) and run it.
  danger emit <file.dg> [--feature NAME]... [--model NAME]
      Write the generated Rust for both builds and print where it went.";

struct Invocation {
    command: String,
    file: PathBuf,
    features: Vec<String>,
    model: Option<String>,
    spec: Option<String>,
    fine: bool,
    quick: bool,
    passthrough: Vec<String>,
}

fn parse_args() -> Result<Invocation, String> {
    let mut args = std::env::args().skip(1);
    let command = args.next().ok_or(USAGE)?;
    if !matches!(command.as_str(), "check" | "test" | "run" | "emit") {
        return Err(USAGE.into());
    }
    let file = PathBuf::from(args.next().ok_or(USAGE)?);
    let mut invocation = Invocation {
        command,
        file,
        features: Vec::new(),
        model: None,
        spec: None,
        fine: false,
        quick: false,
        passthrough: Vec::new(),
    };
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--feature" => invocation.features.push(args.next().ok_or("--feature takes a name")?),
            "--model" => invocation.model = Some(args.next().ok_or("--model takes a name")?),
            "--spec" => invocation.spec = Some(args.next().ok_or("--spec takes a name")?),
            "--fine" => invocation.fine = true,
            "--quick" => invocation.quick = true,
            "--" => invocation.passthrough.extend(args.by_ref()),
            other => return Err(format!("unknown option {other}\n{USAGE}")),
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
    features: Vec<String>,
    crate_dir: PathBuf,
}

impl Source {
    fn load(file: &Path) -> Result<Source, String> {
        let text = std::fs::read_to_string(file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        let stem = file.file_stem().and_then(|s| s.to_str()).ok_or("bad file name")?.replace('-', "_");
        let display = file.display().to_string();
        let tokens = lexer::lex(&text).map_err(|e| format!("{display}:{e}"))?;
        let program = parser::parse(tokens).map_err(|e| format!("{display}:{e}"))?;
        let mut features = declared_features(&text);
        for e in &program.expectations {
            for f in &e.features {
                if !features.contains(f) {
                    return Err(format!("{display}:line {}: no `cfg!(feature = \"{f}\")` reads feature `{f}`", e.line));
                }
            }
        }
        features.sort();
        let crate_dir = repo_root().join("target").join("danger").join(&stem);
        Ok(Source { display, stem, program, features, crate_dir })
    }

    /// Generates both builds, with the constants of `model` (the unnamed `model` block when `None`)
    /// in the model build, and writes the crate.
    fn generate(&self, model: Option<&str>) -> Result<(), String> {
        let located = |e: diag::Error| format!("{}:{e}", self.display);
        let started = Instant::now();
        let native_program = self.program.for_build(ast::Only::Native);
        sema::analyze(&native_program).map_err(located)?;
        let native_rs = native::generate(&native_program, &self.stem);
        let mut model_program = self.program.for_build(ast::Only::Model);
        model_program.apply_model(model).map_err(located)?;
        let (symbols, infos) = sema::analyze(&model_program).map_err(located)?;
        let model_rs = model::generate(&model_program, &symbols, &infos, &self.stem).map_err(located)?;
        eprintln!("danger: front end {:.1} ms ({})", started.elapsed().as_secs_f64() * 1e3, self.display);

        std::fs::create_dir_all(self.crate_dir.join("src")).map_err(|e| e.to_string())?;
        let feature_table: String = self.features.iter().map(|f| format!("{f} = []\n")).collect();
        let manifest = format!(
            "[package]\nname = \"dg_{}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[workspace]\n\n\
             [[bin]]\nname = \"native\"\npath = \"src/native.rs\"\n\n[[bin]]\nname = \"check\"\npath = \"src/check.rs\"\n\n\
             [features]\n{feature_table}\n[dependencies]\ndanger-rt = {{ path = \"{}\" }}\n\n\
             [profile.release]\ndebug = 1\npanic = \"unwind\"\n",
            self.stem,
            repo_root().join("crates").join("danger-rt").display()
        );
        write_if_changed(&self.crate_dir.join("Cargo.toml"), &manifest)?;
        write_if_changed(&self.crate_dir.join("src").join("native.rs"), &native_rs)?;
        write_if_changed(&self.crate_dir.join("src").join("check.rs"), &model_rs)
    }

    fn build(&self, bin: &str, features: &[String]) -> Result<PathBuf, String> {
        for f in features {
            if !self.features.contains(f) {
                return Err(format!("{} never tests feature `{f}`", self.display));
            }
        }
        let target_dir = repo_root().join("target").join("danger-build");
        let started = Instant::now();
        let mut cargo = Command::new("cargo");
        cargo
            .args(["build", "--release", "--quiet", "--bin", bin, "--manifest-path"])
            .arg(self.crate_dir.join("Cargo.toml"))
            .env("CARGO_TARGET_DIR", &target_dir);
        if !features.is_empty() {
            cargo.arg("--features").arg(features.join(","));
        }
        let status = cargo.status().map_err(|e| format!("cannot run cargo: {e}"))?;
        if !status.success() {
            return Err(format!(
                "the generated Rust did not compile: rustc's borrow and type checker rejected {} (generated code in {})",
                self.display,
                self.crate_dir.display()
            ));
        }
        eprintln!("danger: rustc back end {:.2} s", started.elapsed().as_secs_f64());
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
    let bin = if invocation.command == "check" { "check" } else { "native" };
    let binary = source.build(bin, &invocation.features)?;
    let mut run = Command::new(binary);
    run.args(&invocation.passthrough);
    if invocation.fine {
        run.arg("--fine");
    }
    if let Some(spec) = &invocation.spec {
        run.env("DANGER_SPEC", spec);
    }
    let status = run.status().map_err(|e| format!("cannot run {bin}: {e}"))?;
    Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
}

/// One checker run of `danger test`.
struct Run {
    mode: &'static str,
    features: Vec<String>,
    model: Option<String>,
    spec: Option<String>,
    expected: Verdict,
}

impl Run {
    fn describe(&self) -> String {
        let mut parts: Vec<String> = self.features.iter().map(|f| format!("+{f}")).collect();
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
    let mut runs = Vec::new();
    for e in &source.program.expectations {
        if e.slow && invocation.quick {
            continue;
        }
        for mode in ["coarse", "fine"] {
            runs.push(Run { mode, features: e.features.clone(), model: e.model.clone(), spec: None, expected: e.verdict.clone() });
        }
    }
    for spec in &source.program.specs {
        if !spec.invariants.is_empty() || !spec.properties.is_empty() {
            runs.push(Run { mode: "spec", features: Vec::new(), model: None, spec: Some(spec.name.clone()), expected: Verdict::Pass });
        }
    }
    let mut failures = 0;
    let mut generated_for: Option<Option<String>> = None;
    for run in &runs {
        if generated_for.as_ref() != Some(&run.model) {
            source.generate(run.model.as_deref())?;
            generated_for = Some(run.model.clone());
        }
        let binary = source.build("check", &run.features)?;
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
            found.map_or("no verdict".to_string(), |v| v.to_string()),
            started.elapsed().as_secs_f64()
        );
        if !ok {
            let tail: Vec<&str> = stdout.lines().rev().take(12).collect();
            for line in tail.into_iter().rev() {
                println!("    | {line}");
            }
        }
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
        if line.starts_with("DEADLOCK") {
            return Some(Verdict::Deadlock);
        }
        if line.starts_with("RESULT: PASS") {
            return Some(Verdict::Pass);
        }
    }
    None
}

fn declared_features(source: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut rest = source;
    while let Some(at) = rest.find("feature = \"") {
        rest = &rest[at + "feature = \"".len()..];
        if let Some(end) = rest.find('"') {
            let name = rest[..end].to_string();
            if !found.contains(&name) {
                found.push(name);
            }
        }
    }
    found
}

fn write_if_changed(path: &Path, contents: &str) -> Result<(), String> {
    if std::fs::read_to_string(path).is_ok_and(|existing| existing == contents) {
        return Ok(());
    }
    std::fs::write(path, contents).map_err(|e| format!("cannot write {}: {e}", path.display()))
}
