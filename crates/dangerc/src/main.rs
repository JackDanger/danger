mod ast;
mod backend;
mod cargo;
mod cli;
mod diag;
mod demo;
mod gen;
mod home;
mod interleave;
mod lexer;
mod model;
mod fold;
mod native;
mod reduction;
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
use backend::{Backend, Explorer, Target};
use home::Home;

struct Invocation {
    command: String,
    file: PathBuf,
    explorer: Option<Explorer>,
    variants: Vec<String>,
    model: Option<String>,
    spec: Option<String>,
    module: Option<String>,
    fine: bool,
    quick: bool,
    backend: Option<Backend>,
    target: Option<Target>,
    release: bool,
    edition: Option<String>,
    target_cpu: Option<String>,
    verdict: Option<bool>,
    trust_deps: bool,
    output: Option<PathBuf>,
    bin: Option<String>,
    lib: bool,
    selection: cargo::Selection,
    passthrough: Vec<String>,
}

fn version() -> String {
    let release = option_env!("DANGER_RELEASE_VERSION").unwrap_or("development");
    format!("Danger {release} ({} {})", std::env::consts::OS, std::env::consts::ARCH)
}

fn parse_args_from(mut args: impl Iterator<Item = String>) -> Result<Invocation, String> {
    let command = args.next().ok_or("expected a command. Run `danger --help`.")?;
    if !matches!(command.as_str(), "check" | "test" | "run" | "build" | "emit") {
        return Err(cli::unknown(&command));
    }
    let file = PathBuf::from(args.next().ok_or_else(|| format!("pass an input path. See `danger {command} --help`."))?);
    let is_cargo = cargo::manifest_of(&file).is_some();
    let direct = direct_source_of(&file);
    let rust = direct.as_ref().is_some_and(|d| !d.is_rattle) && !is_cargo;
    let is_dg = file.extension().is_some_and(|e| e == "dg");
    if command == "emit" && !is_dg {
        return Err("`danger emit` takes one .dg source file".into());
    }
    if !is_cargo && !is_dg && direct.is_none() {
        return Err(format!("{} is not a Cargo project, Rattle project or .rs, .rt or .dg file. See `danger {command} --help`.", file.display()));
    }
    if command == "test" && !is_cargo && direct.is_some() && !rust {
        return Err(format!("`danger test` takes a .dg file, .rs file or Cargo package. For Rattle use `danger check {}`.",file.display()));
    }
    let mut invocation = Invocation {
        command,
        file,
        explorer: None,
        variants: Vec::new(),
        model: None,
        spec: None,
        module: None,
        fine: false,
        quick: false,
        backend: None,
        target: None,
        release: false,
        edition: None,
        target_cpu: None,
        verdict: None,
        trust_deps: false,
        output: None,
        bin: None,
        lib: false,
        selection: cargo::Selection::default(),
        passthrough: Vec::new(),
    };
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--explorer" => invocation.explorer = Some(Explorer::parse(&args.next().ok_or("--explorer takes prototype or mir")?)?),
            "--variant" => invocation.variants.push(args.next().ok_or("--variant takes a name")?),
            "--model" => invocation.model = Some(args.next().ok_or("--model takes a name")?),
            "--spec" => invocation.spec = Some(args.next().ok_or("--spec takes a name")?),
            "--module" => invocation.module = Some(args.next().ok_or("--module takes a module path")?),
            "--fine" => invocation.fine = true,
            "--quick" => invocation.quick = true,
            "--backend" => invocation.backend = Some(Backend::parse(&args.next().ok_or("--backend takes a name")?)?),
            "--target" => invocation.target = Some(Target::parse(&args.next().ok_or("--target takes a name")?)?),
            "--release" => invocation.release = true,
            "--edition" => {
                let edition = args.next().ok_or("--edition needs a year")?;
                if !matches!(edition.as_str(), "2015" | "2018" | "2021" | "2024") {
                    return Err("--edition takes 2015, 2018, 2021 or 2024".into());
                }
                invocation.edition = Some(edition);
            }
            "--verdict" => invocation.verdict = Some(true),
            "--unproved" => invocation.verdict = Some(false),
            "--trust-deps" => invocation.trust_deps = true,
            "--target-cpu" => invocation.target_cpu = Some(args.next().ok_or("--target-cpu takes a name")?),
            "--output" => invocation.output = Some(PathBuf::from(args.next().ok_or("--output takes a path")?)),
            "--bin" => invocation.bin = Some(args.next().ok_or("--bin takes a name")?),
            "--lib" => invocation.lib = true,
            "--features" => invocation.selection.features.push(args.next().ok_or("--features takes a list")?),
            "--no-default-features" => invocation.selection.no_default_features = true,
            "--" => invocation.passthrough.extend(args.by_ref()),
            other => {
                return Err(format!("unknown option `{other}`. See `danger {} --help`.",invocation.command))
            }
        }
    }
    cli::options(&invocation, is_cargo, rust)?;
    Ok(invocation)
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
    show_timings: bool,
}

impl Source {
    fn load(file: &Path) -> Result<Source, String> {
        let text = std::fs::read_to_string(file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        let stem = sanitize_crate_name(file.file_stem().and_then(|s| s.to_str()).unwrap_or("model"));
        let display = file.display().to_string();
        let tokens = lexer::lex(&text).map_err(|e| located(&display, &text, e))?;
        let program = parser::parse(tokens).map_err(|e| located(&display, &text, e))?;
        let mut variants: Vec<String> = program.variants.iter().map(|v| v.name.clone()).collect();
        variants.sort();
        let home = Home::find()?;
        let crate_dir = home.work.join("danger").join(&stem);
        Ok(Source { display, text, stem, program, variants, crate_dir, home, show_timings: true })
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
        if self.show_timings {
            eprintln!("danger: front end {:.1} ms ({})", started.elapsed().as_secs_f64() * 1e3, self.display);
        }

        std::fs::create_dir_all(self.crate_dir.join("src")).map_err(|e| format!("cannot create {}: {e}", self.crate_dir.join("src").display()))?;
        let feature_table: String = self.variants.iter().map(|f| format!("{f} = []\n")).collect();
        let manifest = format!(
            "[package]\nname = \"dg_{}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[workspace]\n\n\
             [[bin]]\nname = \"{0}-check\"\npath = \"src/check.rs\"\n\n\
             [features]\n{feature_table}\n[dependencies]\ndanger-rt = {{ path = \"{}\" }}\n\n\
             [profile.release]\ndebug = 1\npanic = \"unwind\"\noverflow-checks = true\n\n\
             [profile.release.package.danger-rt]\noverflow-checks = false\n",
            self.stem,
            self.home.runtime().to_string_lossy().replace('\\', "\\\\").replace('"', "\\\"")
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
        let backend = invocation.backend.unwrap_or(Backend::Rustc);
        let target = invocation.target.unwrap_or_else(|| if backend == Backend::Rustc { Target::host() } else { Target::X86_64 });
        let output = invocation.output.clone().unwrap_or_else(|| {
            let variants: String = invocation.variants.iter().map(|v| format!("+{v}")).collect();
            let target_suffix = if target == Target::Aarch64 { "-aarch64" } else { "" };
            let release = if invocation.release { "-release" } else { "" };
            let suffix = if backend == Backend::Rustc { std::env::consts::EXE_SUFFIX } else { "" };
            self.home.work.join("danger-build").join(format!("{}{variants}-{}{target_suffix}{release}{suffix}", self.stem, backend.name()))
        });
        backend::Build {
            source: &self.native_source(),
            project_root: None,
            crate_name: &self.stem,
            variants: &invocation.variants,
            backend,
            target,
            release: invocation.release,
            target_cpu: invocation.target_cpu.as_deref(),
            verdict: invocation.verdict.unwrap_or_else(|| backend::verdict_by_default(backend, target, invocation.release)),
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
        if self.show_timings {
            eprintln!("danger: checker build (rustc) {:.2} s", started.elapsed().as_secs_f64());
        }
        Ok(target_dir.join("release").join(format!("{bin}{}", std::env::consts::EXE_SUFFIX)))
    }
}

/// `danger build`, `danger run`, `danger check`, and `danger test` of a Cargo package.
fn drive_cargo(invocation: &Invocation, manifest: PathBuf) -> Result<ExitCode, String> {
    match invocation.command.as_str() {
        "check" => {
            if invocation.explorer == Some(Explorer::Prototype) {
                return Err("Cargo packages use the MIR explorer; omit --explorer or pass --explorer mir".to_string());
            }
            let output = cargo::check(&cargo::CheckRequest {
                manifest,
                module: invocation.module.clone(),
                model: invocation.model.clone(),
                explore_rust: invocation.explorer == Some(Explorer::Mir),
                spec: invocation.spec.clone(),
                variants: invocation.variants.clone(),
                fine: invocation.fine,
                bin: invocation.bin.clone(),
                lib: invocation.lib,
                selection: invocation.selection.clone(),
                passthrough: invocation.passthrough.clone(),
                stream: true,
            })?;
            return Ok(ExitCode::from(output.exit_code as u8));
        }
        "test" => {
            if invocation.explorer == Some(Explorer::Prototype) {
                return Err("Cargo packages use the MIR explorer; omit --explorer or pass --explorer mir".to_string());
            }
            return test_cargo(invocation, manifest);
        }
        "build" | "run" => {}
        other => return Err(format!("danger {other} reads a .dg file; a Cargo package takes build, run, check or test")),
    }
    let backend = invocation.backend.unwrap_or(Backend::Rustc);
    let verdict = invocation.verdict.unwrap_or(false);
    if verdict && backend == Backend::Rustc {
        return Err("rustc gives no verdict: --verdict needs --backend llvm, --backend rattle-o3, or --backend rattle".to_string());
    }
    if invocation.trust_deps && !verdict {
        return Err("--trust-deps applies only with --verdict".to_string());
    }
    if !invocation.variants.is_empty() {
        return Err("a Cargo build has no variants; use --features or `danger check --variant`".to_string());
    }
    let target = invocation.target.unwrap_or(if backend == Backend::Rustc { Target::host() } else { Target::X86_64 });
    if backend == Backend::Rustc && target != Target::host() {
        return Err(format!("the rustc back end builds for this machine only, not {}", target.name()));
    }
    if target == Target::Aarch64 && matches!(backend, Backend::Rattle | Backend::RattleO3) {
        return Err(format!("the {} back end builds for x86-64 only; AArch64 needs --backend llvm", backend.name()));
    }
    if invocation.lib && (invocation.bin.is_some() || invocation.command == "run") {
        return Err("--lib builds no program, so it takes neither --bin nor run".to_string());
    }
    let request = cargo::Request {
        manifest,
        bin: invocation.bin.clone(),
        lib: invocation.lib,
        backend,
        target,
        release: invocation.release,
        verdict,
        trust_deps: invocation.trust_deps,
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
    backend::run_program(&executable, backend, target, &invocation.passthrough)
}

/// `danger test` of a Cargo package: checks every `expect` (and every `spec` with properties) in
/// each `.dg` module of the package using the fork's MIR explorer.
fn test_cargo(invocation: &Invocation, manifest: PathBuf) -> Result<ExitCode, String> {
    let package_dir = manifest.parent().map(Path::to_path_buf).unwrap_or_default();
    let modules = cargo::model_modules(&package_dir)?;
    if modules.is_empty() {
        return Err(format!("{} has no .dg models under src/. Use `danger test --cargo` for Rust tests or `danger check --explorer mir` to explore a binary.", manifest.display()));
    }
    let mut failures = 0usize;
    let mut matched = false;
    let mut total_runs = 0usize;
    for (module, path) in &modules {
        if let Some(wanted) = &invocation.module {
            let normalized = wanted.trim().trim_start_matches("crate::").trim_end_matches(".dg").replace('/', "::");
            if module != &normalized {
                continue;
            }
        }
        matched = true;
        let source = Source::load(path)?;
        let label = if module.is_empty() { "<root>" } else { module.as_str() };
        let mut runs: Vec<Run> = Vec::new();
        for e in &source.program.expectations {
            if e.slow && invocation.quick {
                continue;
            }
            runs.push(Run { mode: if invocation.fine { "fine" } else { "coarse" }, variants: e.variants.clone(), model: e.model.clone(), spec: None, expected: e.verdict.clone() });
        }
        for spec in &source.program.specs {
            if !spec.invariants.is_empty() || !spec.properties.is_empty() {
                runs.push(Run { mode: "spec", variants: Vec::new(), model: None, spec: Some(spec.name.clone()), expected: Verdict::Pass });
            }
        }
        if runs.is_empty() && source.program.expectations.is_empty() {
            runs.push(Run { mode: "coarse", variants: Vec::new(), model: None, spec: None, expected: Verdict::Pass });
        }
        for run in &runs {
            total_runs += 1;
            let started = Instant::now();
            let output = cargo::check(&cargo::CheckRequest {
                manifest: manifest.clone(),
                module: Some(module.clone()),
                model: run.model.clone(),
                explore_rust: false,
                spec: run.spec.clone(),
                variants: run.variants.clone(),
                fine: invocation.fine,
                bin: invocation.bin.clone(),
                lib: invocation.lib,
                selection: invocation.selection.clone(),
                passthrough: invocation.passthrough.clone(),
                stream: false,
            })?;
            let combined = format!("{}\n{}", output.stdout, output.stderr);
            let found = verdict_of(&combined);
            let ok = found.as_ref() == Some(&run.expected);
            if !ok {
                failures += 1;
            }
            let states = combined
                .lines()
                .find_map(|l| l.strip_prefix("RESULT: ").and_then(|r| r.split(", ").nth(1)))
                .unwrap_or_default();
            println!(
                "{:<8} {:<16} {:<24} {:<6} expected {:<22} got {:<22} {:>6.1}s  {states}",
                if ok { "ok" } else { "MISMATCH" },
                label,
                run.describe(),
                run.mode,
                run.expected.to_string(),
                found.map_or_else(|| "no verdict".to_string(), |v| v.to_string()),
                started.elapsed().as_secs_f64()
            );
            if !ok {
                for line in combined.lines().rev().take(12).collect::<Vec<_>>().into_iter().rev() {
                    println!("    | {line}");
                }
            }
        }
    }
    if !matched {
        let available = modules.iter().map(|(name, _)| if name.is_empty() { "<root>" } else { name.as_str() }).collect::<Vec<_>>().join(", ");
        return Err(format!("unknown --module. Available models: {available}"));
    }
    if total_runs == 0 {
        println!("No checks run. Remove --quick to include slow expectations.");
        return Ok(ExitCode::SUCCESS);
    }
    if failures > 0 {
        println!("{}: {failures} of {total_runs} checks mismatched", manifest.display());
        return Ok(ExitCode::from(1));
    }
    println!("{}: all {total_runs} Danger checks passed", manifest.display());
    Ok(ExitCode::SUCCESS)
}

/// A direct Rattle (`.rt`) or standalone Rust (`.rs`) build target.
struct DirectSource {
    source: PathBuf,
    project_root: Option<PathBuf>,
    crate_name: String,
    is_rattle: bool,
}

fn sanitize_crate_name(raw: &str) -> String {
    let mut name: String = raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    if !name.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_') {
        name.insert(0, '_');
    }
    name
}

fn has_sibling_sources_or_proofs(dir: &Path, skip: &Path) -> bool {
    if dir.join("proofs").is_dir() || dir.join("specs").is_dir() || dir.join("lemmas").is_dir() {
        return true;
    }
    let Ok(entries) = std::fs::read_dir(dir) else { return false };
    for entry in entries.flatten() {
        let p = entry.path();
        if p == skip {
            continue;
        }
        if p.extension().and_then(|e| e.to_str()).is_some_and(|e| matches!(e, "rt" | "dg")) {
            return true;
        }
    }
    false
}

/// Detects a Rattle crate directory (containing `src/main.rt` without a `Cargo.toml`), a `.rt`
/// file, or a standalone `.rs` file.
fn direct_source_of(path: &Path) -> Option<DirectSource> {
    if path.is_dir() {
        let entry = path.join("src").join("main.rt");
        if entry.is_file() {
            let abs_dir = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
            let crate_name = abs_dir
                .file_name()
                .and_then(|s| s.to_str())
                .map(sanitize_crate_name)
                .unwrap_or_else(|| "program".to_string());
            return Some(DirectSource {
                source: abs_dir.join("src").join("main.rt"),
                project_root: Some(abs_dir),
                crate_name,
                is_rattle: true,
            });
        }
        return None;
    }
    let ext = path.extension().and_then(|e| e.to_str())?;
    if !matches!(ext, "rt" | "rs") {
        return None;
    }
    let is_rattle = ext == "rt";
    let abs = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let stem = abs.file_stem().and_then(|s| s.to_str()).unwrap_or("program").to_string();
    // If this is `.../foo/src/main.rt`, treat `.../foo` as the crate directory so sibling modules
    // and `proofs/`/`specs/` are packed together and the crate name is `foo`.
    if is_rattle {
        if let Some(src_dir) = abs.parent() {
            if src_dir.file_name().and_then(|n| n.to_str()) == Some("src") {
                if let Some(proj) = src_dir.parent() {
                    let project_root = proj.to_path_buf();
                    let crate_name = if matches!(stem.as_str(), "main" | "lib") {
                        proj.file_name()
                            .and_then(|s| s.to_str())
                            .map(sanitize_crate_name)
                            .unwrap_or_else(|| sanitize_crate_name(&stem))
                    } else {
                        sanitize_crate_name(&stem)
                    };
                    return Some(DirectSource {
                        source: abs,
                        project_root: Some(project_root),
                        crate_name,
                        is_rattle: true,
                    });
                }
            }
        }
    }
    let project_root = if is_rattle {
        abs.parent()
            .filter(|p| has_sibling_sources_or_proofs(p, &abs))
            .map(Path::to_path_buf)
    } else {
        None
    };
    let crate_name = sanitize_crate_name(&stem);
    Some(DirectSource {
        source: abs,
        project_root,
        crate_name,
        is_rattle,
    })
}

fn drive_direct_source(invocation: &Invocation, direct: DirectSource) -> Result<ExitCode, String> {
    if invocation.model.is_some() || invocation.spec.is_some() {
        return Err("--model and --spec apply only to .dg files".into());
    }
    if invocation.command == "check" && (direct.is_rattle || invocation.explorer.is_some()) {
        if invocation.explorer == Some(Explorer::Prototype) {
            return Err("the prototype explorer checks .dg files only. For Rattle or Rust use --explorer mir.".into());
        }
        let started = Instant::now();
        let output = backend::Explore {
            source: &direct.source,
            project_root: direct.project_root.as_deref(),
            crate_name: &direct.crate_name,
            danger_model: false,
            variants: &invocation.variants,
            model: None,
            spec: None,
            fine: invocation.fine,
            passthrough: &invocation.passthrough,
            stream: true,
        }
        .run()?;
        eprintln!("danger: mir explorer {:.2} s", started.elapsed().as_secs_f64());
        return Ok(ExitCode::from(output.exit_code as u8));
    }
    let backend = match invocation.backend {
        Some(b) => b,
        None if direct.is_rattle => {
            if invocation.target == Some(Target::Aarch64) {
                Backend::Llvm
            } else if invocation.release {
                Backend::RattleO3
            } else {
                Backend::Rattle
            }
        }
        None => Backend::Rustc,
    };
    if direct.is_rattle && backend == Backend::Rustc {
        return Err("rustc cannot compile Rattle (.rt) programs; use --backend rattle, --backend rattle-o3, or --backend llvm".to_string());
    }
    if matches!(backend, Backend::Rattle | Backend::RattleO3) && invocation.target_cpu.is_some() {
        return Err("--target-cpu with Rattle sources needs --backend llvm".into());
    }
    let target = invocation.target.unwrap_or_else(|| if backend == Backend::Rustc { Target::host() } else { Target::X86_64 });
    let verdict = invocation.verdict.unwrap_or_else(|| backend::verdict_by_default(backend, target, invocation.release));
    let home = Home::find()?;
    let output = invocation.output.clone().unwrap_or_else(|| {
        let variants: String = invocation.variants.iter().map(|v| format!("+{v}")).collect();
        let target_suffix = if target == Target::Aarch64 { "-aarch64" } else { "" };
        let release = if invocation.release { "-release" } else { "" };
        let suffix = match invocation.command.as_str() {
            "check" => ".rmeta".into(),
            "test" => format!("-tests{}",std::env::consts::EXE_SUFFIX),
            _ if backend == Backend::Rustc => std::env::consts::EXE_SUFFIX.into(),
            _ => String::new(),
        };
        home.work.join("danger-build").join(format!("{}{variants}-{}{target_suffix}{release}{suffix}", direct.crate_name, backend.name()))
    });
    let options: &[&str] = match invocation.command.as_str() {
        "check" if invocation.lib => &["--emit=metadata", "--crate-type=lib"],
        "check" => &["--emit=metadata"],
        "test" => &["--test"],
        _ => &[],
    };
    backend::Build {
        source: &direct.source,
        project_root: direct.project_root.as_deref(),
        crate_name: &direct.crate_name,
        variants: &invocation.variants,
        backend,
        target,
        release: invocation.release,
        target_cpu: invocation.target_cpu.as_deref(),
        verdict,
        output: &output,
    }
    .compile(invocation.edition.as_deref().unwrap_or("2021"), options)?;
    match invocation.command.as_str() {
        "build" => {
            println!("{}", output.display());
            Ok(ExitCode::SUCCESS)
        }
        "check" => {
            eprintln!("Type check passed for {}.", invocation.file.display());
            Ok(ExitCode::SUCCESS)
        }
        _ => backend::run_program(&output, backend, target, &invocation.passthrough),
    }
}

fn drive() -> Result<ExitCode, String> {
    let mut raw = std::env::args_os().skip(1).collect::<Vec<_>>();
    if let Some(result) = cli::early(&raw)? {
        return Ok(result);
    }
    if let Some(result) = cargo::dispatch(&mut raw)? {
        return Ok(result);
    }
    let args = raw.into_iter()
        .map(|s| s.into_string().map_err(|_| "Danger source arguments must be UTF-8"))
        .collect::<Result<Vec<_>, _>>()?;
    let invocation = parse_args_from(args.into_iter())?;
    if !invocation.file.exists() {
        return Err(format!("cannot find {}", invocation.file.display()));
    }
    if let Some(output) = &invocation.output {
        if output.is_dir() {
            return Err(format!("--output needs a file name. {} is a directory.", output.display()));
        }
        if let Ok(dest) = output.canonicalize() {
            let source = direct_source_of(&invocation.file).map(|d| d.source).or_else(|| cargo::manifest_of(&invocation.file)).unwrap_or_else(|| invocation.file.clone());
            if source.canonicalize().is_ok_and(|input| input == dest) {
                return Err(format!("refusing to overwrite input {}. Choose another --output.", source.display()));
            }
        }
    }
    if let Some(manifest) = cargo::manifest_of(&invocation.file) {
        return drive_cargo(&invocation, manifest);
    }
    if let Some(direct) = direct_source_of(&invocation.file) {
        return drive_direct_source(&invocation, direct);
    }
    let source = Source::load(&invocation.file)?;
    let explorer = invocation.explorer.unwrap_or(Explorer::Prototype);
    if invocation.command == "test" {
        return match explorer {
            Explorer::Prototype => test(&source, &invocation),
            Explorer::Mir => test_mir(&source, &invocation),
        };
    }
    if invocation.command == "check" && explorer == Explorer::Mir {
        source.known_variants(&invocation.variants)?;
        if let Some(m) = &invocation.model {
            if !source.program.models.iter().any(|mc| mc.name.as_deref() == Some(m.as_str())) {
                return Err(format!("{}: no `model {m} {{ .. }}` block", source.display));
            }
        }
        if let Some(s) = &invocation.spec {
            if !source.program.specs.iter().any(|sp| sp.name == *s) {
                return Err(format!("{}: no `spec {s}`", source.display));
            }
        }
        let started = Instant::now();
        let output = backend::Explore {
            source: &invocation.file,
            project_root: None,
            crate_name: &source.stem,
            danger_model: true,
            variants: &invocation.variants,
            model: invocation.model.as_deref(),
            spec: invocation.spec.as_deref(),
            fine: invocation.fine,
            passthrough: &invocation.passthrough,
            stream: true,
        }
        .run()?;
        eprintln!("danger: mir explorer {:.2} s", started.elapsed().as_secs_f64());
        return Ok(ExitCode::from(output.exit_code as u8));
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
    if invocation.command == "run" {
        let binary = source.build_native(&invocation)?;
        let backend = invocation.backend.unwrap_or(Backend::Rustc);
        let target = invocation.target.unwrap_or_else(|| if backend == Backend::Rustc { Target::host() } else { Target::X86_64 });
        return backend::run_program(&binary, backend, target, &invocation.passthrough);
    }
    let mut run = Command::new(source.build_checker(&invocation.variants)?);
    run.args(&invocation.passthrough);
    if invocation.fine {
        run.arg("--fine");
    }
    if let Some(spec) = &invocation.spec {
        run.env("DANGER_SPEC", spec);
    }
    let status = run.status().map_err(|e| format!("cannot run the checker for {}: {e}", source.display))?;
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

/// `danger test --explorer mir`: checks every `expect` (including unwind expectations) and each
/// `spec` with properties through the Rattle fork's MIR explorer.
fn test_mir(source: &Source, invocation: &Invocation) -> Result<ExitCode, String> {
    if source.program.expectations.is_empty() {
        return Err(format!(
            "{} states no `expect` line, so `danger test` has nothing to compare. Add one per variant at the end of the file, such as `expect [] => pass;`, or run `danger check`",
            source.display
        ));
    }
    let mut runs = Vec::new();
    let mode = if invocation.fine { "fine" } else { "mir" };
    for e in &source.program.expectations {
        if e.slow && invocation.quick {
            continue;
        }
        runs.push(Run {
            mode,
            variants: e.variants.clone(),
            model: e.model.clone(),
            spec: None,
            expected: e.verdict.clone(),
        });
    }
    for spec in &source.program.specs {
        if !spec.invariants.is_empty() || !spec.properties.is_empty() {
            runs.push(Run {
                mode: "spec",
                variants: Vec::new(),
                model: None,
                spec: Some(spec.name.clone()),
                expected: Verdict::Pass,
            });
        }
    }
    let mut failures = 0;
    for run in &runs {
        source.known_variants(&run.variants)?;
        let started = Instant::now();
        let output = backend::Explore {
            source: &invocation.file,
            project_root: None,
            crate_name: &source.stem,
            danger_model: true,
            variants: &run.variants,
            model: run.model.as_deref(),
            spec: run.spec.as_deref(),
            fine: invocation.fine,
            passthrough: &invocation.passthrough,
            stream: false,
        }
        .run()?;
        let combined = format!("{}\n{}", output.stdout, output.stderr);
        let found = verdict_of(&combined);
        let ok = found.as_ref() == Some(&run.expected);
        if !ok {
            failures += 1;
        }
        let states = combined
            .lines()
            .find_map(|l| l.strip_prefix("RESULT: ").and_then(|r| r.split(", ").nth(1)))
            .unwrap_or_default();
        println!(
            "{:<8} {:<34} {:<6} expected {:<24} got {:<24} {:>6.1}s  {states}",
            if ok { "ok" } else { "MISMATCH" },
            run.describe(),
            run.mode,
            run.expected.to_string(),
            found.map_or_else(
                || if combined.contains("RESULT: INCOMPLETE") { "incomplete".to_string() } else { "no verdict".to_string() },
                |v| v.to_string(),
            ),
            started.elapsed().as_secs_f64()
        );
        if !ok {
            let tail: Vec<&str> = combined.lines().rev().take(12).collect();
            for line in tail.into_iter().rev() {
                println!("    | {line}");
            }
        }
    }
    if failures > 0 {
        println!("{}: {failures} mismatches", source.display);
        return Ok(ExitCode::from(1));
    }
    println!("{}: every expectation holds in the MIR explorer", source.display);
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
                let name = name.split(' ').next().unwrap_or_default();
                let name = name.split(',').next().unwrap_or_default();
                let name = name.rsplit("::").next().unwrap_or(name);
                let stripped = name
                    .strip_prefix("__dg_invariant__")
                    .or_else(|| name.strip_prefix("__dg_from__"))
                    .or_else(|| name.strip_prefix("__dg_to__"))
                    .or_else(|| name.strip_prefix("__dg_refines_map__"));
                let name = match stripped {
                    Some(s) => match s.rsplit_once("__") {
                        Some((base, suffix)) if !suffix.is_empty() && suffix.chars().all(|c| c.is_ascii_digit()) => base,
                        _ => s,
                    },
                    None => name,
                };
                return Some(Verdict::Violates(name.to_string()));
            }
        }
        if line.starts_with("BARRIER ABORT") {
            return Some(Verdict::Barrier);
        }
        if line.starts_with("OVERFLOW") || line.contains("with overflow") || line.contains("Overflow") || line.contains("overflowed") {
            return Some(Verdict::Overflow);
        }
        if line.starts_with("ASSERTION FAILED") || line.contains("panicked at") || line.starts_with("Panic") {
            return Some(Verdict::Assertion);
        }
        if line.starts_with("DEADLOCK") || line.starts_with("BLOCKED FOREVER") || line.contains("deadlocked") {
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
