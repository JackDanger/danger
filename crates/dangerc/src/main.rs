mod alone;
mod apart;
mod arm64_validate;
mod array_ref;
mod ast;
mod audit;
mod aux_int;
mod backend;
mod cargo;
mod checker_cache;
mod claims;
mod cli;
mod compiler;
mod cone;
mod daemon;
mod deprecations;
mod diag;
mod win64_validate;
mod diagnose;
mod discipline;
mod host_emit;
mod trace_check;
mod downstream;
mod endless;
mod demo;
mod formal;
mod gen;
mod go;
mod hidden;
mod imports;
mod home;
mod helpers;
mod hosted;
mod inline;
mod interleave;
mod interpret;
mod lexer;
mod lint;
mod coverage;
mod component;
mod requirements;
mod verdict;
mod codes;
#[cfg(test)]
mod commit_files;
mod digest;
mod slice;
mod fresh;
mod messages;
mod model;
mod moments;
mod once;
mod facts;
mod flow;
mod gates;
mod fields;
mod fold;
mod native;
mod native_cache;
mod reduction;
mod records;
mod names;
mod trace_history;
mod trace_replay;
mod abi;
mod cabi;
mod relaxed;
mod rename;
mod repeat_payload;
mod single_slot;
mod ops;
mod parser;
mod plan;
mod predicates;
mod positions;
mod protect_specs;
mod quick;
mod scopes;
mod search;
mod sema;
mod spec_proof;
mod protect;
mod staticlib;
mod statics;
mod sugar;
mod suite;
mod symmetry;
mod unpack;
mod vacuity;
mod covered;
mod alike;
#[cfg(test)]
mod tests;

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use ast::{Program, Verdict};
use backend::{Backend, Explorer, Target};
use home::Home;

#[derive(Clone, Default)]
struct Invocation {
    command: String,
    file: PathBuf,
    explorer: Option<Explorer>,
    variants: Vec<String>,
    model: Option<String>,
    spec: Option<String>,
    trace: Option<PathBuf>,
    module: Option<String>,
    fine: bool,
    quick: bool,
    list: bool,
    json: bool,
    /// `--quiet-mir`: the MIR explorer's stderr beats are not wanted this run.
    quiet_mir: bool,
    verbose: bool,
    watch: bool,
    on_host: bool,
    rattle_deps: bool,
    backend: Option<Backend>,
    fast: bool,
    native: bool,
    target: Option<Target>,
    release: bool,
    edition: Option<String>,
    target_cpu: Option<String>,
    verdict: Option<bool>,
    machine: Option<backend::Machine>,
    trust_deps: bool,
    output: Option<PathBuf>,
    bin: Option<String>,
    bench: Option<String>,
    lib: bool,
    /// `--libc musl`: a `--lib` archive for musl instead of glibc.
    libc: Option<String>,
    selection: cargo::Selection,
    passthrough: Vec<String>,
    arch: Option<formal::MemoryModel>,
    optimize: bool,
    prove: bool,
    dual_kernel: bool,
    strict: bool,
    /// `--protect-specs <git-ref>`: fail if claims/specs were weakened relative to `<git-ref>`.
    protect_specs: Option<String>,
    /// `--receipt <file.json>`: emit a tamper-evident verification proof receipt.
    receipt: Option<PathBuf>,
    /// `danger emit --functions`: the program's own Rust items alone.
    functions: bool,
    /// `danger emit --records rust|cpp`: the layout of every `record`, for code outside Danger.
    records: Option<String>,
    /// `--namespace NAME`: the C++ namespace of `emit --records cpp` and `emit --abi cpp`.
    namespace: Option<String>,
    /// `danger emit --abi rust|cpp`: `records` holds the language, and the file has every constant too.
    abi: bool,
    /// `--prod FILE` of `emit --abi`: the production values of the shape's constants.
    prod: Option<PathBuf>,
    /// `--enum PREFIX` of `emit --abi`: group `PREFIX_*` integer constants as a `codes` family.
    enum_prefixes: Vec<String>,
    /// `--check FILE` of `emit --functions|--records|--abi`: compare FILE with a fresh emit, write nothing.
    check: Option<PathBuf>,
    /// `danger build --functions --emit obj|staticlib`: what the freestanding C ABI build writes.
    emit_kind: Option<cabi::Emit>,
    /// `--prefix P` of `build --functions`: what each exported C name starts with.
    prefix: Option<String>,
    /// `--export a,b` of `build --functions`: the functions to export, instead of every `pub fn`.
    exports: Option<Vec<String>>,
    /// `--panic trap|refuse` of `build --functions`.
    refuse_panics: Option<bool>,
    /// `--tests cpp|rust` of `emit --functions`: a test of each function over a finite domain.
    tests: Option<String>,
}

impl Invocation {
    // --by-replay still searches all schedules, rebuilding each from its picks.
    fn scripted_replay(&self) -> bool {
        self.passthrough.iter().any(|s| s == "--replay" || s.starts_with("--replay="))
    }
}

/// The claims that `danger check --only` names: the search judges these and the built-in ones.
static ONLY: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();

/// `program` with only the declared claims that `only` names, its own and its specs'. A spec's claim
/// may be named `SPEC.CLAIM`, as an `expect` names it, or by its name alone.
fn keep_only(program: &mut Program, only: &[String]) -> Result<(), String> {
    const BUILT_IN: [&str; 4] = ["panic", "overflow", "deadlock", "leak"];
    let mut declared: Vec<String> = program.invariants.iter().chain(&program.lemmas).chain(&program.transitions).map(|c| c.name.clone()).collect();
    declared.extend(program.properties.iter().map(|p| p.name.clone()));
    for spec in &program.specs {
        let names = spec.invariants.iter().chain(&spec.lemmas).map(|c| &c.name).chain(spec.properties.iter().map(|p| &p.name));
        declared.extend(names.flat_map(|c| [c.clone(), format!("{}.{c}", spec.name)]));
    }
    if let Some(name) = only.iter().find(|n| !declared.contains(n) && !BUILT_IN.contains(&n.as_str())) {
        let all: Vec<String> = declared.iter().map(String::as_str).filter(|c| !c.contains('.')).chain(BUILT_IN).map(|c| format!("`{c}`")).collect();
        return Err(format!("--only {name}: no claim has that name; the claims are {}, and a spec's claim may also be named `SPEC.CLAIM`", all.join(", ")));
    }
    let kept = |name: &str| only.iter().any(|n| n == name);
    program.invariants.retain(|c| kept(&c.name));
    program.lemmas.retain(|c| kept(&c.name));
    program.transitions.retain(|c| kept(&c.name));
    program.properties.retain(|p| kept(&p.name));
    for spec in &mut program.specs {
        let of = format!("{}.", spec.name);
        let kept = |name: &str| kept(name) || kept(&format!("{of}{name}"));
        spec.invariants.retain(|c| kept(&c.name));
        spec.lemmas.retain(|c| kept(&c.name));
        spec.properties.retain(|p| kept(&p.name));
    }
    // An `expect` is for `danger test`, and may name a claim that is left out.
    program.expectations.clear();
    program.acceptances.retain(|a| kept(&a.claim) || BUILT_IN.contains(&a.claim.as_str()));
    Ok(())
}

fn version() -> String {
    let release = match (option_env!("DANGER_RELEASE_VERSION"), option_env!("DANGER_COMMIT")) {
        (Some(release), _) => release.to_owned(),
        (None, Some(commit)) => format!("development {commit}"),
        (None, None) => "development".to_owned(),
    };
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
        return Err(format!("{} is not a Cargo project, Go project, Rattle project or .rs, .go, .rt or .dg file. See `danger {command} --help`.", file.display()));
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
        trace: None,
        module: None,
        fine: false,
        quick: false,
        list: false,
        json: false,
        quiet_mir: false,
        verbose: false,
        watch: false,
        on_host: false,
        rattle_deps: false,
        backend: None,
        fast: false,
        native: false,
        target: None,
        release: false,
        edition: None,
        target_cpu: None,
        verdict: None,
        machine: None,
        trust_deps: false,
        output: None,
        bin: None,
        bench: None,
        lib: false,
        libc: None,
        selection: cargo::Selection::default(),
        passthrough: Vec::new(),
        arch: None,
        optimize: false,
        prove: false,
        dual_kernel: false,
        strict: false,
        protect_specs: None,
        receipt: None,
        functions: false,
        records: None,
        namespace: None,
        abi: false,
        prod: None,
        enum_prefixes: Vec::new(),
        check: None,
        emit_kind: None,
        prefix: None,
        exports: None,
        refuse_panics: None,
        tests: None,
    };
    let mut only: Vec<String> = Vec::new();
    let mut functions = false;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--explorer" => invocation.explorer = Some(Explorer::parse(&args.next().ok_or("--explorer takes prototype or mir")?)?),
            "--variant" => invocation.variants.push(args.next().ok_or("--variant takes a name")?),
            "--model" => invocation.model = Some(args.next().ok_or("--model takes a name")?),
            "--spec" => invocation.spec = Some(args.next().ok_or("--spec takes a name")?),
            "--only" => only.push(args.next().ok_or("--only takes the name of a claim")?),
            "--functions" => functions = true,
            "--tests" => {
                let lang = args.next().ok_or("--tests takes cpp or rust")?;
                if !matches!(lang.as_str(), "rust" | "cpp") {
                    return Err(format!("--tests takes cpp or rust, not `{lang}`"));
                }
                invocation.tests = Some(lang);
            }
            "--emit" => invocation.emit_kind = Some(cabi::Emit::parse(&args.next().ok_or("--emit takes obj or staticlib")?)?),
            "--panic" => {
                invocation.refuse_panics = Some(match args.next().as_deref() {
                    Some("trap") => false,
                    Some("refuse") => true,
                    _ => return Err("--panic takes trap or refuse".into()),
                })
            }
            "--prefix" => invocation.prefix = Some(args.next().ok_or("--prefix takes what each exported C name starts with")?),
            "--export" => invocation
                .exports
                .get_or_insert_with(Vec::new)
                .extend(args.next().ok_or("--export takes the names of functions, such as f,g")?.split(',').map(str::trim).filter(|n| !n.is_empty()).map(str::to_owned)),
            "--records" => {
                let lang = args.next().ok_or("--records takes rust or cpp")?;
                if !matches!(lang.as_str(), "rust" | "cpp") {
                    return Err(format!("--records takes rust or cpp, not `{lang}`"));
                }
                if invocation.records.replace(lang).is_some() {
                    return Err("give one of --records and --abi".into());
                }
            }
            "--abi" => {
                let lang = args.next().ok_or("--abi takes rust or cpp")?;
                if !matches!(lang.as_str(), "rust" | "cpp") {
                    return Err(format!("--abi takes rust or cpp, not `{lang}`"));
                }
                if invocation.records.replace(lang).is_some() {
                    return Err("give one of --records and --abi".into());
                }
                invocation.abi = true;
            }
            "--check" => invocation.check = Some(PathBuf::from(args.next().ok_or("--check takes the file to compare with a fresh emit")?)),
            "--prod" => invocation.prod = Some(PathBuf::from(args.next().ok_or("--prod takes a file of the production values of the shape's constants")?)),
            "--enum" => invocation.enum_prefixes.push(args.next().ok_or("--enum takes a constant prefix, such as PROC or K")?),
            "--namespace" => invocation.namespace = Some(args.next().ok_or("--namespace takes a C++ namespace")?),
            "--trace" => {
                invocation.trace = Some(PathBuf::from(args.next().ok_or("--trace takes the path of an observed trace file")?))
            }
            "--module" => invocation.module = Some(args.next().ok_or("--module takes a module path")?),
            "--fine" => invocation.fine = true,
            "--quick" => invocation.quick = true,
            "--list" => invocation.list = true,
            "--verbose" => invocation.verbose = true,
            "--quiet-mir" => invocation.quiet_mir = true,
            "--watch" => invocation.watch = true,
            "--json" | "--brief" | "--sarif" => invocation.json = true,
            "--on-host" => invocation.on_host = true,
            "--backend" | "--codegen" => {
                invocation.backend = Some(Backend::parse(&args.next().ok_or("--backend/--codegen takes a name")?)?);
            }
            "--fast" => invocation.fast = true,
            "--native" => invocation.native = true,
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
            "--machine" => {
                let value = args.next().ok_or("--machine takes acquire-release or weak")?;
                invocation.machine = Some(backend::Machine::parse(&value)?);
            }
            "--trust-deps" => invocation.trust_deps = true,
            "--target-cpu" => invocation.target_cpu = Some(args.next().ok_or("--target-cpu takes a name")?),
            "--output" => invocation.output = Some(PathBuf::from(args.next().ok_or("--output takes a path")?)),
            "--bin" => invocation.bin = Some(args.next().ok_or("--bin takes a name")?),
            "--bench" => invocation.bench = Some(args.next().ok_or("--bench takes a name")?),
            "--lib" => invocation.lib = true,
            "--libc" => invocation.libc = Some(args.next().filter(|l| l == "gnu" || l == "musl").ok_or("--libc takes gnu or musl")?),
            "--rattle-deps" => invocation.rattle_deps = true,
            "--features" => invocation.selection.features.push(args.next().ok_or("--features takes a list")?),
            "--no-default-features" => invocation.selection.no_default_features = true,
            "--all-features" => invocation.selection.all_features = true,
            "--locked" => invocation.selection.locked = true,
            "--offline" => invocation.selection.offline = true,
            "--frozen" => {
                invocation.selection.locked = true;
                invocation.selection.offline = true;
            }
            "--arch" => {
                let value = args.next().ok_or("--arch takes x86_64, aarch64, rc11, ptx, or spirv")?;
                invocation.arch = Some(
                    formal::MemoryModel::parse(&value)
                        .ok_or_else(|| format!("unknown memory model `{value}` (expected x86_64, aarch64, rc11, ptx, or spirv)"))?,
                );
            }
            "--memory-model" => {
                let value = args.next().ok_or("--memory-model takes x86_64, aarch64, rc11, ptx, spirv, acquire-release, or weak")?;
                if let Ok(machine) = backend::Machine::parse(&value) {
                    invocation.machine = Some(machine);
                } else if let Some(model) = formal::MemoryModel::parse(&value) {
                    invocation.arch = Some(model);
                } else {
                    return Err(format!(
                        "unknown memory model `{value}` (expected x86_64, aarch64, rc11, ptx, spirv, acquire-release, or weak)"
                    ));
                }
            }
            "--optimize" | "--synthesize-orderings" => invocation.optimize = true,
            "--prove" => invocation.prove = true,
            "--dual-kernel" => invocation.dual_kernel = true,
            "--strict" => invocation.strict = true,
            "--protect-specs" => {
                invocation.protect_specs = Some(args.next().ok_or("--protect-specs takes a git ref")?);
            }
            "--receipt" => {
                invocation.receipt = Some(PathBuf::from(args.next().ok_or("--receipt takes a file path")?));
            }
            "--" => invocation.passthrough.extend(args.by_ref()),
            other => {
                return Err(format!("unknown option `{other}`. See `danger {} --help`.",invocation.command))
            }
        }
    }
    // A test plan must never claim coarse coverage for a checker run
    // with a forwarded --fine flag. Rust's test harness owns its own argv.
    if (is_dg || is_cargo || direct.as_ref().is_some_and(|d| d.is_rattle))
        && matches!(invocation.command.as_str(), "check" | "test")
        && invocation.passthrough.iter().any(|flag| flag == "--fine")
    {
        invocation.fine = true;
        invocation.passthrough.retain(|flag| flag != "--fine");
    }
    if (invocation.arch.is_some() || invocation.optimize || invocation.strict)
        && (invocation.command != "check" || !(is_dg || is_cargo))
    {
        return Err("formal analysis options require `danger check` on a .dg model".into());
    }
    if functions {
        if !matches!(invocation.command.as_str(), "emit" | "build") || (invocation.command == "build" && !is_dg) {
            return Err("--functions goes with `danger emit FILE.dg` or `danger build FILE.dg`".into());
        }
        invocation.functions = true;
    }
    if invocation.tests.is_some() && !(functions && invocation.command == "emit") {
        return Err("--tests goes with `danger emit FILE.dg --functions`".into());
    }
    let prefix_of_tests = invocation.tests.is_some() && invocation.exports.is_none() && invocation.emit_kind.is_none() && invocation.refuse_panics.is_none();
    if (invocation.emit_kind.is_some() || invocation.prefix.is_some() || invocation.exports.is_some() || invocation.refuse_panics.is_some()) && !(functions && invocation.command == "build") && !prefix_of_tests {
        return Err("--emit, --prefix, --export and --panic go with `danger build FILE.dg --functions`".into());
    }
    if functions && invocation.command == "build" && (invocation.on_host || invocation.backend.is_some_and(|b| b != Backend::Rustc) || invocation.libc.is_some() || invocation.check.is_some()) {
        return Err("`danger build --functions` compiles with rustc on this machine, for no libc: drop --on-host, --backend, --libc and --check".into());
    }
    if (invocation.records.is_some() || invocation.namespace.is_some()) && (invocation.command != "emit" || functions) {
        return Err("--records and --abi go with `danger emit FILE.dg`, without --functions".into());
    }
    if invocation.namespace.is_some() && invocation.records.as_deref() != Some("cpp") {
        return Err("--namespace goes with `--records cpp` or `--abi cpp`".into());
    }
    if invocation.check.is_some() && (invocation.command != "emit" || !(functions || invocation.records.is_some()) || invocation.output.is_some()) {
        return Err("--check FILE goes with `danger emit FILE.dg --functions`, `--records` or `--abi`, without -o".into());
    }
    if invocation.prod.is_some() && !invocation.abi {
        return Err("--prod goes with `danger emit FILE.dg --abi rust|cpp` (and with `danger lint`)".into());
    }
    if !invocation.enum_prefixes.is_empty() && !invocation.abi {
        return Err("--enum goes with `danger emit FILE.dg --abi rust|cpp`".into());
    }
    if !only.is_empty() {
        if invocation.command == "test" {
            return Err("--only: `danger test` runs every `expect`; check one claim with `danger check FILE.dg --only CLAIM` (a spec's as `SPEC.CLAIM`), or prove one with `danger prove FILE.dg --only CLAIM`".into());
        }
        if invocation.command != "check" || !is_dg {
            return Err("--only takes `danger check` on a .dg file; `danger prove --only` proves one claim".into());
        }
        if invocation.prove {
            return Err("--only with --prove: run `danger prove FILE.dg --only CLAIM`, which proves that claim alone".into());
        }
        let _ = ONLY.set(only);
    }
    if invocation.dual_kernel && !invocation.prove {
        return Err("--dual-kernel requires --prove (or `danger prove --dual-kernel`)".into());
    }
    if invocation.prove {
        let builds = matches!(invocation.command.as_str(), "build" | "run");
        let is_rs = invocation.file.extension().is_some_and(|e| e == "rs");
        if !(invocation.command == "check" && (is_dg || is_rs || is_cargo) || builds && is_dg) {
            return Err("--prove requires `danger check` on a .dg/.rs file or a Cargo package with .dg models, or `danger build` or `danger run` on a .dg file".into());
        }
        if invocation.trace.is_some() {
            return Err("--prove proves every schedule; a recorded trace replays one. Run them separately.".into());
        }
        // A forwarded option must not select another program or bypass checking.
        let mut flags = invocation.passthrough.iter().filter(|_| !builds);
        while let Some(flag) = flags.next() {
            match flag.as_str() {
                "--no-liveness" | "--no-symmetry" | "--strict-vacuity" => {}
                "--allow-slow-storage" => {}
                "--max-states" | "--preemptions" if flags.next().is_some_and(|n| n.parse::<usize>().is_ok()) => {}
                _ => return Err(format!("unsupported explorer argument `{flag}` with --prove")),
            }
        }
    }
    if invocation.trace.is_some() {
        if invocation.command != "check" || !is_dg {
            return Err("--trace replays one observed schedule with the local explorer: run `danger check model.dg --trace TRACE`".into());
        }
        if invocation.explorer == Some(Explorer::Mir) {
            return Err("--trace replays a schedule with the local explorer; the MIR explorer takes --replay scripts".into());
        }
    }
    cli::options(&invocation, is_cargo, rust)?;
    Ok(invocation)
}

/// Ends quietly, as other commands do, when whoever reads the output stops reading: `danger check F | head`.
fn stop_with_the_reader() {
    let report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |panic| {
        let said = panic.payload_as_str().unwrap_or_default();
        if said.starts_with("failed printing to std") && said.contains("Broken pipe") {
            std::process::exit(141);
        }
        report(panic);
    }));
}

fn main() -> ExitCode {
    danger_rt::lifeline::stand_guard();
    stop_with_the_reader();
    // Every checker this run starts ends when it does (danger_rt::lifeline).
    danger_rt::lifeline::hold();
    let mut args = std::env::args_os().skip(1);
    let all: Vec<String> = std::env::args_os().skip(1).map(|a| a.to_string_lossy().into_owned()).collect();
    if let Some(code) = with_defines(&all) {
        return code;
    }
    // Each thread of a proof search has a solver, whose lists grow and go. The allocator kept a gigabyte of them.
    if all.first().is_some_and(|command| command == "prove") {
        danger_rt::check::give_back_blocks_over(1 << 20);
    }
    let gated = matches!(all.first().map(String::as_str), Some("check" | "prove")) && all.iter().take_while(|a| *a != "--").any(|a| a == "--gates");
    let done = if verified_codegen::requested(&all) {
        verified_codegen::run()
    } else if let Some(code) = component::refused_checks(&all) {
        Ok(code)
    } else if gated && verdict::asked(&all) {
        Err("--verdict and --gates do not go together: a gate's answer is already its verdict".into())
    } else if gated {
        gates::run(all)
    } else if verdict::asked(&all) {
        verdict::run(all)
    } else if all.first().map(String::as_str) == Some("z3") && !all.iter().any(|a| matches!(a.as_str(), "-h" | "--help")) {
        formal::control::solver::z3_dg::cli_main(&all[1..]).map(|()| ExitCode::SUCCESS)
    } else if std::env::args().nth(1).is_some_and(|command| command == interpret::CHECK) {
        let rest: Vec<String> = std::env::args().skip(2).collect();
        interpret::check(&rest).map(|()| ExitCode::SUCCESS)
    } else if args.next().is_some_and(|command| command == interpret::COMMAND) {
        let rest: Vec<String> = args.map(|arg| arg.to_string_lossy().into_owned()).collect();
        interpret::main(&rest).map(|()| ExitCode::SUCCESS)
    } else {
        drive()
    };
    match done {
        Ok(code) => code,
        Err(message) => {
            cli::report::error(&message);
            ExitCode::from(cli::report::INVALID)
        }
    }
}

/// `-D NAME=VALUE` (or `-DNAME=VALUE`), before any `--`, sets a param of the file for one run of
/// any command. The settings go in [`imports::DEFINES`], where every reading of the file takes them
/// (so a checker's cache and digest see them too), and danger runs again without them.
fn with_defines(all: &[String]) -> Option<ExitCode> {
    let mut rest: Vec<&String> = Vec::with_capacity(all.len());
    let mut defines: Vec<String> = Vec::new();
    let mut it = all.iter();
    while let Some(arg) = it.next() {
        if arg == "--" {
            rest.push(arg);
            rest.extend(it.by_ref());
            break;
        }
        if arg == "-D" {
            let Some(value) = it.next() else {
                cli::report::error("-D takes NAME=VALUE");
                return Some(ExitCode::from(cli::report::INVALID));
            };
            defines.push(value.clone());
        } else if let Some(value) = arg.strip_prefix("-D").filter(|v| !v.is_empty()) {
            defines.push(value.to_owned());
        } else {
            rest.push(arg);
        }
    }
    if defines.is_empty() {
        return None;
    }
    if let Some(bad) = defines.iter().find(|d| !d.split_once('=').is_some_and(|(n, v)| !n.trim().is_empty() && !v.trim().is_empty())) {
        cli::report::error(&format!("-D takes NAME=VALUE, not `{bad}`"));
        return Some(ExitCode::from(cli::report::INVALID));
    }
    let mut lines: Vec<String> = std::env::var(imports::DEFINES).map(|v| v.lines().map(str::to_owned).collect()).unwrap_or_default();
    lines.extend(defines);
    let exe = std::env::current_exe().ok()?;
    let status = std::process::Command::new(exe).args(rest).env(imports::DEFINES, lines.join("\n")).status();
    Some(match status {
        Ok(status) => ExitCode::from(status.code().map_or(1, |c| c as u8)),
        Err(e) => {
            cli::report::error(&format!("cannot run danger again with the -D settings: {e}"));
            ExitCode::from(cli::report::INVALID)
        }
    })
}

/// A compile error as `FILE:LINE: MESSAGE`, followed by the line it names.
/// A stamp line without a date, if it carries one: the rest of the line must agree.
fn stampless(line: &str) -> String {
    line.split("; ").filter(|part| !part.starts_with("date ")).collect::<Vec<_>>().join("; ")
}

fn located(display: &str, text: &str, error: diag::Error) -> String {
    let mut message = format!("{display}:{}: {}", error.line, error.message);
    let line = (error.line as usize).checked_sub(1).and_then(|n| text.lines().nth(n)).filter(|l| !l.trim().is_empty());
    if let Some(line) = line {
        message.push_str(&format!("\n  {:>4} | {}", error.line, line.trim_end()));
    }
    message.push_str("\n  The language on one page: danger help language");
    message
}

struct Generated {
    native: Option<String>,
    checker: String,
    weak: bool,
}

/// How long an unoptimized program runs before the optimizer would have been worth its time.
const LONG_RUN: std::time::Duration = std::time::Duration::from_secs(1);

/// Whether the program matters less than how soon it starts.
fn wanted_at_once(invocation: &Invocation, backend: Backend) -> bool {
    invocation.command == "run" && backend == Backend::Rustc && !invocation.release && invocation.output.is_none()
}

/// Leaves a hint for the next run once this one has gone on for [`LONG_RUN`], even if it never ends.
/// Losing the hint costs time and nothing else.
fn remember_if_long(hint: PathBuf) {
    std::thread::spawn(move || {
        std::thread::sleep(LONG_RUN);
        let _ = std::fs::write(hint, "");
    });
}

const CHECKER_PROFILE: &str =
    "[profile.release]\ndebug = 1\npanic = \"unwind\"\noverflow-checks = true\n\n\
     [profile.release.package.danger-rt]\noverflow-checks = false\n";

/// How well the model in a checker is compiled. What it answers is the same.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tier {
    /// Built several times sooner, and slow to explore.
    Quick,
    Optimized,
}

/// The program that `text` in the place of `file` declares.
fn parsed(text: &str, file: &Path) -> diag::Result<Program> {
    parser::parse(imports::resolve(lexer::lex(text)?, file)?)
}

/// A parsed `.dg` file and where its generated crate lives.
#[derive(Clone)]
struct Source {
    file: PathBuf,
    display: String,
    text: String,
    stem: String,
    program: Program,
    variants: Vec<String>,
    crate_dir: PathBuf,
    key: String,
    home: Home,
    show_timings: bool,
    facts: facts::Facts,
    /// `danger build FILE.dg --lib`: the native program is a library that a host links.
    lib: bool,
    quiet_stderr: bool,
}

impl Source {
    /// Which `danger` emitted a file, and from what: the SHA-256 of this binary and of the input,
    /// and of the input with what its `use` lines take from other files, when it takes any.
    fn stamp(&self) -> String {
        let binary = std::env::current_exe().map_err(|e| e.to_string()).and_then(|exe| cli::toolchain::sha256_file(&exe)).unwrap_or_else(|why| format!("unknown ({why})"));
        let input = cli::toolchain::sha256_bytes(self.text.as_bytes());
        let semantic = digest::semantic(&self.text, &self.file).unwrap_or_else(|why| format!("unknown ({why})"));
        let used = lexer::lex(&self.text).ok().and_then(|tokens| {
            let resolved = imports::resolve(tokens.clone(), &self.file).ok()?;
            (lexer::render(&resolved) != lexer::render(&tokens)).then(|| format!("; with its `use`d items, sha256 {}", cli::toolchain::sha256_bytes(lexer::render(&resolved).as_bytes())))
        });
        format!("{} binary sha256 {binary}; input {} sha256 {input}{}; semantic sha256 {semantic}", version(), self.display, used.unwrap_or_default())
    }

    fn load(file: &Path) -> Result<Source, String> {
        let text = std::fs::read_to_string(file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        Source::of_text(file, text)
    }

    /// The source `text`, as if `file` held it.
    fn of_text(file: &Path, text: String) -> Result<Source, String> {
        let stem = sanitize_crate_name(file.file_stem().and_then(|s| s.to_str()).unwrap_or("model"));
        let display = file.display().to_string();
        let mut program = parsed(&text, file).map_err(|e| located(&display, &text, e))?;
        deprecations::record(&display, &program.deprecations);
        discipline::record(&display, &program);
        if let Some(only) = ONLY.get() {
            keep_only(&mut program, only).map_err(|why| format!("{display}: {why}"))?;
        }
        let mut variants: Vec<String> = program.variants.iter().map(|v| v.name.clone()).collect();
        variants.sort();
        let home = Home::find()?;
        let key = home::source_key(file);
        let crate_dir = home.work.join("danger").join(format!("{stem}-{key}"));
        Ok(Source { file: file.to_owned(), display, text, stem, program, variants, crate_dir, key, home, show_timings: true, facts: facts::Facts::default(), lib: false, quiet_stderr: false })
    }

    /// Run the same validation for a standalone file and a batch of package models.
    fn lower(&self, model: Option<&str>, native: bool) -> Result<Generated, String> {
        self.generated(model, native, false)
    }

    fn generated(&self, model: Option<&str>, native: bool, marked: bool) -> Result<Generated, String> {
        let located = |e: diag::Error| located(&self.display, &self.text, e);
        let started = Instant::now();
        self.program.check_inlined().map_err(located)?;
        let program = helpers::with_sources(&self.program, &self.file).map_err(located)?;
        let native_program = program.for_build(ast::Only::Native);
        let (native_symbols, _) = sema::analyze(&native_program).map_err(located)?;
        let native_rs = native.then(|| {
            let generate = || native::standalone(&native_program, &native_symbols, &self.facts, &self.stem, self.lib);
            if marked { lexer::with_line_marks(generate) } else { generate() }
        });
        let mut model_program = program.for_search();
        let constraints = model_program.apply_model(model).map_err(located)?;
        let (symbols, infos) = sema::analyze_for_search(&mut model_program).map_err(located)?;
        let generate = || model::generate(&model_program, &symbols, &infos, &constraints, &self.stem);
        let model_rs = if marked { lexer::with_line_marks(generate) } else { generate() }.map_err(located)?;
        if self.show_timings && !marked {
            eprintln!("danger: front end {:.1} ms ({})", started.elapsed().as_secs_f64() * 1e3, self.display);
        }

        Ok(Generated { native: native_rs, checker: model_rs, weak: symbols.weak_orderings() })
    }

    fn checker_package(&self, name: &str, bin: &str) -> String {
        let features: String = self.variants.iter().map(|f| format!("{f} = []\n")).collect();
        let runtime = self.home.runtime().to_string_lossy().replace('\\', "\\\\").replace('"', "\\\"");
        format!(
            "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n\
             [[bin]]\nname = \"{bin}\"\npath = \"src/check.rs\"\n\n\
             [features]\n{features}\n[dependencies]\ndanger-rt = {{ path = \"{runtime}\" }}\n\n"
        )
    }

    /// Write a standalone crate with both the native and model builds.
    fn generate(&self, model: Option<&str>, backend: Backend) -> Result<bool, String> {
        let generated = self.lower(model, true)?;
        let src = self.crate_dir.join("src");
        std::fs::create_dir_all(&src).map_err(|e| format!("cannot create {}: {e}", src.display()))?;
        let package = self.checker_package(&format!("dg_{}", self.stem), &format!("{}-{}-check", self.stem, self.key));
        let manifest = format!("{package}[workspace]\n\n{CHECKER_PROFILE}");
        write_if_changed(&self.crate_dir.join("Cargo.toml"), &manifest)?;
        let native = generated.native.expect("native lowering requested");
        // rustc refuses the attribute, and unwinds without it.
        let asks = self.program.unwinds && backend != Backend::Rustc;
        let native = crate::staticlib::unsafe_exports(&native);
        write_if_changed(&self.native_source(), &if asks { format!("#![panic(unwind)] {native}") } else { native })?;
        write_if_changed(&src.join("check.rs"), &generated.checker)?;
        Ok(generated.weak)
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

    fn validate_case(&self, variants: &[String], model: Option<&str>, spec: Option<&str>) -> Result<(), String> {
        self.known_variants(variants)?;
        if let Some(name) = model {
            if !self.program.models.iter().any(|m| m.name.as_deref() == Some(name)) {
                return Err(format!("{}: no `model {name} {{ .. }}` block", self.display));
            }
        }
        if let Some(name) = spec {
            if !self.program.specs.iter().any(|sp| sp.name == name) {
                return Err(format!("{}: no `spec {name}`", self.display));
            }
        }
        Ok(())
    }

    fn drive_native(&self, invocation: &Invocation, lock: std::fs::File) -> Result<ExitCode, String> {
        self.known_variants(&invocation.variants)?;
        let backend = invocation.backend.unwrap_or(Backend::Rustc);
        let target = invocation.target.unwrap_or_else(|| backend::default_target(backend));
        let slow = self.crate_dir.join("slow");
        let draft = wanted_at_once(invocation, backend) && !slow.exists();
        // `--lib`: a static library that a host links, with the C entry `{stem}_danger_start`.
        let staticlib = invocation.lib && invocation.command == "build";
        if staticlib && !matches!(backend, Backend::Rustc | Backend::Llvm) {
            return Err(format!("{}: --lib builds a static library with the rustc or the llvm back end", self.display));
        }
        if staticlib && backend == Backend::Llvm && invocation.libc.is_some() {
            return Err(format!("{}: --libc goes with the rustc back end's --lib", self.display));
        }
        if staticlib {
            // What was checked is what the library runs only where a shared fn can't tell the two apart.
            let alike = alike::of(&self.program);
            if let Some(refusal) = alike.refusal(&self.display) {
                return Err(refusal);
            }
            eprintln!("danger: {}", alike.summary());
            if !alike.bounded.is_empty() {
                let tests = self.home.work.join("danger-build/lib").join(&self.key).join(format!("{}_bound_tests.rs", self.stem));
                if let Some(dir) = tests.parent() {
                    std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
                }
                write_if_changed(&tests, &alike.bound_tests(&self.program))?;
                eprintln!("danger: tests to write at the production bounds: {}", tests.display());
            }
        }
        let output = invocation.output.clone().unwrap_or_else(|| {
            let variants: String = invocation.variants.iter().map(|v| format!("+{v}")).collect();
            let target_suffix = target.suffix();
            let release = if invocation.release { "-release" } else { "" };
            if staticlib {
                let libc = if invocation.libc.as_deref() == Some("musl") { "-musl" } else { "" };
                return self.home.work.join("danger-build/lib").join(&self.key).join(format!("lib{}{variants}{target_suffix}{libc}{release}.a", self.stem));
            }
            let draft = if draft { "-draft" } else { "" };
            let suffix = if backend == Backend::Rustc { std::env::consts::EXE_SUFFIX } else { "" };
            self.home.work.join("danger-build/bin").join(&self.key).join(format!("{}{variants}-{}{target_suffix}{release}{draft}{suffix}", self.stem, backend.name()))
        });
        let rustc = if backend == Backend::Rustc { compiler::real(&self.home.shared()) } else { PathBuf::from("rustc") };
        // On aarch64 Linux a `--lib` archive carries BTI and PAC in every object, and with `--libc musl`
        // it links musl's standard library: both build their own ([`protect`]).
        if invocation.libc.is_some() && !staticlib {
            return Err(format!("{}: --libc goes with `danger build --lib`", self.display));
        }
        let musl = invocation.libc.as_deref() == Some("musl");
        let protected = if staticlib && backend == Backend::Rustc && (musl || protect::wanted(target)) {
            let triple = protect::triple(if musl { "musl" } else { "gnu" });
            Some(protect::toolchain(&self.home.shared(), &triple, protect::wanted(target), invocation.verbose)?)
        } else {
            None
        };
        let rustc = protected.as_ref().map_or(rustc, |p| p.rustc.clone());
        let machine = invocation.machine.unwrap_or_default();
        let build = backend::Build {
            source: &self.native_source(),
            project_root: None,
            crate_name: &self.stem,
            variants: &invocation.variants,
            backend,
            target,
            release: invocation.release,
            draft,
            rustc: &rustc,
            target_cpu: invocation.target_cpu.as_deref(),
            verdict: invocation.verdict.unwrap_or_else(|| backend::verdict_by_default(backend, target, invocation.release)),
            machine,
            auto_proof_facts: None,
            output: &output,
        };
        if invocation.on_host { return build.execute("2021", &invocation.passthrough); }
        if staticlib && backend == Backend::Llvm {
            self.llvm_library(&build, &output, invocation.verbose)?;
            println!("{}", output.display());
            return Ok(ExitCode::SUCCESS);
        }
        if staticlib {
            let mut options = vec!["--crate-type=staticlib".to_string()];
            options.extend(protected.as_ref().map(protect::Toolchain::options).unwrap_or_default());
            self.compile_native_with(&build, invocation.verbose, &options.iter().map(String::as_str).collect::<Vec<_>>(), None)?;
            self.seal_library(&output, &rustc, invocation.verbose)?;
            if protected.as_ref().is_some_and(|p| !p.flags.is_empty()) {
                // Without readelf on the host the build trusts the flags.
                let bare = protect::unprotected(&output).unwrap_or_default();
                if !bare.is_empty() {
                    return Err(format!("{}: {} objects of {} lack the BTI and PAC notes, first {}", self.display, bare.len(), output.display(), bare[0]));
                }
            }
        } else if backend == Backend::Rustc {
            let notice = (invocation.fast && invocation.backend.is_none()).then(|| {
                let has_toolchain = backend::BuildHost::choose()
                    .ok()
                    .is_some_and(|host| host.local_toolchain().is_some());
                backend::fast_rustc_notice(has_toolchain)
            });
            self.compile_native(&build, invocation.verbose, notice.as_deref())?;
        } else {
            build.compile("2021", &[], invocation.verbose)?;
        }
        if invocation.command == "build" {
            println!("{}", output.display());
            return Ok(ExitCode::SUCCESS);
        }
        if draft {
            remember_if_long(slow);
        }
        // Windows cannot replace a program that runs, so there the next build waits for it.
        let _running = cfg!(windows).then_some(lock);
        backend::run_program(&output, backend, target, &invocation.passthrough)
    }

    /// `--lib --backend llvm`: the archive that mir-llvm compiles from the crate's MIR. The native
    /// source unwinds, since a cancel unwinds a process, and has a `main` that nothing calls, since
    /// only a crate with one gets Rattle's default allocator. The archive's `.danger.mir` section
    /// names the MIR it was compiled from.
    fn llvm_library(&self, build: &backend::Build<'_>, output: &Path, verbose: bool) -> Result<(), String> {
        let native = std::fs::read_to_string(self.native_source()).map_err(|e| format!("cannot read {}: {e}", self.native_source().display()))?;
        let unwinds = if native.starts_with("#![panic(unwind)]") { "" } else { "#![panic(unwind)] " };
        let source = self.crate_dir.join(format!("{}.llvm.rs", self.stem));
        write_if_changed(&source, &format!("{unwinds}{native}\nfn main() {{}}\n"))?;
        let object = backend::Build { source: &source, verdict: false, ..*build }.compile_hosted_library("2021", verbose)?;
        if let Some(dir) = output.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        }
        std::fs::write(output, staticlib::archive_of(&object)).map_err(|e| format!("cannot write {}: {e}", output.display()))?;
        self.seal_library(output, Path::new("rustc"), verbose)?;
        let note = staticlib::archived_section(output, ".danger.mir")?
            .ok_or_else(|| format!("{}: {} has no .danger.mir section, so nothing says which MIR it was compiled from", self.display, output.display()))?;
        let note = String::from_utf8_lossy(&note);
        let sha = note.lines().next().and_then(|l| l.strip_prefix("rtm-sha256 ")).filter(|s| s.len() == 64)
            .ok_or_else(|| format!("{}: the .danger.mir section of {} names no MIR", self.display, output.display()))?;
        if verbose {
            eprintln!("danger: {} compiled from MIR sha256 {sha}, {} functions", output.display(), note.lines().count() - 1);
        }
        Ok(())
    }

    /// Leaves the static library at `output` exporting the Danger C ABI and nothing else
    /// ([`staticlib`]): source-declared and macro-expanded `#[no_mangle]`/`#[export_name]` items.
    fn seal_library(&self, output: &Path, rustc: &Path, verbose: bool) -> Result<(), String> {
        let source = self.native_source();
        let text = std::fs::read_to_string(&source).map_err(|e| format!("cannot read {}: {e}", source.display()))?;
        let entry = format!("{}_danger_start", self.stem);
        let candidates = staticlib::discover_exports(output, &entry, &staticlib::exported_names(&text))?;
        let exports = staticlib::seal(output, &candidates, rustc)?;
        if !exports.contains(&entry) {
            return Err(format!("{}: the static library does not define its entry {entry}", self.display));
        }
        let mut exports_path = output.as_os_str().to_owned();
        exports_path.push(".exports");
        let exports_path = PathBuf::from(exports_path);
        std::fs::write(&exports_path, exports.iter().map(|e| format!("{e}\n")).collect::<String>())
            .map_err(|e| format!("cannot write {}: {e}", exports_path.display()))?;
        let mut header_path = output.as_os_str().to_owned();
        header_path.push(".h");
        let header_path = PathBuf::from(header_path);
        std::fs::write(&header_path, hosted::c_header(&self.program, &self.stem, &exports))
            .map_err(|e| format!("cannot write {}: {e}", header_path.display()))?;
        if verbose {
            eprintln!("danger: {} exports {}", output.display(), exports.join(" "));
        }
        Ok(())
    }

    /// Builds the native program with rustc, whose errors are told as errors in the `.dg` file.
    /// `notice`, when given, is said once on stderr by a build that ran rustc: a no-op build says nothing.
    fn compile_native(&self, build: &backend::Build, verbose: bool, notice: Option<&str>) -> Result<(), String> {
        self.compile_native_with(build, verbose, &[], notice)
    }

    /// As [`Source::compile_native`], with `extra` rustc options; a build with any is never remembered.
    fn compile_native_with(&self, build: &backend::Build, verbose: bool, extra: &[&str], notice: Option<&str>) -> Result<(), String> {
        let started = Instant::now();
        let stamp = if extra.is_empty() { build.stamp(&self.crate_dir) } else { None };
        if stamp.as_ref().is_some_and(|s| s.is_current()) {
            if verbose {
                eprintln!("danger: nothing changed since the last build");
            }
            return Ok(());
        }
        if let Some(stamp) = &stamp {
            stamp.forget();
        }
        let output = build.rustc_output(build.source, extra)?;
        let rendered = String::from_utf8_lossy(&output.stderr);
        if output.status.success() {
            if !self.quiet_stderr {
                eprint!("{rendered}");
            }
            // A warning is worth saying again, so such a build is not remembered.
            if let Some(stamp) = stamp.filter(|_| rendered.is_empty()) {
                stamp.built();
            }
            if let Some(notice) = notice {
                eprintln!("danger: {notice}");
            }
            if verbose {
                eprintln!("danger: rustc back end {:.2} s", started.elapsed().as_secs_f64());
            }
            return Ok(());
        }
        let marked = self.crate_dir.join("marked.rs");
        let explained = self.marked(None, true).ok().and_then(|generated| {
            let native = generated.native?;
            write_if_changed(&marked, &native).ok()?;
            let output = build.rustc_output(&marked, &["--error-format=json"]).ok()?;
            diagnose::explain(&self.display, &self.text, &native, &String::from_utf8_lossy(&output.stderr), &rendered)
        });
        Err(explained.unwrap_or_else(|| {
            if self.quiet_stderr {
                let snippet: String = rendered.lines().filter(|l| !l.trim().is_empty()).take(8).collect::<Vec<_>>().join("\n");
                format!("rustc rejected {}: {snippet}", build.source.display())
            } else {
                eprint!("{rendered}");
                format!("rustc rejected {}", build.source.display())
            }
        }))
    }

    /// The generated programs again, with the `.dg` line of each piece marked.
    fn marked(&self, model: Option<&str>, native: bool) -> Result<Generated, String> {
        self.generated(model, native, true)
    }

    /// What rustc `said` when it refused the checker, told of the lines of the model.
    fn explained(&self, model: Option<&str>, quick: &quick::Quick<'_>, said: &str) -> Option<String> {
        let marked = quick.source.with_file_name("marked.rs");
        let generated = self.marked(model, false).ok()?;
        write_if_changed(&marked, &generated.checker).ok()?;
        let output = quick.messages(&marked)?;
        diagnose::explain(&self.display, &self.text, &generated.checker, &String::from_utf8_lossy(&output.stderr), said)
    }

    fn checker_error(&self, dir: &Path, rendered: &str) -> String {
        let diag = if self.quiet_stderr && !rendered.trim().is_empty() {
            let snippet: String = rendered.lines().filter(|l| !l.trim().is_empty()).take(8).collect::<Vec<_>>().join("\n");
            format!(" {snippet}\n  ")
        } else if self.quiet_stderr {
            " See ".to_owned()
        } else {
            " See the Rust diagnostic above and ".to_owned()
        };
        format!(
            "could not compile the checker for {}.{diag}the generated file {}.\n  \
             The local checker compiles one .dg file in isolation. If {} uses Cargo dependencies, check its package with --explorer mir.",
            self.display,
            dir.join("src").join("check.rs").display(),
            self.display
        )
    }

    /// Fails if the model keeps state that neither the local checker nor a proof would see.
    fn shows_its_state(&self) -> Result<(), String> {
        let located = |e: diag::Error| located(&self.display, &self.text, e);
        let program = helpers::with_sources(&self.program, &self.file).map_err(located)?;
        hidden::refuse(&program.for_build(ast::Only::Model)).map_err(located)
    }

    /// The checker of the program with the values of `model`. The lock ends with the build, so that
    /// others can build while this one's search runs. The file's name says what is in it, so theirs
    /// never takes its place.
    fn checker(&self, model: Option<&str>, variants: &[String], tier: Tier) -> Result<PathBuf, String> {
        let _lock = home::lock(&self.crate_dir)?;
        self.generate(model, Backend::Rustc)?;
        self.build_checker(variants, tier)
    }

    /// Writes the checker of the program with the values of `model`, and gives its text to `with`,
    /// with the compiler that would build it unoptimized.
    fn drafted<T>(&self, model: Option<&str>, variants: &[String], with: impl FnOnce(&quick::Quick<'_>, &str) -> T) -> Result<T, String> {
        let text = {
            let _lock = home::lock(&self.crate_dir)?;
            self.generate(model, Backend::Rustc)?;
            std::fs::read_to_string(self.crate_dir.join("src").join("check.rs")).map_err(|e| format!("cannot read the checker: {e}"))?
        };
        self.shows_its_state()?;
        self.known_variants(variants)?;
        let (runtime, shared, target, name) = (self.home.runtime(), self.home.shared(), self.home.work.join("danger-build"), format!("{}-{}-check", self.stem, self.key));
        let quick = quick::Quick { made: quick::Made::Draft, runtime: &runtime, shared: &shared, target: &target, source: Path::new(""), name: &name, variants };
        Ok(with(&quick, &text))
    }

    fn has_optimized(&self, model: Option<&str>, variants: &[String]) -> bool {
        let Ok(generated) = self.lower(model, false) else { return false };
        let (runtime, shared, target, name) = (self.home.runtime(), self.home.shared(), self.home.work.join("danger-build"), format!("{}-{}-check", self.stem, self.key));
        let quick = quick::Quick { made: quick::Made::Fast, runtime: &runtime, shared: &shared, target: &target, source: Path::new(""), name: &name, variants };
        quick.is_built(&generated.checker)
    }

    fn build_checker(&self, variants: &[String], tier: Tier) -> Result<PathBuf, String> {
        self.shows_its_state()?;
        self.known_variants(variants)?;
        let target_dir = self.home.work.join("danger-build");
        let bin = format!("{}-{}-check", self.stem, self.key);
        let started = Instant::now();
        let (runtime, shared, source) = (self.home.runtime(), self.home.shared(), self.crate_dir.join("src").join("check.rs"));
        let made = if tier == Tier::Quick { quick::Made::Draft } else { quick::Made::Fast };
        let quick = quick::Quick { made, runtime: &runtime, shared: &shared, target: &target_dir, source: &source, name: &bin, variants };
        match quick.build() {
            quick::Built::Checker(binary, said) => {
                if !self.quiet_stderr {
                    eprint!("{said}");
                }
                if self.show_timings {
                    eprintln!("danger: checker build (rustc) {:.2} s", started.elapsed().as_secs_f64());
                }
                return Ok(checker_cache::executable(&self.crate_dir, binary));
            }
            quick::Built::Refused(said) => {
                if let Some(explained) = self.explained(None, &quick, &said) {
                    return Err(explained);
                }
            }
            quick::Built::Unknown => {}
        }
        let build = |format: &str| {
            let mut cargo = Command::new("cargo");
            cargo
                .args(["build", "--release", "--quiet", "--bin", &bin, format, "--manifest-path"])
                .arg(self.crate_dir.join("Cargo.toml"))
                .env("CARGO_TARGET_DIR", &target_dir);
            if !variants.is_empty() {
                cargo.arg("--features").arg(variants.join(","));
            }
            quick::output(&mut cargo).map_err(|e| {
                let missing = e.kind() == std::io::ErrorKind::NotFound;
                if missing {
                    "cannot run cargo: cargo was not found on PATH. `danger check` and `danger test` build the checker with Cargo:\n  - if Rust is installed, add it to PATH (e.g. export PATH=$HOME/.cargo/bin:$PATH),\n  - otherwise install it from https://rustup.rs".to_string()
                } else {
                    format!("cannot run cargo ({e}). `danger check` and `danger test` build the checker with Cargo: install Rust from https://rustup.rs and put cargo on PATH")
                }
            })
        };
        let output = build("--message-format=human")?;
        let rendered = String::from_utf8_lossy(&output.stderr);
        if !output.status.success() {
            let source = self.crate_dir.join("src").join("check.rs");
            let unmarked = std::fs::read_to_string(&source).unwrap_or_default();
            let explained = self.marked(None, false).ok().and_then(|generated| {
                write_if_changed(&source, &generated.checker).ok()?;
                let output = build("--message-format=json").ok()?;
                diagnose::explain(&self.display, &self.text, &generated.checker, &String::from_utf8_lossy(&output.stdout), &rendered)
            });
            write_if_changed(&source, &unmarked)?;
            return Err(explained.unwrap_or_else(|| {
                if !self.quiet_stderr {
                    eprint!("{rendered}");
                }
                self.checker_error(&self.crate_dir, &rendered)
            }));
        }
        if !self.quiet_stderr {
            eprint!("{rendered}");
        }
        if self.show_timings {
            eprintln!("danger: checker build (rustc) {:.2} s", started.elapsed().as_secs_f64());
        }
        let binary = target_dir.join("release").join(format!("{bin}{}", std::env::consts::EXE_SUFFIX));
        Ok(checker_cache::executable(&self.crate_dir, quick.keep(&binary).unwrap_or(binary)))
    }
}

/// `danger build`, `danger run`, `danger check`, and `danger test` of a Cargo package.
fn drive_cargo(invocation: &Invocation, manifest: PathBuf) -> Result<ExitCode, String> {
    if let Some(git_ref) = &invocation.protect_specs {
        let pkg = manifest.parent().unwrap_or(Path::new("."));
        let models = cargo::model_modules(pkg)?;
        let files: Vec<PathBuf> = models.into_iter().map(|(_, f)| f).collect();
        let check = protect_specs::check_files(&files, git_ref)?;
        if !check.is_ok() {
            return Ok(protect_specs::emit_failure(&invocation.command, &manifest, &check, invocation.json));
        }
    }
    match invocation.command.as_str() {
        "check" => return cargo::check(invocation, &manifest),
        "test" => return suite::cargo(invocation, manifest),
        "build" | "run" => {}
        other => return Err(format!("danger {other} reads a .dg file; a Cargo package takes build, run, check or test")),
    }
    let danger_port = invocation.command == "build"
        && std::fs::read_to_string(&manifest)
            .is_ok_and(|s| s.contains("[package.metadata.danger.rattle]"))
        && backend::BuildHost::choose().is_ok();
    let backend = invocation.backend.unwrap_or(if invocation.fast || invocation.watch {
        Backend::Rattle
    } else if invocation.native {
        if invocation.release { Backend::RattleO3 } else { Backend::Rattle }
    } else if danger_port {
        if invocation.release { Backend::Llvm } else { Backend::Rattle }
    } else {
        Backend::Rustc
    });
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
    let target = invocation.target.unwrap_or_else(|| backend::default_target(backend));
    if backend == Backend::Rustc && target != Target::host() {
        return Err(format!("the rustc back end builds for this machine only, not {}", target.name()));
    }
    backend::supports(backend, target, verdict)?;
    if invocation.lib && (invocation.bin.is_some() || invocation.bench.is_some() || invocation.command == "run") {
        return Err("--lib builds no program, so it takes neither --bin, --bench nor run".to_string());
    }
    if invocation.bin.is_some() && invocation.bench.is_some() {
        return Err("--bin and --bench cannot be used together".to_string());
    }
    let machine = invocation.machine.unwrap_or_default();
    if machine == backend::Machine::Weak && backend != Backend::Llvm {
        return Err(format!("--machine weak requires --backend llvm (not {})", backend.name()));
    }
    let request = cargo::Request {
        manifest,
        bin: invocation.bin.clone(),
        bench: invocation.bench.clone(),
        lib: invocation.lib,
        backend,
        target,
        release: invocation.release,
        verdict,
        machine,
        trust_deps: invocation.trust_deps,
        target_cpu: invocation.target_cpu.clone(),
        output: invocation.output.clone(),
        selection: invocation.selection.clone(),
    };
    if invocation.watch {
        cargo::watch(&request, invocation.verbose)?;
        return Ok(ExitCode::SUCCESS);
    }
    let on_host = invocation.on_host.then_some(invocation.passthrough.as_slice());
    let executable = match cargo::build(&request, on_host, invocation.verbose)? {
        cargo::Product::Library => {
            println!("{}: every crate compiles", request.manifest.display());
            return Ok(ExitCode::SUCCESS);
        }
        cargo::Product::Executable(file) => file,
        cargo::Product::Multiple(files) => {
            if invocation.command == "run" {
                return Err(format!(
                    "multiple workspace binaries were built; pass `-p <package>` or `--bin <name>`:\n{}",
                    files.iter().map(|f| format!("  {}", f.display())).collect::<Vec<_>>().join("\n")
                ));
            }
            for file in files {
                println!("{}", file.display());
            }
            return Ok(ExitCode::SUCCESS);
        }
        cargo::Product::Ran(code) => return Ok(code),
    };
    if invocation.command == "build" {
        println!("{}", executable.display());
        return Ok(ExitCode::SUCCESS);
    }
    backend::run_program(&executable, backend, target, &invocation.passthrough)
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

/// Detect a Rattle project, a `.rt` input or a standalone `.rs` file.
/// Directory callers can override the default entry with `--lib`.
fn direct_source_of(path: &Path) -> Option<DirectSource> {
    if path.is_dir() {
        let entry = cli::rattle_entry(path)?;
        let root = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
        let crate_name = root
            .file_name()
            .and_then(|s| s.to_str())
            .map(sanitize_crate_name)
            .unwrap_or_else(|| "program".to_string());
        return Some(DirectSource {
            source: root.join(entry),
            project_root: Some(root),
            crate_name,
            is_rattle: true,
        });
    }
    let ext = path.extension().and_then(|e| e.to_str())?;
    if !matches!(ext, "rt" | "rs") {
        return None;
    }
    let is_rattle = ext == "rt";
    // Preserve a tracked Rattle entry link and its original module root.
    // direct_files checks the link and its destination before staging it.
    let absolute = std::path::absolute(path).unwrap_or_else(|_| path.to_owned());
    let abs = if is_rattle && (absolute.ends_with("src/main.rt") || absolute.ends_with("src/lib.rt")) {
        let root = absolute.parent()?.parent()?;
        root.canonicalize().unwrap_or_else(|_| root.to_owned()).join("src").join(absolute.file_name()?)
    } else {
        std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
    };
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
            .filter(|p| ["proofs", "specs", "lemmas"].iter().any(|dir| p.join(dir).is_dir()))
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

fn library_complete(invocation: &Invocation, verdict: bool) -> ExitCode {
    if invocation.command == "check" {
        println!("Type check passed for {}. No executable linked.", invocation.file.display());
    } else {
        let scope = if verdict { "crate proofs checked" } else { "compiled without proofs" };
        println!("{}: Rattle library {scope}. No executable linked.", invocation.file.display());
    }
    ExitCode::SUCCESS
}

fn drive_direct_source(invocation: &Invocation, mut direct: DirectSource) -> Result<ExitCode, String> {
    if invocation.model.is_some() || invocation.spec.is_some() {
        return Err("--model and --spec apply only to .dg files".into());
    }
    if invocation.lib && invocation.file.is_dir() && direct.is_rattle {
        let library = invocation.file.join("src/lib.rt");
        if !library.is_file() {
            return Err(format!("no library at {}. Omit --lib to use src/main.rt.", library.display()));
        }
        direct.source = direct.source.with_file_name("lib.rt");
    }
    let library = invocation.lib || matches!(direct.source.file_name().and_then(|n| n.to_str()), Some("lib.rt" | "lib.rs"));
    if library && invocation.command == "run" {
        return Err("a library has no executable entry point. Use `danger build` or run a program that calls it.".into());
    }
    if library && invocation.command == "check" && (invocation.explorer.is_some() || invocation.fine
        || !invocation.passthrough.is_empty()) {
        return Err("library checks type-check the crate. To explore schedules, check a program with a main function.".into());
    }
    if !library && invocation.command == "check" && (direct.is_rattle || invocation.explorer.is_some()) {
        if invocation.explorer == Some(Explorer::Prototype) {
            return Err("the prototype explorer checks .dg files only. For Rattle or Rust use --explorer mir.".into());
        }
        if invocation.rattle_deps {
            return cargo::rattle::explore(invocation, &direct);
        }
        let started = Instant::now();
        let output = backend::Explore {
            source: &direct.source,
            project_root: direct.project_root.as_deref(),
            crate_name: &direct.crate_name,
            danger_model: false,
            unwinds: std::fs::read_to_string(&direct.source)
                .is_ok_and(|text| cargo::panic::has_attribute(&text)),
            edition: invocation.edition.as_deref().unwrap_or("2021"),
            variants: &invocation.variants,
            model: None,
            spec: None,
            fine: invocation.fine,
            passthrough: &invocation.passthrough,
            stream: !invocation.json && !invocation.quiet_mir,
        }
        .run()?;
        if invocation.verbose { eprintln!("danger: mir explorer {:.2} s", started.elapsed().as_secs_f64()); }
        let sources = match &direct.project_root {
            Some(root) => relaxed::sources(&root.join("src")),
            None => vec![direct.source.clone()],
        };
        let mut output = output;
        relaxed::judge_sources(&mut output, invocation, &sources);
        search::mir(&mut output, invocation, None);
        return Ok(cli::report::check(invocation, "mir", output));
    }
    let backend = match invocation.backend {
        Some(b) => b,
        None if invocation.fast || invocation.watch => Backend::Rattle,
        None if invocation.native => {
            if invocation.release && !library { Backend::RattleO3 } else { Backend::Rattle }
        }
        None if direct.is_rattle => {
            let foreign = invocation.target == Some(Target::Aarch64) && !backend::BuildHost::is_local();
            if foreign || invocation.target == Some(Target::Riscv64) {
                Backend::Llvm
            } else if invocation.release && !library {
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
    let target = invocation.target.unwrap_or_else(|| backend::default_target(backend));
    let verdict = if invocation.watch {
        false
    } else {
        invocation.verdict.unwrap_or_else(|| backend::verdict_by_default(backend, target, invocation.release))
    };
    if library && backend != Backend::Rustc && (invocation.output.is_some() || invocation.target_cpu.is_some()) {
        return Err("Rattle library checks do not link native code. Omit --output and --target-cpu.".into());
    }
    let home = Home::find()?;
    let base = home.work.join("danger-build/bin").join(home::source_key(&direct.source));
    // If a standalone `.rs` file carries Danger function contracts (`#[requires]`/`#[ensures]`/`#[decreases]`/`#[antt_proof]`),
    // strip them from a cached build copy (zero runtime cost, preserving line numbers) so rustc/LLVM/Rattle
    // compile cleanly, verify them with SMT/AnTT when `--prove` is passed, and in `--release` builds elide
    // proved arithmetic checks and locally validated array or enum checks (see
    // `proofs/src/ContractElision.antt`).
    let mut compile_source = direct.source.clone();
    let mut auto_proof_facts: Option<String> = None;
    if !direct.is_rattle {
        if let Ok(raw_text) = std::fs::read_to_string(&direct.source) {
            if let Some(mut stripped) = formal::control::contracts::strip_contract_attrs(&raw_text) {
                if invocation.prove && invocation.command == "check" {
                    return prove_direct_contracts(invocation, &direct.source, &raw_text);
                }
                if invocation.release && matches!(invocation.command.as_str(), "build" | "run") {
                    if let Ok(tokens) = lexer::lex(&raw_text) {
                        if let Ok(program) = parser::parse(tokens) {
                            let stem = direct.source.file_stem().and_then(|s| s.to_str()).unwrap_or("module");
                            let report = formal::control::contracts::verify_at(
                                stem,
                                &direct.source,
                                &program,
                                &invocation.variants,
                            );
                            let elided = formal::control::elide::elide_proved_checks(
                                &stripped,
                                &program,
                                &report,
                                backend == Backend::Rustc,
                            );
                            if !elided.elided_fns.is_empty() {
                                if invocation.verbose {
                                    eprintln!(
                                        "danger: elided {} arithmetic, bounds or unwrap check(s) in proved function(s): {}",
                                        elided.elided_ops,
                                        elided.elided_fns.join(", ")
                                    );
                                }
                                stripped = elided.source;
                            }
                            if backend == Backend::Llvm && !verdict {
                                let pfacts = formal::control::elide::emit_proof_facts(&program, &report);
                                let has_facts = pfacts.lines().any(|line| {
                                    let t = line.trim();
                                    !t.is_empty() && !t.starts_with('#') && t != "format 1"
                                });
                                if has_facts {
                                    if invocation.verbose {
                                        eprintln!(
                                            "danger: attaching format-2 proof facts (no_overflow/inbounds/noalias) for LLVM lowering"
                                        );
                                    }
                                    auto_proof_facts = Some(pfacts);
                                }
                            }
                        }
                    }
                }
                std::fs::create_dir_all(&base)
                    .map_err(|e| format!("cannot create {}: {e}", base.display()))?;
                let stripped_path = base.join(
                    direct
                        .source
                        .file_name()
                        .unwrap_or_else(|| std::ffi::OsStr::new("main.rs")),
                );
                if std::fs::read_to_string(&stripped_path).ok().as_deref() != Some(stripped.as_str()) {
                    std::fs::write(&stripped_path, &stripped)
                        .map_err(|e| format!("cannot write {}: {e}", stripped_path.display()))?;
                }
                compile_source = stripped_path;
            } else if invocation.prove && invocation.command == "check" {
                return prove_direct_contracts(invocation, &direct.source, &raw_text);
            }
        }
    }
    let slow = base.join("slow");
    let draft = wanted_at_once(invocation, backend) && !slow.exists();
    let rustc = if backend == Backend::Rustc { compiler::real(&home.shared()) } else { PathBuf::from("rustc") };
    let machine = invocation.machine.unwrap_or_default();
    let output = invocation.output.clone().unwrap_or_else(|| {
        let variants: String = invocation.variants.iter().map(|v| format!("+{v}")).collect();
        let target_suffix = target.suffix();
        let machine_suffix = machine.cache_suffix();
        let release = if invocation.release { "-release" } else { "" };
        if library && invocation.command == "build" {
            return base.join(format!("lib{}{variants}{release}.rlib", direct.crate_name));
        }
        let suffix = match invocation.command.as_str() {
            "check" => ".rmeta".into(),
            "test" => format!("-tests{}",std::env::consts::EXE_SUFFIX),
            _ if backend == Backend::Rustc => std::env::consts::EXE_SUFFIX.into(),
            _ => String::new(),
        };
        let draft = if draft { "-draft" } else { "" };
        base.join(format!("{}{variants}-{}{target_suffix}{machine_suffix}{release}{draft}{suffix}", direct.crate_name, backend.name()))
    });
    let options: &[&str] = match invocation.command.as_str() {
        "build" if library => &["--crate-type=lib"],
        "check" if library => &["--emit=metadata", "--crate-type=lib"],
        "check" => &["--emit=metadata"],
        "test" => &["--test"],
        _ => &[],
    };
    let build = backend::Build {
        source: &compile_source,
        project_root: direct.project_root.as_deref(),
        crate_name: &direct.crate_name,
        variants: &invocation.variants,
        backend,
        target,
        release: invocation.release,
        draft,
        rustc: &rustc,
        target_cpu: invocation.target_cpu.as_deref(),
        verdict,
        machine,
        auto_proof_facts: auto_proof_facts.as_deref(),
        output: &output,
    };
    if invocation.rattle_deps {
        return cargo::rattle::build(invocation, &build, library);
    }
    let edition = invocation.edition.as_deref().unwrap_or("2021");
    if invocation.watch {
        if library {
            return Err("--watch on a standalone file builds an executable; for libraries use a Cargo project (`danger build --watch --lib`)".into());
        }
        build.watch_local_rattle(edition)?;
        return Ok(ExitCode::SUCCESS);
    }
    if invocation.command == "check" && invocation.json {
        let output = build.type_check_output(edition, options, library)?;
        return Ok(cli::report::type_check(invocation, backend, library, &direct.source, output));
    }
    if library && backend != Backend::Rustc {
        build.compile_library(edition, invocation.verbose)?;
        return Ok(library_complete(invocation, verdict));
    }
    if invocation.on_host { return build.execute(edition, &invocation.passthrough); }
    if let Err(error) = build.compile(edition, options, invocation.verbose) {
        if backend == Backend::Rustc {
            return Err(cli::projects::standalone_error(error, &direct.source, &invocation.command));
        }
        return Err(error);
    }
    match invocation.command.as_str() {
        "build" => {
            println!("{}", output.display());
            Ok(ExitCode::SUCCESS)
        }
        "check" => {
            eprintln!("Type check passed for {}.", invocation.file.display());
            Ok(ExitCode::SUCCESS)
        }
        _ => {
            if draft {
                remember_if_long(slow);
            }
            backend::run_program(&output, backend, target, &invocation.passthrough)
        }
    }
}

/// Runs automated SMT/AnTT function-contract verification for `danger check FILE.rs --prove`.
fn prove_direct_contracts(invocation: &Invocation, file: &Path, text: &str) -> Result<ExitCode, String> {
    let display = file.display().to_string();
    let locate = |e| located(&display, text, e);
    let tokens = lexer::lex(text).map_err(locate)?;
    let program = parser::parse(tokens).map_err(locate)?;
    deprecations::record(&display, &program.deprecations);
    prove_program_contracts(invocation, file, &program, None, None, Some(text))
}

fn contract_report(
    invocation: &Invocation,
    file: &Path,
    program: &ast::Program,
    files: Option<&std::collections::BTreeMap<String, PathBuf>>,
    display_names: Option<&std::collections::BTreeMap<String, String>>,
) -> Result<(ExitCode, formal::control::contracts::ContractReport), String> {
    use formal::control::contracts::{self, ContractProofMethod, ContractVerdict};
    let display = file.display().to_string();
    let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("module");
    let report = formal::antt::with_dual_kernel(invocation.dual_kernel, || {
        contracts::verify_at(stem, file, program, &invocation.variants)
    });
    if report.results.is_empty() {
        return Err(contracts::none_in(&display));
    }
    let show = |s: &str| -> String {
        display_names.map_or_else(|| s.to_owned(), |m| cargo::contracts::demangle(m, s))
    };
    let mut claims_out = Vec::new();
    let mut any_broken = false;
    let mut any_undecided = false;
    for r in &report.results {
        let shown_name = show(&r.name);
        let id = contracts::claim_id(&shown_name);
        match &r.verdict {
            ContractVerdict::Proved { requires, ensures, decreases, inferred, method, .. } => {
                let mut parts = Vec::new();
                if *requires > 0 { parts.push(format!("{requires} requires")); }
                if *ensures > 0 { parts.push(format!("{ensures} ensures")); }
                if *decreases > 0 { parts.push(format!("{decreases} decreases")); }
                parts.extend(inferred.iter().map(|(line, fact)| format!("inferred {fact} at line {line}")));
                let clause_summary = if parts.is_empty() { "0 clauses".to_owned() } else { parts.join(", ") };
                let reason = match method {
                    ContractProofMethod::Smt => format!("proved for all inputs ({clause_summary})"),
                    ContractProofMethod::AnTT { file, theorem, kernel_checked } => {
                        let badge = if *kernel_checked {
                            "proved via AnTT (0 axioms, 0 holes, kernel-checked)"
                        } else {
                            "proved via AnTT (0 axioms, 0 holes)"
                        };
                        format!("{badge} [`{file}::{theorem}`] ({clause_summary})")
                    }
                };
                claims_out.push((id, r.line, "settled", reason, None, None, String::new()));
            }
            ContractVerdict::Broken { kind, line, reason, counterexample } => {
                any_broken = true;
                claims_out.push((
                    id,
                    *line,
                    "broken",
                    format!("{kind}: {}", show(reason)),
                    None,
                    Some(show(counterexample)),
                    format!("fix `{shown_name}` or strengthen its `#[requires]` preconditions"),
                ));
            }
            ContractVerdict::Undecided { reason, cause } => {
                any_undecided = true;
                claims_out.push((
                    id,
                    r.line,
                    "undecided",
                    show(reason),
                    *cause,
                    None,
                    format!("simplify `{shown_name}` or add helper contracts"),
                ));
            }
        }
    }
    let (outcome, code) = if any_broken {
        ("broken", 1u8)
    } else if any_undecided {
        ("undecided", 2u8)
    } else {
        ("settled", 0u8)
    };
    if invocation.json {
        let claims_json: Vec<String> = claims_out
            .iter()
            .zip(&report.results)
            .map(|((id, line, out, reason, cause, trace, next), result)| {
                let source = files.and_then(|map| map.get(&result.name)).map_or(file, PathBuf::as_path);
                let trace_json = trace.as_deref().map_or_else(|| "null".into(), cli::quoted);
                let next_json = if next.is_empty() { "null".into() } else { cli::quoted(next) };
                let cause_json = cause.map_or_else(String::new, |c| format!(",\"cause\":{}", cli::quoted(c.slug())));
                format!(
                    "{{\"kind\":\"contract\",\"id\":{},\"file\":{},\"line\":{line},\"outcome\":{},\"reason\":{}{cause_json},\"trace\":{trace_json},\"next\":{next_json}}}",
                    cli::quoted(id),
                    cli::quoted(&source.display().to_string()),
                    cli::quoted(out),
                    cli::quoted(reason),
                )
            })
            .collect();
        let json = format!(
            "{{\"version\":1,\"command\":\"check\",\"file\":{},\"outcome\":{},\"exit_code\":{code},\"claims\":[{}]}}",
            cli::quoted(&display),
            cli::quoted(outcome),
            claims_json.join(","),
        );
        cli::brief::emit(&json);
    } else {
        for f in &report.findings {
            let line = f.line.map_or_else(String::new, |l| format!("line {l}: "));
            println!("{}: {line}{}", f.severity.label(), show(&f.message));
        }
        println!(
            "{}: {} ({} of {} function contracts proved)",
            if invocation.command == "build" { "CONTRACTS" } else { "RESULT" },
            outcome.to_uppercase(),
            report.proved.len(),
            report.results.len()
        );
    }
    Ok((ExitCode::from(code), report))
}

fn prove_program_contracts(
    invocation: &Invocation,
    file: &Path,
    program: &ast::Program,
    files: Option<&std::collections::BTreeMap<String, PathBuf>>,
    display_names: Option<&std::collections::BTreeMap<String, String>>,
    source: Option<&str>,
) -> Result<ExitCode, String> {
    let (code, report) = contract_report(invocation, file, program, files, display_names)?;
    if code == ExitCode::SUCCESS {
        if let Some(out_path) = &invocation.output {
            let text = source.ok_or("--output requires one Rust source file")?;
            let stripped = cargo::contracts::strip_attributes(text)?;
            let elided = if invocation.backend == Some(Backend::Rustc) {
                formal::control::elide::elide_proved_checks(&stripped, program, &report, true)
            } else {
                formal::control::elide::elide_proved_for_mir_llvm(&stripped)
            };
            if let Some(parent) = out_path.parent() {
                if !parent.as_os_str().is_empty() {
                    std::fs::create_dir_all(parent)
                        .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
                }
            }
            // Never truncate the verified input, including via a link to it.
            let mut output = std::fs::File::create_new(out_path)
                .map_err(|e| format!("cannot create {}: {e}", out_path.display()))?;
            let pfacts_path = out_path.with_added_extension("pfacts");
            let mut facts = std::fs::File::create_new(&pfacts_path).map_err(|e| {
                // Roll back our empty reservation so a retry can use the same path.
                let _ = std::fs::remove_file(out_path);
                format!("cannot create {}: {e}", pfacts_path.display())
            })?;
            let pfacts = formal::control::elide::emit_proof_facts(program, &report);
            std::io::Write::write_all(&mut facts, pfacts.as_bytes())
                .map_err(|e| format!("cannot write {}: {e}", pfacts_path.display()))?;
            std::io::Write::write_all(&mut output, elided.source.as_bytes())
                .map_err(|e| format!("cannot write {}: {e}", out_path.display()))?;
            eprintln!(
                "danger: proved {}/{} contracts; elided {} check(s) in {} function(s): {} (facts: {})",
                report.proved.len(),
                report.results.len(),
                elided.elided_ops,
                elided.elided_fns.len(),
                elided.elided_fns.join(", "),
                pfacts_path.display()
            );
        }
    }
    Ok(code)
}

/// The opt-in path never routes a source file through Cargo, falls back to a
/// native build, or accepts pass-through compiler flags. A successful build
/// must produce evidence for the exact set of source contracts just proved.
mod verified_codegen {
    use super::*;
    use formal::control::contracts::{ContractProofMethod, ContractReport, ContractVerdict};
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs;
    use std::process::Stdio;

    const USAGE: &str = "danger build FILE.rs --release --verify-codegen [-o FILE.o] [--lib] [--backend llvm] [--target aarch64|x86_64]";
    const LIBRARIES: &str = "core,os,access,heap,global,alloc,std";

    pub(super) fn requested(args: &[String]) -> bool {
        args.iter()
            .take_while(|a| *a != "--")
            .any(|a| a == "--verify-codegen" || a.starts_with("--verify-codegen="))
    }

    struct Request {
        file: PathBuf,
        output: PathBuf,
        target: Target,
    }
    fn parse(args: &[String]) -> Result<Request, String> {
        let mut args = args.iter().map(String::as_str);
        if !matches!(args.next(), Some("build" | "b")) {
            return Err(USAGE.into());
        }
        let mut file = None;
        let mut output = None;
        let mut target = Target::host();
        let mut seen = BTreeSet::new();
        while let Some(arg) = args.next() {
            if !arg.starts_with('-') {
                if file.replace(PathBuf::from(arg)).is_some() {
                    return Err(USAGE.into());
                }
                continue;
            }
            let (key, inline) = arg
                .split_once('=')
                .map_or((arg, None), |(k, v)| (k, Some(v)));
            let key = match key {
                "-o" => "--output",
                "-r" => "--release",
                k => k,
            };
            if !seen.insert(key) {
                return Err(format!("pass {key} only once"));
            }
            match key {
                "--release" | "--verify-codegen" | "--lib" if inline.is_none() => {}
                "--output" | "--backend" | "--target" => {
                    let value = inline
                        .or_else(|| args.next())
                        .filter(|v| !v.is_empty() && !v.starts_with('-'))
                        .ok_or_else(|| format!("{key} requires a value"))?;
                    match key {
                        "--output" => output = Some(PathBuf::from(value)),
                        "--target" => target = Target::parse(value)?,
                        _ if value != "llvm" => {
                            return Err("--verify-codegen requires --backend llvm".into());
                        }
                        _ => {}
                    }
                }
                _ => {
                    return Err(format!(
                        "unsupported option `{arg}` with --verify-codegen. {USAGE}"
                    ));
                }
            }
        }
        let file = file
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
            .ok_or(USAGE)?;
        if !seen.contains("--verify-codegen") || !seen.contains("--release") {
            return Err(USAGE.into());
        }
        if target == Target::Riscv64 || !cfg!(any(target_os = "macos", target_os = "linux")) {
            return Err("--verify-codegen supports arm64 macOS and aarch64 or x86_64 Linux".into());
        }
        let output = output.unwrap_or_else(|| file.with_extension("o"));
        // mir-llvm reserves this extension for an IR-only primary output.
        if output.extension().is_some_and(|ext| ext == "ll") {
            return Err("--verify-codegen produces an object. Use -o FILE.o".into());
        }
        if output.is_dir()
            || file == output
            || output
                .canonicalize()
                .is_ok_and(|o| file.canonicalize().is_ok_and(|f| f == o))
        {
            return Err(format!(
                "choose an object path distinct from {}",
                file.display()
            ));
        }
        Ok(Request {
            file,
            output,
            target,
        })
    }

    // Strip only parentheses that enclose the entire expression. For
    // example, (a) && (b) must never be read as a single parenthesized atom.
    fn ungroup(mut tokens: &[lexer::Token]) -> &[lexer::Token] {
        while let [open, body @ .., close] = tokens {
            if !open.is("(") || !close.is(")") {
                break;
            }
            let mut depth = 0_i64;
            if body.iter().any(|t| {
                depth += i64::from(t.is("(")) - i64::from(t.is(")"));
                depth < 0
            }) || depth != 0
            {
                break;
            }
            tokens = body;
        }
        tokens
    }

    // Return complete top-level conjuncts, then the alternatives of a
    // single conjunct. Mixed precedence must be explicit. In particular
    // never read an unparenthesized a || b && c as (a || b) && c.
    fn groups<'a>(expr: &'a [lexer::Token], separator: &str) -> Option<Vec<&'a [lexer::Token]>> {
        let mut pending = vec![expr];
        let mut atoms = Vec::new();
        while let Some(tokens) = pending.pop() {
            let tokens = ungroup(tokens);
            if tokens.is_empty() {
                return None;
            }
            let mut depth = 0_i64;
            let mut start = 0;
            let mut disjunction = false;
            let base = pending.len();
            for (i, t) in tokens.iter().enumerate() {
                depth += i64::from(t.is("(")) - i64::from(t.is(")"));
                if depth < 0 {
                    return None;
                }
                if depth == 0 {
                    disjunction |= t.is("||");
                    if separator == "||" && t.is("&&") {
                        return None;
                    }
                    if t.is(separator) {
                        pending.push(&tokens[start..i]);
                        start = i + 1;
                    }
                }
            }
            if depth != 0 || (separator == "&&" && disjunction && start != 0) {
                return None;
            }
            if start == 0 {
                atoms.push(tokens);
            } else {
                pending.push(&tokens[start..]);
                pending[base..].reverse();
            }
        }
        Some(atoms)
    }

    fn comparison_parts(
        tokens: &[lexer::Token],
    ) -> Option<(&[lexer::Token], &str, &[lexer::Token])> {
        let at = tokens
            .iter()
            .position(|t| matches!(t.text.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">="))?;
        Some((
            ungroup(&tokens[..at]),
            tokens[at].text.as_str(),
            ungroup(&tokens[at + 1..]),
        ))
    }

    fn domain_integer(tokens: &[lexer::Token]) -> Option<i128> {
        let (neg, literal) = match tokens {
            [n] => (false, n),
            [minus, n] if minus.is("-") => (true, n),
            _ => return None,
        };
        if !literal.text.as_bytes().first()?.is_ascii_digit() {
            return None;
        }
        let text = literal.text.replace('_', "");
        let value = if let Some(hex) = text.strip_prefix("0x") {
            i128::from_str_radix(hex, 16).ok()?
        } else {
            text.parse::<i128>().ok()?
        };
        if neg {
            value.checked_neg()
        } else {
            Some(value)
        }
    }

    fn reversed(op: &str) -> &str {
        match op {
            "<" => ">",
            "<=" => ">=",
            ">" => "<",
            ">=" => "<=",
            same => same,
        }
    }

    // Recover each precondition from its entire syntax. In particular,
    // never use a bound from just one disjunct. A comparison between two
    // arguments is a TV premise and cannot authorize a lowering change.
    fn domains(
        item: &ast::RustItem,
        name: &str,
        inferred: &mut BTreeSet<String>,
    ) -> Result<BTreeSet<String>, String> {
        let unsupported = || {
            format!("{name}: --verify-codegen needs Boolean guards, guarded power-of-two masks, or comparisons of integer arguments, slice lengths or constants")
        };
        let mut expected = BTreeSet::new();
        if item.contract.requires.is_empty() {
            return Ok(expected);
        }
        let start = item
            .body
            .iter()
            .position(|t| t.is("("))
            .ok_or_else(unsupported)?;
        let end = item
            .body
            .iter()
            .position(|t| t.is(")"))
            .ok_or_else(unsupported)?;
        let args = item.body.get(start + 1..end).ok_or_else(unsupported)?;
        let project = |tokens: &[lexer::Token]| -> Option<String> {
            let (param, prefix) = match tokens {
                [arg] => (arg, "arg"),
                [arg, dot, len, open, close]
                    if dot.is(".") && len.is("len") && open.is("(") && close.is(")") =>
                {
                    (arg, "len")
                }
                _ => return None,
            };
            let index = args.split(|t| t.is(",")).position(
                |parts| matches!(parts, [p, colon, ..] if p.text == param.text && colon.is(":")),
            )?;
            Some(format!("{prefix}{index}"))
        };
        let scalar = |arg: &lexer::Token| {
            args.split(|t| t.is(","))
                .enumerate()
                .find_map(|(index, parts)| {
                    let [p, colon, ty] = parts else { return None };
                    (p.text == arg.text && colon.is(":")).then_some((index, ty.text.as_str()))
                })
        };
        let mut ranges = BTreeMap::new();
        let mut powers = BTreeSet::new();
        let mut nonzero = BTreeSet::new();
        let mut normalized = BTreeSet::new();
        for clause in &item.contract.requires {
            for atom in groups(&clause.expr, "&&").ok_or_else(unsupported)? {
                let alternatives = groups(atom, "||").ok_or_else(unsupported)?;
                if alternatives.len() > 1 {
                    if alternatives.len() > 64 {
                        return Err(unsupported());
                    }
                    let mut parts = Vec::new();
                    for tokens in alternatives {
                        let (left, op, right) = comparison_parts(tokens).ok_or_else(unsupported)?;
                        let (lhs, op, rhs) = if let Some(lhs) = project(left) {
                            (lhs, op, right)
                        } else {
                            (project(right).ok_or_else(unsupported)?, reversed(op), left)
                        };
                        let rhs = match project(rhs) {
                            Some(other) => other,
                            None => {
                                format!("const{}", domain_integer(rhs).ok_or_else(unsupported)?)
                            }
                        };
                        parts.push(format!("{lhs} {op} {rhs}"));
                    }
                    // No individual disjunct authorizes a range or elision.
                    let fact = format!("tv_compare {name} {}", parts.join(" || "));
                    inferred.insert(fact.clone());
                    expected.insert(fact);
                    continue;
                }
                let boolean = match atom {
                    [p] => Some((p, true)),
                    [not, p] if not.is("!") => Some((p, false)),
                    [a, op, b] if op.is("==") || op.is("!=") => {
                        let value = |t: &lexer::Token| t.text.parse::<bool>().ok();
                        value(b)
                            .map(|v| (a, v ^ op.is("!=")))
                            .or_else(|| value(a).map(|v| (b, v ^ op.is("!="))))
                    }
                    _ => None,
                };
                if let Some((arg, value)) = boolean {
                    let Some((index, "bool")) = scalar(arg) else {
                        return Err(unsupported());
                    };
                    let v = u8::from(value);
                    let fact = format!("param_range {name} {index} {v} {v} u");
                    inferred.insert(fact.clone());
                    expected.insert(fact);
                    continue;
                }
                let (left, op, right) = comparison_parts(atom).ok_or_else(unsupported)?;
                // The bit test alone also accepts zero in wrapping arithmetic.
                // Require an independent exclusion of zero before adding the
                // stronger param_pow2 fact, irrespective of conjunct order.
                let masked = match left {
                    [x, and, open, y, sub, one, close]
                        if and.is("&")
                            && open.is("(")
                            && x.text == y.text
                            && sub.is("-")
                            && one.text == "1"
                            && close.is(")")
                            && op == "=="
                            && matches!(right, [n] if n.text == "0") =>
                    {
                        Some(x)
                    }
                    _ => None,
                };
                if let Some(x) = masked {
                    let Some((index, "u8" | "u16" | "u32" | "u64" | "usize")) = scalar(x) else {
                        return Err(unsupported());
                    };
                    powers.insert(index);
                    continue;
                }
                let (param, lhs, op, rhs, swapped) = if let Some(lhs) = project(left) {
                    (left, lhs, op, right, false)
                } else {
                    (
                        right,
                        project(right).ok_or_else(unsupported)?,
                        reversed(op),
                        left,
                        true,
                    )
                };
                let other = project(rhs);
                if lhs.starts_with("len") || other.is_some() {
                    let right = match (other, rhs) {
                        (Some(projection), _) => projection,
                        (None, [n]) if lhs.starts_with("len") => {
                            let count = n
                                .text
                                .replace('_', "")
                                .parse::<u64>()
                                .map_err(|_| unsupported())?;
                            format!("const{count}")
                        }
                        _ => return Err(unsupported()),
                    };
                    let fact = format!("tv_compare {name} {lhs} {op} {right}");
                    inferred.insert(fact.clone());
                    expected.insert(fact);
                    continue;
                }
                let [param] = param else {
                    return Err(unsupported());
                };
                let (index, ty) = scalar(param).ok_or_else(unsupported)?;
                if swapped || clause.expr.iter().any(|t| t.is("(")) {
                    normalized.insert(index);
                }
                let sign = match ty {
                    "u8" | "u16" | "u32" | "u64" | "usize" => "u",
                    "i8" | "i16" | "i32" | "i64" | "isize" => "s",
                    _ => return Err(unsupported()),
                };
                let width = match ty {
                    "u8" | "i8" => 8,
                    "u16" | "i16" => 16,
                    "u32" | "i32" => 32,
                    _ => 64,
                };
                let value = domain_integer(rhs).ok_or_else(unsupported)?;
                if op == "!=" && value != 0 {
                    // A range cannot describe an excluded point in its
                    // interior. Record it only as a validation premise.
                    let fact = format!("tv_compare {name} {lhs} != const{value}");
                    inferred.insert(fact.clone());
                    expected.insert(fact);
                    continue;
                }
                if op == "!=" {
                    nonzero.insert(index);
                    if normalized.contains(&index) {
                        inferred.insert(format!("param_nonzero {name} {index}"));
                    }
                    expected.insert(format!("param_nonzero {name} {index}"));
                    continue;
                }
                let (lo, hi) = ranges
                    .entry((index, sign, width))
                    .or_insert((i128::MIN, i128::MAX));
                match op {
                    "==" => {
                        *lo = (*lo).max(value);
                        *hi = (*hi).min(value)
                    }
                    ">=" => *lo = (*lo).max(value),
                    "<=" => *hi = (*hi).min(value),
                    ">" => *lo = (*lo).max(value.checked_add(1).ok_or_else(unsupported)?),
                    "<" => *hi = (*hi).min(value.checked_sub(1).ok_or_else(unsupported)?),
                    _ => return Err(unsupported()),
                }
            }
        }
        for ((index, sign, width), (lo, hi)) in ranges {
            // The ordinary diagnostic summary only emits paired bounds.
            // A missing side of the interval is the ABI type's endpoint.
            let (min, max) = if sign == "s" {
                (-(1_i128 << (width - 1)), (1_i128 << (width - 1)) - 1)
            } else {
                (0, (1_i128 << width) - 1)
            };
            let range = (lo.max(min), hi.min(max));
            if range.0 > range.1 {
                return Err(unsupported());
            }
            if range.0 > 0 || range.1 < 0 {
                nonzero.insert(index);
            }
            let fact = format!("param_range {name} {index} {} {} {sign}", range.0, range.1);
            if lo == i128::MIN || hi == i128::MAX || normalized.contains(&index) {
                inferred.insert(fact.clone());
            }
            expected.insert(fact);
        }
        for index in powers {
            if !nonzero.contains(&index) {
                return Err(format!(
                    "{name}: the power-of-two mask needs a separate nonzero guard"
                ));
            }
            let fact = format!("param_pow2 {name} {index}");
            expected.insert(fact.clone());
            inferred.insert(fact);
        }
        Ok(expected)
    }

    fn validate(program: &Program, report: &ContractReport, facts: &str) -> Result<String, String> {
        if report.proved.is_empty()
            || report.results.len() != report.proved.len()
            || report.results.iter().any(|r| {
                !matches!(
                    r.verdict,
                    ContractVerdict::Proved {
                        method: ContractProofMethod::Smt,
                        vacuous_requires: false,
                        ..
                    }
                )
            })
        {
            return Err("--verify-codegen requires a nonempty set of nonvacuous SMT proofs".into());
        }
        let eligible = formal::control::elide::eligible_for_elision(program, report);
        let mut names = BTreeSet::new();
        let mut inferred = BTreeSet::new();
        let mut expected = BTreeSet::new();
        for item in &program.rust_items {
            let name = item.name.as_deref().ok_or("missing function name")?;
            let head = if item.body.first().is_some_and(|t| t.is("pub")) {
                &item.body[1..]
            } else {
                &item.body[..]
            };
            if item.keyword != "fn"
                || !head.first().is_some_and(|t| t.is("fn"))
                || !head.get(2).is_some_and(|t| t.is("("))
                || item.only.is_some()
                || !item.attrs.is_empty()
                || item.module_source.is_some()
                || item.contract.is_empty()
                || !names.insert(name.to_owned())
            {
                return Err(format!(
                    "{name}: --verify-codegen supports single files of distinct contracted functions"
                ));
            }
            let domain = domains(item, name, &mut inferred)?;
            if eligible.contains(name) {
                expected.insert(format!("no_overflow {name}"));
                expected.insert(format!("unreachable_trap {name}"));
            } else if !domain.is_empty() && item.body[0].is("pub") {
                // External callers remain unverified. These parameter-only
                // facts restrict TV and never authorize elision or llvm.assume.
                inferred.extend(domain.iter().cloned());
            } else {
                return Err(format!("{name}: no checkable codegen contract"));
            }
            expected.extend(domain);
        }
        if names != report.proved {
            return Err("source functions and contract proofs differ".into());
        }
        let mut lines = facts.lines();
        if lines.next() != Some("format 1") {
            return Err("unsupported proof facts".into());
        }
        let mut seen_extra = BTreeSet::new();
        for line in lines {
            let mut fields = line.split_whitespace();
            let kind = fields.next().ok_or("missing fact")?;
            let name = fields.next().ok_or("missing fact name")?;
            let is_extra = matches!(kind, "ret_range" | "inbounds_proj" | "param_noalias");
            if !names.contains(name)
                || (is_extra && (!eligible.contains(name) || !seen_extra.insert(line)))
                || (!is_extra && !expected.remove(line))
            {
                return Err(format!("unexpected or repeated codegen fact `{line}`"));
            }
        }
        if let Some(missing) = expected.difference(&inferred).next() {
            return Err(format!(
                "--verify-codegen cannot represent every proved contract. Missing `{missing}`"
            ));
        }
        let mut complete = facts.to_owned();
        for fact in expected {
            if !complete.ends_with('\n') {
                complete.push('\n');
            }
            complete.push_str(&fact);
            complete.push('\n');
        }
        Ok(complete)
    }

    struct Stage(PathBuf);
    impl Stage {
        fn new(parent: &Path) -> Result<Self, String> {
            fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            for n in 0..128 {
                let path = parent.join(format!(".codegen-{}-{n}", std::process::id()));
                match builder.create(&path) {
                    Ok(()) => return Ok(Self(path)),
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => return Err(format!("{}: {e}", path.display())),
                }
            }
            Err(format!(
                "cannot reserve a private build directory under {}",
                parent.display()
            ))
        }
    }
    impl Drop for Stage {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn absolute(path: &Path) -> Result<PathBuf, String> {
        std::path::absolute(path).map_err(|e| format!("{}: {e}", path.display()))
    }
    fn tool(tc: &backend::LocalToolchain, home: &Home) -> Result<PathBuf, String> {
        let exe = |dir: PathBuf| dir.join("target/release/mir-llvm");
        let path = if let Some(p) = std::env::var_os("MIR_LLVM").filter(|p| !p.is_empty()) {
            let p = PathBuf::from(p);
            if p.is_dir() {
                exe(p)
            } else {
                p
            }
        } else {
            // A locally built checkout can be newer than the installed
            // Rattle distribution. Match the driver to its own backend first.
            [
                home.root.join("rattle/rattle/tools/mir-llvm"),
                tc.sources.join("../mir-llvm"),
                tc.sources.join("tools/mir-llvm"),
            ]
            .into_iter()
            .map(exe)
            .find(|p| p.is_file())
            .ok_or("set MIR_LLVM to a mir-llvm executable with --verify-codegen support")?
        };
        path.canonicalize()
            .map_err(|e| format!("MIR_LLVM {}: {e}", path.display()))
    }

    fn checked(cmd: &mut Command, step: &str) -> Result<(), String> {
        let status = cmd
            .stdin(Stdio::null())
            .status()
            .map_err(|e| format!("cannot run {step}: {e}"))?;
        if !status.success() {
            return Err(format!("{step} failed ({status})"));
        }
        Ok(())
    }

    fn lower(tc: &backend::LocalToolchain, target: Target, name: &str) -> Command {
        let mut cmd = Command::new(&tc.rattle);
        cmd.args([
            "mir",
            "--crate-name",
            name,
            "--no-debug-assertions",
            name,
            "--library-crates",
            LIBRARIES,
        ]);
        if let Some(flag) = daemon::rattle_target_flag(target) {
            cmd.args(["--target", flag]);
        }
        cmd
    }
    fn interface(
        cmd: &mut Command,
        interfaces: &BTreeMap<&str, PathBuf>,
        name: &str,
    ) -> Result<(), String> {
        let path = interfaces
            .get(name)
            .ok_or_else(|| format!("missing release interface for {name}"))?;
        cmd.arg("--interface")
            .arg(path)
            .arg("--codegen-interface")
            .arg(path.with_extension("rtc"));
        Ok(())
    }

    // The daemon caches release interfaces and native bodies. mir-llvm
    // needs MIR too. Use the same target/compiler/library cache key and
    // publish the seven MIR files and their sidecars as a single directory.
    fn libraries(
        tc: &backend::LocalToolchain,
        target: Target,
        user: &mut Command,
    ) -> Result<Vec<PathBuf>, String> {
        let (key, specs) = daemon::ensure_stdlib_built(tc, target, true, crate::cargo::panic::Panics::Abort)?;
        let mut interfaces = BTreeMap::new();
        for spec in &specs {
            let (name, path) = spec.split_once('=').ok_or("invalid release library spec")?;
            interfaces.insert(name, absolute(Path::new(path))?);
        }
        let parent = tc.mir_cache.join("tv-release");
        let dir = parent.join(&key);
        if !dir.is_dir() {
            let stage = Stage::new(&parent)?;
            for (name, deps) in [
                ("core", ""),
                ("os", "core"),
                ("access", "core os"),
                ("heap", "core access os"),
                ("global", "core"),
                ("alloc", "core global"),
                ("std", "core access alloc global heap os"),
            ] {
                let mut cmd = lower(tc, target, name);
                for dep in deps.split_whitespace() {
                    interface(&mut cmd, &interfaces, dep)?
                }
                let file = stage.0.join(format!("{name}.rtm"));
                let root = tc.sources.join("library").join(name).join("src/lib.rt");
                checked(
                    cmd.arg("--output").arg(&file).arg(root),
                    &format!("rattle mir {name}"),
                )?;
                if !file.is_file() {
                    return Err(format!("missing release MIR for {name}"));
                }
            }
            if daemon::ensure_stdlib_built(tc, target, true, crate::cargo::panic::Panics::Abort)?.0 != key {
                return Err("the release toolchain changed during MIR generation".into());
            }
            if let Err(err) = fs::rename(&stage.0, &dir) {
                if !dir.is_dir() {
                    return Err(format!("cannot publish release MIR: {err}"));
                }
            }
        }
        let mut mir = Vec::new();
        for name in LIBRARIES.split(',') {
            interface(user, &interfaces, name)?;
            mir.push(dir.join(format!("{name}.rtm")));
        }
        Ok(mir)
    }

    fn darwin(cmd: &mut Command) -> Result<(), String> {
        // Ask the host compiler for the active deployment target without
        // applying any compiler flags or reading any files from the project.
        let info = Command::new("clang")
            .args([
                "-arch",
                "arm64",
                "-S",
                "-emit-llvm",
                "-x",
                "c",
                "-",
                "-o",
                "-",
            ])
            .stdin(Stdio::null())
            .output()
            .map_err(|e| format!("cannot query the macOS target with clang: {e}"))?;
        if !info.status.success() {
            return Err(format!(
                "clang target query failed: {}",
                String::from_utf8_lossy(&info.stderr)
            ));
        }
        let text = std::str::from_utf8(&info.stdout).map_err(|_| "invalid clang target output")?;
        for (flag, prefix) in [
            ("--target-triple", "target triple = \""),
            ("--target-datalayout", "target datalayout = \""),
        ] {
            let value = text
                .lines()
                .find_map(|l| l.strip_prefix(prefix)?.strip_suffix('"'))
                .ok_or("missing clang target information")?;
            cmd.args([flag, value]);
        }
        Ok(())
    }

    fn verify(
        req: &Request,
        name: &str,
        raw: &str,
        stripped: &str,
        facts: &str,
        report: &ContractReport,
    ) -> Result<(), String> {
        let home = Home::find()?;
        let mut tc = backend::BuildHost::choose()?.local_toolchain().ok_or(
            "--verify-codegen needs a local Rattle toolchain with library sources. \
             Set DANGER_TOOLCHAIN and unset DANGER_BUILD_HOST",
        )?;
        tc.rattle = absolute(&tc.rattle)?;
        tc.sources = absolute(&tc.sources)?;
        tc.mir_cache = absolute(&tc.mir_cache)?;
        let mut emit = Command::new(tool(&tc, &home)?);
        let mut user = lower(&tc, req.target, name);
        let libs = libraries(&tc, req.target, &mut user)?;
        let stage = Stage::new(&home.work.join("danger-build/codegen"))?;
        let input = stage.0.join("input.rtm");
        let pfacts = input.with_added_extension("pfacts");
        for (path, text) in [
            (input.with_added_extension("contracts.rs"), raw),
            (input.with_added_extension("rs"), stripped),
            (pfacts.clone(), facts),
        ] {
            fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        // Paths can appear in MIR source locations, so the verified source
        // has a fixed relative name independent of staging or output paths.
        checked(
            user.current_dir(&stage.0)
                .args(["--output", "input.rtm", "input.rtm.rs"]),
            "rattle mir",
        )?;
        emit.args(["emit", "--verify-codegen", "--proof-facts"])
            .arg(&pfacts)
            .args([
                "--lib",
                "--hosted",
                "--crate",
                name,
                "--target",
                req.target.name(),
            ]);
        if cfg!(target_os = "macos") && req.target == Target::Aarch64 {
            darwin(&mut emit)?;
        }
        let output = absolute(&req.output)?;
        let completed = emit
            .arg("--output")
            .arg(&output)
            .args(&libs)
            .arg(&input)
            // Run translation validation against Danger's built-in pure-.dg Z3 engine.
            .env("DANGER_Z3", formal::z3::prepare()?)
            .env("DANGER_TV_DRIVER", "1")
            .stdin(Stdio::null())
            .stderr(Stdio::inherit())
            .output()
            .map_err(|e| format!("cannot run mir-llvm --verify-codegen: {e}"))?;
        if !completed.status.success() {
            return Err(format!(
                "mir-llvm --verify-codegen failed ({})",
                completed.status
            ));
        }
        // A successful exit from an older or misconfigured backend cannot
        // silently turn this command into an ordinary object build.
        let bundle = output.with_added_extension("tv");
        let inputs = bundle.join("inputs");
        let archived = inputs.join(format!("{}.rtm", libs.len()));
        let read = |path: &Path| {
            fs::read(path).map_err(|e| format!("missing TV evidence {}: {e}", path.display()))
        };
        let bytes = read(&output)?;
        if bytes.is_empty()
            || bytes != read(&bundle.join("code.o"))?
            || read(&archived)? != read(&input)?
            || read(&archived.with_added_extension("rs"))? != stripped.as_bytes()
            || read(&archived.with_added_extension("contracts.rs"))? != raw.as_bytes()
            || read(&inputs.join("0.pfacts"))? != facts.as_bytes()
        {
            return Err(
                "the translation evidence differs from the verified build inputs or object".into(),
            );
        }
        let mut expected = format!(
            "verified-codegen 1 {}\n",
            cli::toolchain::sha256_bytes(&bytes)
        );
        for f in &report.proved {
            let receipt = read(&bundle.join(format!("{f}.tvcert")))?;
            if receipt.is_empty() {
                return Err(format!("missing translation certificate for {f}"));
            }
            expected.push_str(&format!("{f} {}\n", cli::toolchain::sha256_bytes(&receipt)));
        }
        if completed.stdout != expected.as_bytes() {
            return Err("missing or inconsistent mir-llvm verification report".into());
        }
        println!(
            "Verified {} functions in {}. Evidence in {}",
            report.proved.len(),
            req.output.display(),
            req.output.with_added_extension("tv").display()
        );
        Ok(())
    }

    /// Keep the actual bytes used by check --prove --output. Independently
    /// compare the remaining tokens against the verifier's parsed bodies.
    /// This also refuses extra model items or parser rewrites outside Rust.
    fn source_for_mir(program: &Program, text: &str) -> Result<String, String> {
        let stripped = cargo::contracts::strip_attributes(text)?;
        let plain = lexer::lex(&stripped).map_err(|e| e.to_string())?;
        let mut verified = Vec::new();
        for item in &program.rust_items {
            if item
                .body
                .windows(3)
                .any(|w| w[0].is("#") && w[1].is("[") && !w[2].is("invariant"))
            {
                return Err("only loop invariants are supported inside verified functions".into());
            }
            let body = cargo::contracts::strip_attributes(&lexer::render(&item.body))?;
            verified.extend(lexer::lex(&body).map_err(|e| e.to_string())?);
        }
        if plain
            .iter()
            .map(|t| &t.text)
            .ne(verified.iter().map(|t| &t.text))
            || plain
                .iter()
                .any(|t| matches!(t.text.as_str(), "#" | "unsafe" | "extern" | "mod"))
            || plain.iter().filter(|t| t.is("fn")).count() != program.rust_items.len()
            || plain.windows(3).any(|v| {
                v[0].is_ident() && v[1].is("!") && matches!(v[2].text.as_str(), "(" | "{" | "[")
            })
        {
            return Err("--verify-codegen requires plain standalone Rust functions without modules, macros or other attributes".into());
        }
        Ok(stripped)
    }

    // Called after the normal help dispatcher has printed a page. Restrict
    // the extra section to build, including its short command and help alias.
    pub(super) fn on_help_page(args: &[std::ffi::OsString]) {
        let command = match args {
            [help, cmd] if help == "help" => cmd,
            [cmd, ..] => cmd,
            [] => return,
        };
        if command == "build" || command == "b" {
            help();
        }
    }

    fn help() {
        println!(
            "\nVerified native objects\n  {USAGE}\n\
             Prove each contract, then validate MIR, LLVM -O3 and the native object.\n\
             Use a standalone Rust file with contracts on every function.\n\
             FILE.o.tv/ holds the per-function .tvcert files and proofs.\n\
             Replay with mir-llvm replay-codegen FILE.o.\n\
             Requires a local Rattle toolchain, LLVM and AnTT."
        );
    }

    pub(super) fn run() -> Result<ExitCode, String> {
        let mut raw: Vec<_> = std::env::args_os().skip(1).collect();
        // Keep the normal +toolchain semantics, including help without
        // invoking rustup. Do not forward a TV request to a Cargo plugin.
        if raw
            .first()
            .is_some_and(|arg| arg.as_encoded_bytes().starts_with(b"+"))
        {
            if !matches!(raw.get(1).and_then(|cmd| cmd.to_str()), Some("build" | "b")) {
                return Err(USAGE.into());
            }
            if let Some(code) = cli::projects::route(&mut raw)? {
                return Ok(code);
            }
        }
        let args = raw
            .into_iter()
            .map(|s| s.into_string().map_err(|_| "expected UTF-8 arguments"))
            .collect::<Result<Vec<_>, _>>()?;
        if matches!(args.first().map(String::as_str), Some("build" | "b"))
            && args
                .iter()
                .take_while(|a| *a != "--")
                .any(|a| matches!(a.as_str(), "--help" | "-h"))
        {
            help();
            return Ok(ExitCode::SUCCESS);
        }
        let req = parse(&args)?;
        let source = &req.file;
        let display = source.display().to_string();
        let text = fs::read_to_string(source).map_err(|e| format!("{display}: {e}"))?;
        let locate = |e| located(&display, &text, e);
        let tokens = lexer::lex(&text).map_err(locate)?;
        let program = parser::parse(tokens).map_err(locate)?;
        deprecations::record(&display, &program.deprecations);
        let invocation = Invocation {
            command: "build".into(),
            file: source.clone(),
            ..Default::default()
        };
        let (code, report) = contract_report(&invocation, source, &program, None, None)?;
        if code != ExitCode::SUCCESS {
            return Ok(code);
        }
        let facts = formal::control::elide::emit_proof_facts(&program, &report);
        let facts = validate(&program, &report, &facts)?;
        let stripped = source_for_mir(&program, &text)?;
        let name = sanitize_crate_name(
            source
                .file_stem()
                .and_then(|s| s.to_str())
                .ok_or("missing crate name")?,
        );
        if LIBRARIES.split(',').any(|lib| lib == name) {
            return Err(format!("reserved Rattle library name {name}"));
        }
        verify(&req, &name, &text, &stripped, &facts, &report)?;
        Ok(ExitCode::SUCCESS)
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn request(s: &str) -> Result<Request, String> {
            let args: Vec<_> = s.split_whitespace().map(str::to_owned).collect();
            parse(&args)
        }

        #[test]
        fn codegen_compiles_the_checked_bodies_only() {
            let text = "#[ensures(|r| r == n)]
pub fn count(n:u32)->u32 { let mut i:u32 = 0;
#[invariant(i<=n)]
while i<n { i=i+1; } i }";
            let program = parser::parse(lexer::lex(text).unwrap()).unwrap();
            let clean = source_for_mir(&program, text).unwrap();
            assert_eq!(clean, cargo::contracts::strip_attributes(text).unwrap());
            assert!(!clean.contains("#["));
            assert!(source_for_mir(&program, &text.replace("i+1", "i+2")).is_err());
            assert!(source_for_mir(&program, &format!("mod unchecked;\n{text}")).is_err());
            assert!(source_for_mir(&program, &format!("#[cfg(unix)]\n{text}")).is_err());
        }

        #[test]
        fn codegen_flag_does_not_change_program_arguments() {
            let args = ["run", "example.rs", "--", "--verify-codegen"].map(str::to_owned);
            assert!(!requested(&args));
            let args = ["build", "example.rs", "--verify-codegen=false"].map(str::to_owned);
            assert!(requested(&args));
            assert!(parse(&args).is_err());
        }

        #[test]
        fn codegen_rejects_ambiguous_and_unverified_build_options() {
            let base = "build kernel.rs --release --verify-codegen";
            for bad in [
                "run kernel.rs --release --verify-codegen",
                "build kernel.rs --verify-codegen",
                "build Cargo.toml --release --verify-codegen",
                "build kernel.rt --release --verify-codegen",
                "build kernel.rs --release --verify-codegen -o kernel.rs",
            ] {
                assert!(request(bad).is_err(), "{bad}")
            }
            for extra in [
                "--backend rustc",
                "--target riscv64",
                "--trust-deps",
                "--unproved",
                "--proof-facts user.pfacts",
                "-- --cfg custom",
                "--variant broken",
                "-o a.o --output b.o",
                "--output=kernel.ll",
                "--libc musl",
                "--release",
                "second.rs",
            ] {
                assert!(request(&format!("{base} {extra}")).is_err(), "{extra}");
            }
            if cfg!(any(target_os = "linux", target_os = "macos")) {
                assert_eq!(request(base).unwrap().output, Path::new("kernel.o"));
                let r = request(&format!(
                    "{base} --lib --backend llvm --target aarch64 -o obj.o"
                ))
                .unwrap();
                assert_eq!(r.target, Target::Aarch64);
                assert_eq!(r.output, Path::new("obj.o"));
            }
        }

        #[test]
        fn codegen_uses_the_abi_endpoint_for_one_sided_ranges() {
            for (ty, clause, range) in [
                ("u8", "x < 200", "0 199 u"),
                ("i16", "x > -5", "-4 32767 s"),
                ("i32", "x <= 0", "-2147483648 0 s"),
                ("u64", "x >= 42", "42 18446744073709551615 u"),
            ] {
                let source = format!(
                    "#[requires({clause})] #[ensures(|r| r == x)] pub fn f(x: {ty}) -> {ty} {{ x }}"
                );
                let program = parser::parse(lexer::lex(&source).unwrap()).unwrap();
                let report = formal::control::contracts::verify("kernel", &program, &[]);
                let facts = formal::control::elide::emit_proof_facts(&program, &report);
                let complete = validate(&program, &report, &facts).unwrap();
                assert!(
                    complete
                        .lines()
                        .any(|l| l == format!("param_range f 0 {range}")),
                    "{complete}"
                );
            }
        }

        #[test]
        fn codegen_retains_cross_parameter_and_slice_guards() {
            let text = "#[requires(i < bytes.len() && bytes.len() > 0)]
                #[ensures(|r| r <= 255)]
                pub fn get(bytes: &[u8], i: usize) -> u32 { bytes[i] as u32 }
                #[requires(x <= y)] #[ensures(|r| r == y - x)]
                pub fn gap(x: u32, y: u32) -> u32 { y - x }";
            let program = parser::parse(lexer::lex(text).unwrap()).unwrap();
            let report = formal::control::contracts::verify("kernel", &program, &[]);
            let complete = validate(&program, &report, "format 1\n").unwrap();
            for premise in [
                "tv_compare get arg1 < len0",
                "tv_compare get len0 > const0",
                "tv_compare gap arg0 <= arg1",
            ] {
                assert!(complete.lines().any(|s| s == premise), "{complete}");
            }
            for different in [
                "i < bytes.len() || i == 0",
                "i + 1 < bytes.len()",
                "i < bytes.capacity()",
            ] {
                let source = text.replace("i < bytes.len()", different);
                let other = parser::parse(lexer::lex(&source).unwrap()).unwrap();
                assert!(
                    validate(&other, &report, "format 1\n").is_err(),
                    "{different}"
                );
            }
        }

        #[test]
        fn codegen_normalizes_entire_conjuncts_and_checks_boolean_types() {
            let facts = |clause: &str| {
                let text = format!(
                    "#[requires({clause})] #[ensures(|r| r == x)] pub fn f(x: u32, b: bool) -> u32 {{ x }}"
                );
                let p = parser::parse(lexer::lex(&text).unwrap()).unwrap();
                domains(&p.rust_items[0], "f", &mut BTreeSet::new())
            };
            for (clause, expected) in [
                ("b", 1),
                ("b == true", 1),
                ("false != b", 1),
                ("!b", 0),
                ("true != b", 0),
                ("b == false", 0),
            ] {
                let expr = format!("(({clause}) && ((3 < x) && (9 >= x)))");
                let result = facts(&expr).unwrap();
                assert_eq!(
                    result,
                    BTreeSet::from([
                        "param_range f 0 4 9 u".to_owned(),
                        format!("param_range f 1 {expected} {expected} u"),
                    ]),
                    "{expr}"
                );
            }
            assert_eq!(
                facts("b && (x == 4 || x == 9)").unwrap(),
                BTreeSet::from([
                    "param_range f 1 1 1 u".into(),
                    "tv_compare f arg0 == const4 || arg0 == const9".into(),
                ])
            );
            for clause in [
                "x",
                "!x",
                "x == false",
                "0 == b",
                "b && (x == 4 || x + 1 == 9)",
                "(x == 4 || b) && (9 > x)",
                "(x + 1) < 2",
                "!(x < 3 && x != 0)",
            ] {
                assert!(facts(clause).is_err(), "{clause}");
            }
        }

        #[test]
        fn codegen_does_not_strengthen_a_disjunctive_domain() {
            let text = "#[requires(y != 0 && (x != -2147483648 || y != -1))]
                #[ensures(|r| r == x / y)] pub fn q(x: i32, y: i32) -> i32 { x / y }";
            let program = parser::parse(lexer::lex(text).unwrap()).unwrap();
            let report = formal::control::contracts::verify("guard", &program, &[]);
            let complete = validate(&program, &report, "format 1\n").unwrap();
            assert_eq!(
                complete,
                concat!(
                    "format 1\nparam_nonzero q 1\n",
                    "tv_compare q arg0 != const-2147483648 || arg1 != const-1\n"
                )
            );
            for fact in [
                "tv_compare q arg0 != const-2147483648",
                "tv_compare q arg1 != const-1",
                "param_range q 0 -2147483647 2147483647 s",
                "no_overflow q",
                "unreachable_trap q",
            ] {
                let supplied = format!("format 1\n{fact}\n");
                assert!(validate(&program, &report, &supplied).is_err(), "{fact}");
            }
            let facts = |clause: &str| {
                let text = format!(
                    "#[requires({clause})] #[ensures(|r| r == x)] pub fn f(x: u32, y: u32) -> u32 {{ x }}"
                );
                let p = parser::parse(lexer::lex(&text).unwrap()).unwrap();
                domains(&p.rust_items[0], "f", &mut BTreeSet::new())
            };
            assert_eq!(
                facts("(0x5 < y || (x >= y || x == 2)) && (2 == x || y != 0)").unwrap(),
                BTreeSet::from([
                    "tv_compare f arg1 > const5 || arg0 >= arg1 || arg0 == const2".into(),
                    "tv_compare f arg0 == const2 || arg1 != const0".into(),
                ])
            );
            for mixed in [
                "x == 2 || x == 3 && y != 9",
                "x == 2 && x == 3 || y != 9",
                "x == 2 || (x == 3 && y != 9)",
                "(x != 0 || y != 0) && (x & (x - 1)) == 0",
            ] {
                assert!(facts(mixed).is_err(), "{mixed}");
            }
        }

        #[test]
        fn codegen_preserves_excluded_values_in_both_operand_orders() {
            let text = "#[requires(x != -1 && 0 != x)] #[ensures(|r| r == x)]
                pub fn f(x: i32) -> i32 { x }
                #[requires(11 != y)] #[ensures(|r| r == y)]
                pub fn g(y: u8) -> u8 { y }";
            let program = parser::parse(lexer::lex(text).unwrap()).unwrap();
            let report = formal::control::contracts::verify("guard", &program, &[]);
            let complete = validate(&program, &report, "format 1\n").unwrap();
            for guard in [
                "param_nonzero f 0",
                "tv_compare f arg0 != const-1",
                "tv_compare g arg0 != const11",
            ] {
                assert!(complete.lines().any(|s| s == guard), "{complete}");
            }
            assert!(!complete.contains("no_overflow") && !complete.contains("param_range"));
        }

        #[test]
        fn codegen_never_infers_nonzero_from_the_mask_alone() {
            let facts = |clause: &str| {
                let text = format!(
                    "#[requires({clause})] #[ensures(|r| r == x)] pub fn f(x: u32, y: u32) -> u32 {{ x }}"
                );
                let p = parser::parse(lexer::lex(&text).unwrap()).unwrap();
                domains(&p.rust_items[0], "f", &mut BTreeSet::new())
            };
            for clause in [
                "x != 0 && (x & (x - 1)) == 0",
                "x & (x - 1) == 0 && 0 != x",
                "x > 0 && (x & (x - 1)) == 0",
            ] {
                assert!(
                    facts(clause).unwrap().contains("param_pow2 f 0"),
                    "{clause}"
                );
            }
            for clause in [
                "(x & (x - 1)) == 0",
                "y != 0 && (x & (x - 1)) == 0",
                "x != 0 && (y & (x - 1)) == 0",
                "x != 0 && (x & (x - 2)) == 0",
                "x != 0 && (x & (x - 1)) != 0",
                "x != 0 || (x & (x - 1)) == 0",
            ] {
                assert!(facts(clause).is_err(), "{clause}");
            }
        }

        #[test]
        fn codegen_requires_exact_domains_and_complete_fact_coverage() {
            let text = "#[requires(x >= 0 && x <= 31)] #[ensures(|r| r == x)] fn helper(x: i32) -> i32 { x }
                #[ensures(|r| r == y)] pub fn second(y: u32) -> u32 { y }";
            let program = parser::parse(lexer::lex(text).unwrap()).unwrap();
            let report = formal::control::contracts::verify("kernel", &program, &[]);
            let facts = formal::control::elide::emit_proof_facts(&program, &report);
            validate(&program, &report, &facts).unwrap();
            for invalid in [
                facts.replace("0 31 s", "0 32 s"),
                facts.replace("0 31 s", "1 31 s"),
                facts.replace("no_overflow second\n", ""),
                format!("{facts}param_nonzero helper 0\n"),
                format!("{facts}no_overflow undeclared\n"),
                String::from("format 1\n"),
            ] {
                assert!(validate(&program, &report, &invalid).is_err(), "{invalid}");
            }
            let disjunction = text.replace("x >= 0 && x <= 31", "x >= 0 && x <= 31 || x == 42");
            let changed = parser::parse(lexer::lex(&disjunction).unwrap()).unwrap();
            assert!(validate(&changed, &report, &facts).is_err());
        }
    }
}

fn drive() -> Result<ExitCode, String> {
    let raw = std::env::args_os().skip(1).collect::<Vec<_>>();
    if digest::records(&raw) {
        return digest::recorded_check(raw, drive_args);
    }
    drive_args(raw)
}

fn drive_args(mut raw: Vec<std::ffi::OsString>) -> Result<ExitCode, String> {
    if let Some(result) = daemon::dispatch(&raw)? {
        return Ok(result);
    }
    cargo::protect_program_args(&mut raw)?;
    // Project aliases and explicit Cargo commands can exec before dispatch.
    // Only a program's own argv (after --) may contain an unrelated --prove.
    let mut args = raw.iter().skip_while(|arg| arg.as_encoded_bytes().starts_with(b"+"));
    let command = args.next().and_then(|arg| arg.to_str());
    let checking = matches!(command, Some("check" | "c"));
    let planning = command == Some("plan");
    let building = matches!(command, Some("build" | "b" | "run" | "r"))
        && args.clone().take_while(|arg| *arg != "--").any(|arg| Path::new(arg).extension().is_some_and(|e| e == "dg"));
    let mut proving = false;
    let mut forwarded = false;
    for arg in args {
        forwarded |= arg == "--";
        if arg == "--prove" || arg.as_encoded_bytes().starts_with(b"--prove=") {
            if checking && forwarded {
                return Err("place --prove before the explorer argument separator `--`".into());
            }
            if !checking && !building && !planning && !forwarded {
                return Err("--prove requires `danger check` on a .dg model, or `danger build` or `danger run` on a .dg file".into());
            }
            proving = !forwarded && !planning;
        }
    }
    if let Some(result) = cli::projects::route(&mut raw)? {
        return Ok(result);
    }
    if let Some(result) = cli::early(&raw)? {
        verified_codegen::on_help_page(&raw);
        return Ok(result);
    }
    if !proving {
        if let Some(result) = go::dispatch(&raw)? {
            return Ok(result);
        }
    }
    if let Some(result) = cargo::dispatch(&mut raw, proving)? {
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
    drive_model(&invocation, &invocation.file)
}

/// `danger build FILE.dg --functions`: the functions as a freestanding object with a C ABI ([`cabi`]).
fn build_functions(invocation: &Invocation, source: &Source) -> Result<ExitCode, String> {
    let host = match std::env::consts::ARCH {
        "x86_64" => Target::X86_64,
        "riscv64" => Target::Riscv64,
        _ => Target::Aarch64,
    };
    let target = invocation.target.unwrap_or(host);
    let emit = invocation.emit_kind.unwrap_or_else(|| match &invocation.output {
        Some(o) if o.extension().is_some_and(|e| e == "o") => cabi::Emit::Object,
        _ => cabi::Emit::Archive,
    });
    let variants: String = invocation.variants.iter().map(|v| format!("+{v}")).collect();
    let dir = source.home.work.join("danger-build/cabi").join(&source.key).join(format!("{}{variants}-{}", source.stem, target.name()));
    let output = invocation.output.clone().unwrap_or_else(|| match emit {
        cabi::Emit::Object => dir.join(format!("{}.o", source.stem)),
        cabi::Emit::Archive => dir.join(format!("lib{}.a", source.stem)),
    });
    let built = cabi::build(&cabi::Request {
        program: &source.program,
        display: &source.display,
        stamp: source.stamp(),
        prefix: invocation.prefix.clone().unwrap_or_else(|| cabi::default_prefix(&source.stem)),
        exports: invocation.exports.clone(),
        emit,
        target,
        variants: &invocation.variants,
        release: invocation.release,
        refuse_panics: invocation.refuse_panics.unwrap_or(false),
        target_cpu: invocation.target_cpu.as_deref(),
        // Each build its own, so that two builds of one file at once do not share a crate.
        work: dir.join(format!("work-{}", std::process::id())),
        shared: source.home.shared(),
        output: output.clone(),
        verbose: invocation.verbose,
    })?;
    if invocation.verbose {
        eprintln!("danger: header {}, {} exports{}", built.header.display(), built.exports.len(), if built.protected { ", BTI and PAC" } else { "" });
    }
    println!("{}", output.display());
    Ok(ExitCode::SUCCESS)
}

fn drive_model(invocation: &Invocation, file: &Path) -> Result<ExitCode, String> {
    if let Some(git_ref) = &invocation.protect_specs {
        let check = protect_specs::check_file(file, git_ref)?;
        if !check.is_ok() {
            return Ok(protect_specs::emit_failure(&invocation.command, file, &check, invocation.json));
        }
    }
    let mut source = Source::load(file)?;
    source.quiet_stderr = invocation.json;
    // The local explorer looks for a bug before it waits for a proof.
    let searches_first = invocation.prove && invocation.command == "check"
        && invocation.explorer != Some(Explorer::Mir) && !source.program.unwinds;
    if searches_first {
        return drive_loaded_model(invocation, file, source, None);
    }
    let analysis = formal::Analysis::check(invocation, [(source.stem.as_str(), &source)])?;
    if let Some(code) = cli::report::start_analysis(invocation, analysis.as_ref(), false) {
        return Ok(code);
    }
    drive_loaded_model(invocation, file, source, analysis.as_ref())
}

fn drive_loaded_model(invocation: &Invocation, file: &Path, source: Source, analysis: Option<&formal::Analysis>) -> Result<ExitCode, String> {
    drive_loaded_model_with_claims(invocation, file, source, analysis, &[])
}

fn drive_loaded_model_with_claims(
    invocation: &Invocation,
    file: &Path,
    mut source: Source,
    analysis: Option<&formal::Analysis>,
    extra_claims: &[danger_rt::claims::Claim],
) -> Result<ExitCode, String> {
    source.show_timings = invocation.verbose;
    source.validate_case(&invocation.variants, invocation.model.as_deref(), invocation.spec.as_deref())?;
    let explorer = invocation.explorer.unwrap_or(Explorer::Prototype);
    if invocation.command == "test" {
        return suite::file(invocation, &source);
    }
    if invocation.command == "check" && !invocation.prove && invocation.trace.is_none() {
        let mut model_program = source.program.clone();
        if model_program.apply_model(invocation.model.as_deref()).is_ok() {
            if let Some(wide) = model::wide_spec_domain(&model_program, invocation.spec.as_deref()) {
                let message = wide.message();
                let case = cli::report::Case::selected(invocation);
                let report = search::refused_report(&source, &case, &message);
                let output = backend::ExploreOutput {
                    exit_code: 3,
                    stdout: format!("RESULT: REFUSED\nerror: {message}\n"),
                    stderr: String::new(),
                    report: Some(Box::new(report)),
                };
                let which = if explorer == Explorer::Mir { "mir" } else { "local" };
                return Ok(cli::report::checked_model(invocation, which, output, analysis));
            }
        }
    }
    if invocation.command == "check" && explorer == Explorer::Mir {
        let started = Instant::now();
        let output = backend::Explore {
            source: file,
            project_root: None,
            crate_name: &source.stem,
            danger_model: true,
            unwinds: source.program.unwinds,
            edition: "2021",
            variants: &invocation.variants,
            model: invocation.model.as_deref(),
            spec: invocation.spec.as_deref(),
            fine: invocation.fine,
            passthrough: &invocation.passthrough,
            stream: !invocation.json && !invocation.quiet_mir,
        }
        .run()?;
        if invocation.verbose { eprintln!("danger: mir explorer {:.2} s", started.elapsed().as_secs_f64()); }
        let mut output = output;
        let case = cli::report::Case::selected(invocation);
        relaxed::judge(&mut output, invocation, &source, &case);
        search::mir(&mut output, invocation, Some((&source, &case)));
        prove_into(&mut output, analysis);
        return Ok(cli::report::checked_model(invocation, "mir", output, analysis));
    }
    if invocation.command == "check" && source.program.unwinds {
        return Err(cli::report::unwind_notice(invocation));
    }
    if invocation.prove && matches!(invocation.command.as_str(), "build" | "run") {
        source.facts = facts::Facts::prove(invocation, &source)?;
    }
    let explained = |message| {
        if source.program.unwinds {
            format!("experimental unwind program. The local frontend cannot lower this source.\n{message}")
        } else { message }
    };
    if invocation.functions && invocation.command == "build" {
        return build_functions(invocation, &source);
    }
    if invocation.functions || invocation.records.is_some() {
        let records = &source.program.records;
        if invocation.records.is_some() && !invocation.abi && records.is_empty() && source.program.codes.is_empty() {
            return Err(format!("{}: no `record NAME packs TYPE {{ .. }}` or `codes NAME: TYPE {{ .. }}` to emit", source.display));
        }
        let prod = match &invocation.prod {
            Some(p) => {
                let text = std::fs::read_to_string(p).map_err(|e| format!("cannot read {}: {e}", p.display()))?;
                Some(lexer::lex(&text).map_err(|e| located(&p.display().to_string(), &text, e))?)
            }
            None => None,
        };
        let at = |e: diag::Error| located(&source.display, &source.text, e);
        let text = match invocation.records.as_deref() {
            Some("rust") if invocation.abi => abi::rust(&source.program, prod.as_deref(), &source.display, &invocation.enum_prefixes).map_err(at)?,
            Some("cpp") if invocation.abi => {
                let namespace = invocation.namespace.clone().unwrap_or_else(|| {
                    let stem: String = source.stem.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
                    format!("{stem}_abi")
                });
                abi::cpp(&source.program, prod.as_deref(), &source.display, &namespace, &source.stem, &invocation.enum_prefixes).map_err(at)?
            }
            Some("rust") => records::rust_file(records, &source.program.codes, &source.display),
            Some(_) => {
                let namespace = invocation.namespace.clone().unwrap_or_else(|| {
                    let stem: String = source.stem.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
                    format!("{stem}_records")
                });
                records::cpp_header(records, &source.program.codes, &source.display, &namespace)
            }
            None => match invocation.tests.as_deref() {
                Some(lang) => {
                    let prefix = invocation.prefix.clone().unwrap_or_else(|| cabi::default_prefix(&source.stem));
                    cabi::decision_tests(&source.program, &prefix, lang, &invocation.variants).map_err(|why| format!("{}: {why}", source.display))?
                }
                None => gen::functions(&source.program).map_err(|why| format!("{}: {why}", source.display))?,
            },
        };
        // The build that wrote the file, and what it read, on its second line.
        let text = match text.split_once('\n') {
            Some((first, rest)) => format!("{first}\n// {}\n{rest}", source.stamp()),
            None => text,
        };
        if let Some(path) = &invocation.check {
            let had = std::fs::read_to_string(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
            let same = |a: &str, b: &str| a == b || (a.starts_with("// Danger ") && stampless(a) == stampless(b));
            let (theirs, ours): (Vec<&str>, Vec<&str>) = (had.lines().collect(), text.lines().collect());
            let first = (0..theirs.len().max(ours.len())).find(|&i| !same(theirs.get(i).copied().unwrap_or(""), ours.get(i).copied().unwrap_or("")));
            return Ok(match first {
                None if had.ends_with('\n') == text.ends_with('\n') => {
                    println!("{} is current", path.display());
                    ExitCode::SUCCESS
                }
                at => {
                    let line = at.unwrap_or(theirs.len());
                    println!("{} is stale: line {} differs from a fresh emit", path.display(), line + 1);
                    println!("  file:  {}", theirs.get(line).copied().unwrap_or("(end of file)"));
                    println!("  fresh: {}", ours.get(line).copied().unwrap_or("(end of file)"));
                    ExitCode::from(1)
                }
            });
        }
        match &invocation.output {
            Some(path) => {
                std::fs::write(path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
                println!("{}", path.display());
            }
            None => print!("{text}"),
        }
        return Ok(ExitCode::SUCCESS);
    }
    if invocation.command != "check" {
        if let Some(why) = gen::impure_param(&source.program) {
            return Err(format!("{}: {why}", source.display));
        }
        let lock = home::lock(&source.crate_dir)?;
        source.lib = invocation.lib && invocation.command == "build";
        source.generate(invocation.model.as_deref(), invocation.backend.unwrap_or(Backend::Rustc)).map_err(explained)?;
        if invocation.command == "emit" {
            let stamp = source.crate_dir.join("danger-stamp.txt");
            std::fs::write(&stamp, format!("{}\n", source.stamp())).map_err(|e| format!("cannot write {}: {e}", stamp.display()))?;
            println!("{}", source.crate_dir.display());
            return Ok(ExitCode::SUCCESS);
        }
        return source.drive_native(invocation, lock);
    }
    // What is wrong with the program is said before anything of a search.
    source.lower(invocation.model.as_deref(), false).map_err(explained)?;
    cli::report::local_intro(invocation, &source);
    let checker = search::Checker::new(&source, invocation.model.as_deref(), &invocation.variants);
    let case = cli::report::Case::selected(invocation);
    let show = if invocation.json { search::Show::Nothing } else { search::Show::Everything };
    if !invocation.prove {
        let output = checker.explore(invocation, &case, show, None)?;
        return Ok(cli::report::checked_model(invocation, "local", output, analysis));
    }
    let mut proof = None;
    let mut output = search::with_proof(&checker, invocation, &case, show, true, || {
        let mut answers = if let Some(done) = analysis {
            done.answers(None)
        } else {
            let name = invocation.module.as_deref().unwrap_or(&source.stem);
            let found = formal::Analysis::check(invocation, [(name, &source)])?;
            let out = found.as_ref().map(|a| a.answers(None)).unwrap_or_default();
            proof = found;
            out
        };
        answers.extend(extra_claims.iter().cloned());
        Ok(answers)
    })?;
    if !extra_claims.is_empty() {
        let report = output.report.get_or_insert_with(Box::default);
        if !extra_claims.iter().all(|c| report.ids().any(|(_, id)| id == c.id)) {
            report.proved(extra_claims);
        }
    }
    let proof = proof.as_ref().or(analysis);
    if let Some(code) = cli::report::start_analysis(invocation, proof, false) {
        return Ok(code);
    }
    Ok(cli::report::checked_model(invocation, "local", output, proof))
}

/// Adds what the prover answered to what an explorer did.
fn prove_into(output: &mut backend::ExploreOutput, analysis: Option<&formal::Analysis>) {
    if let (Some(report), Some(analysis)) = (&mut output.report, analysis.filter(|a| a.proves())) {
        report.proved(&analysis.answers(None));
    }
}

fn verdict_of(output: &str) -> Option<Verdict> {
    let mut replay = false;
    let mut lines = output.lines().peekable();
    while let Some(line) = lines.next() {
        // The MIR interpreter indents the ending under the replay trace.
        if line == "Replay:" { replay = true; }
        let line = if replay { line.strip_prefix("  ").unwrap_or(line) } else { line };
        for kind in ["INVARIANT", "TRANSITION", "REFINEMENT", "LIVENESS", "TRACE"] {
            if let Some(rest) = line.strip_prefix(&format!("{kind} VIOLATED: `")) {
                let name = rest.split('`').next().unwrap_or_default();
                let name = name.strip_prefix("eventually always ").unwrap_or(name);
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
                return Some(Verdict::Violates(vec![name.to_string()]));
            }
        }
        // MIR reports the barrier before printing the panic site. An
        // expectation echoed in a counterexample is never a verdict.
        if line.starts_with("BARRIER ABORT")
            || (line.starts_with("the run aborted (UserAbort)") && line.contains("; a panic aborts at a barrier: "))
        {
            return Some(Verdict::Barrier);
        }
        if line.starts_with("OVERFLOW") || line.contains("with overflow") || line.contains("Overflow") || line.contains("overflowed") {
            return Some(Verdict::Overflow);
        }
        // Rust writes what a panic says on the line after its place.
        if line.contains("panicked at") && lines.peek().is_some_and(|said| said.trim_start().starts_with("attempt to ") && said.contains("overflow")) {
            return Some(Verdict::Overflow);
        }
        if line.starts_with("ASSERTION FAILED") || line.contains("panicked at") || line.starts_with("panicked: ") || line.starts_with("Panic") {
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
