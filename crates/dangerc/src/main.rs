mod ast;
mod diag;
mod gen;
mod lexer;
mod model;
mod native;
mod parser;
mod sema;
#[cfg(test)]
mod tests;

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

const USAGE: &str = "usage:
  danger check <file.dg> [--feature NAME]... [--fine] [-- checker options: --max-states N, --no-liveness]
      Model-check the program: explore every interleaving of its step semantics. --fine gives every
      send and unlock its own transition instead of folding it into the step before it; verdicts
      must not change, which checks the reduction that the default mode relies on.
  danger run <file.dg> [--feature NAME]...
      Build the native program (real threads, real atomics, ghost code erased) and run it.
  danger emit <file.dg> [--feature NAME]...
      Write the generated Rust for both builds and print where it went.";

struct Invocation {
    command: String,
    file: PathBuf,
    features: Vec<String>,
    fine: bool,
    passthrough: Vec<String>,
}

fn parse_args() -> Result<Invocation, String> {
    let mut args = std::env::args().skip(1);
    let command = args.next().ok_or(USAGE)?;
    if !matches!(command.as_str(), "check" | "run" | "emit") {
        return Err(USAGE.into());
    }
    let file = PathBuf::from(args.next().ok_or(USAGE)?);
    let mut features = Vec::new();
    let mut passthrough = Vec::new();
    let mut fine = false;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--feature" => features.push(args.next().ok_or("--feature takes a name")?),
            "--fine" => fine = true,
            "--" => passthrough.extend(args.by_ref()),
            other => return Err(format!("unknown option {other}\n{USAGE}")),
        }
    }
    Ok(Invocation { command, file, features, fine, passthrough })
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

fn drive() -> Result<ExitCode, String> {
    let invocation = parse_args()?;
    let source = std::fs::read_to_string(&invocation.file)
        .map_err(|e| format!("cannot read {}: {e}", invocation.file.display()))?;
    let stem = invocation.file.file_stem().and_then(|s| s.to_str()).ok_or("bad file name")?.replace('-', "_");
    let display = invocation.file.display().to_string();

    let front_end = Instant::now();
    let located = |e: diag::Error| format!("{display}:{e}");
    let tokens = lexer::lex(&source).map_err(located)?;
    let program = parser::parse(tokens).map_err(located)?;
    let native_program = program.for_build(ast::Only::Native);
    sema::analyze(&native_program).map_err(located)?;
    let native_rs = native::generate(&native_program, &stem);
    let model_program = program.for_build(ast::Only::Model);
    let (symbols, infos) = sema::analyze(&model_program).map_err(located)?;
    let model_rs = model::generate(&model_program, &symbols, &infos, &stem, invocation.fine).map_err(located)?;
    let front_end_time = front_end.elapsed();

    let root = repo_root();
    let crate_dir = root.join("target").join("danger").join(&stem);
    std::fs::create_dir_all(crate_dir.join("src")).map_err(|e| e.to_string())?;
    let declared_features = declared_features(&source);
    for f in &invocation.features {
        if !declared_features.contains(f) {
            return Err(format!("{display} never tests feature `{f}`"));
        }
    }
    let feature_table: String = declared_features.iter().map(|f| format!("{f} = []\n")).collect();
    let manifest = format!(
        "[package]\nname = \"dg_{stem}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[workspace]\n\n\
         [[bin]]\nname = \"native\"\npath = \"src/native.rs\"\n\n[[bin]]\nname = \"check\"\npath = \"src/check.rs\"\n\n\
         [features]\n{feature_table}\n[dependencies]\ndanger-rt = {{ path = \"{}\" }}\n\n\
         [profile.release]\ndebug = 1\npanic = \"unwind\"\n",
        root.join("crates").join("danger-rt").display()
    );
    write_if_changed(&crate_dir.join("Cargo.toml"), &manifest)?;
    write_if_changed(&crate_dir.join("src").join("native.rs"), &native_rs)?;
    write_if_changed(&crate_dir.join("src").join("check.rs"), &model_rs)?;
    eprintln!("danger: front end {:.1} ms ({display})", front_end_time.as_secs_f64() * 1e3);

    if invocation.command == "emit" {
        println!("{}", crate_dir.display());
        return Ok(ExitCode::SUCCESS);
    }
    let bin = if invocation.command == "check" { "check" } else { "native" };
    let target_dir = root.join("target").join("danger-build");
    let build = Instant::now();
    let mut cargo = Command::new("cargo");
    cargo
        .arg("build")
        .arg("--release")
        .arg("--quiet")
        .arg("--bin")
        .arg(bin)
        .arg("--manifest-path")
        .arg(crate_dir.join("Cargo.toml"))
        .env("CARGO_TARGET_DIR", &target_dir);
    if !invocation.features.is_empty() {
        cargo.arg("--features").arg(invocation.features.join(","));
    }
    let status = cargo.status().map_err(|e| format!("cannot run cargo: {e}"))?;
    if !status.success() {
        return Err(format!(
            "the generated Rust did not compile: rustc's borrow and type checker rejected {display} (generated code in {})",
            crate_dir.display()
        ));
    }
    eprintln!("danger: rustc back end {:.2} s", build.elapsed().as_secs_f64());
    let status = Command::new(target_dir.join("release").join(bin))
        .args(&invocation.passthrough)
        .status()
        .map_err(|e| format!("cannot run {bin}: {e}"))?;
    Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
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
