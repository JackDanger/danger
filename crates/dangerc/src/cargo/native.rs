//! Preserve Cargo's own argument parser, workspace discovery, configuration,
//! diagnostics, signals and artifact paths for ordinary host builds.
use std::ffi::OsString;
use std::path::Path;
use std::process::{Command, ExitCode};

const BUILD_HELP: &str = "Build a Cargo project or compile a single source file.

Usage: danger build [PATH] [OPTIONS]

  PATH    Cargo package, Cargo.toml, or a .dg, .rs or .rt file
          Defaults to the current Cargo project.

Backends  --backend NAME
  rustc       Cargo and the installed Rust compiler (default for Cargo)
  rattle      Rattle native code for x86-64 Linux
  rattle-o3   Optimized Rattle native code for x86-64 Linux
  llvm        Rattle MIR through LLVM for x86-64 or ARM64 Linux

Common options
  -r, --release             Use the release profile
      --bin NAME            Build one executable
      --lib                 Compile the library
  -F, --features LIST       Enable package features
      --no-default-features Disable default features
      --manifest-path PATH  Select a Cargo.toml

Cargo and rustc
  All cargo build flags work in Cargo mode, including --workspace,
  -p PACKAGE, --locked, --offline, --target TRIPLE and --target-dir DIR.
  Run cargo build --help for the complete list.

Rattle and LLVM
      --target ARCH         x86_64 (default) or aarch64 (LLVM only)
      --target-cpu CPU      Select the LLVM target CPU
      --output PATH         Write the executable to PATH
      --verdict             Require a proof before linking
      --trust-deps          With --verdict, trust third-party dependencies
      --unproved            Skip proofs explicitly
  Requires a Danger toolchain or DANGER_BUILD_HOST. Cargo-only flags
  such as --workspace are unavailable with these backends.

Examples
  danger build
  danger build --release --locked -p server
  danger build --backend rattle --bin server
  danger build --backend llvm --target aarch64 --release
  danger build counter.dg --release";

fn danger_options(args: &mut Vec<OsString>) -> Result<(), String> {
    let mut input = None;
    let mut options = Vec::new();
    let mut iter = args.split_off(1).into_iter();
    while let Some(arg) = iter.next() {
        if arg == "--" {
            options.push(arg);
            options.extend(iter);
            break;
        }
        if !arg.as_encoded_bytes().starts_with(b"-") {
            if input.replace(arg).is_some() {
                return Err("choose one input path or --manifest-path".into());
            }
            continue;
        }
        let text = arg.to_str().ok_or("expected a UTF-8 option name")?;
        let (flag, inline) = text
            .split_once('=')
            .map_or((text, None), |(k, v)| (k, Some(v)));
        let flag = match flag {
            "-r" => "--release",
            "-F" => "--features",
            "-o" => "--output",
            other => other,
        };
        match flag {
            "--manifest-path" | "--backend" | "--bin" | "--target" | "--target-cpu" | "--output" | "--features" | "--variant" | "--model" => {
                let value = inline.map(OsString::from).or_else(|| iter.next())
                    .filter(|v| !v.is_empty() && !v.as_encoded_bytes().starts_with(b"--"))
                    .ok_or_else(|| format!("{flag} needs a value. See danger build --help"))?;
                if flag == "--manifest-path" {
                    if input.replace(value).is_some() {
                        return Err("choose one input path or --manifest-path".into());
                    }
                } else {
                    options.push(flag.into());
                    options.push(value);
                }
            }
            "--release" | "--lib" | "--verdict" | "--unproved" | "--trust-deps" | "--no-default-features" if inline.is_none() => options.push(flag.into()),
            _ => return Err(format!("unsupported option `{text}` for this backend. Use --backend rustc for Cargo flags or see danger build --help")),
        }
    }
    let input = match input {
        Some(input) => input,
        None => {
            let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
            cwd.ancestors().find_map(super::manifest_of)
                .ok_or("no Cargo.toml in this directory or its parents. Pass a source file or --manifest-path PATH")?
                .into_os_string()
        }
    };
    args.push(input);
    args.extend(options);
    Ok(())
}

pub fn host_build(args: &mut Vec<OsString>) -> Result<Option<ExitCode>, String> {
    let Some((command, rest)) = args.split_first() else {
        return Ok(None);
    };
    if command != "build" && command != "run" {
        return Ok(None);
    }
    let before = &rest[..rest.iter().position(|s| s == "--").unwrap_or(rest.len())];
    if command == "build" && before.iter().any(|s| s == "--help" || s == "-h") {
        println!("{BUILD_HELP}");
        return Ok(Some(ExitCode::SUCCESS));
    }
    let mut backend = None;
    let mut special = false;
    for (i, arg) in before.iter().enumerate() {
        let Some(s) = arg.to_str() else { continue };
        let (name, value) = s.split_once('=').map_or((s, None), |(k, v)| (k, Some(v)));
        match name {
            "--backend" => {
                if backend.is_some() {
                    return Err("choose only one --backend".into());
                }
                let choice = value
                    .or_else(|| before.get(i + 1)?.to_str())
                    .ok_or("--backend needs rustc, rattle, rattle-o3 or llvm")?;
                special |=
                    crate::backend::Backend::parse(choice)? != crate::backend::Backend::Rustc;
                backend = Some(i..i + if value.is_some() { 1 } else { 2 });
            }
            "--unproved" | "--verdict" | "--trust-deps" | "--target-cpu" | "--variant"
            | "--model" | "-o" | "--output" => special = true,
            _ => {}
        }
    }
    if special {
        danger_options(args)?;
        return Ok(None);
    }
    let mut forwarded = rest.to_vec();
    if let Some(range) = backend {
        forwarded.drain(range);
    }
    let rest = forwarded.as_slice();
    let mut cargo = Command::new("cargo");
    cargo.arg(command);
    if let Some(input) = rest
        .first()
        .filter(|s| !s.as_encoded_bytes().starts_with(b"-"))
    {
        // Danger's positional form also accepts source files and mixed packages.
        let Some(manifest) = super::manifest_of(Path::new(input)) else {
            danger_options(args)?;
            return Ok(None);
        };
        if !super::dg_modules(manifest.parent().unwrap_or(Path::new(".")))?.is_empty() {
            danger_options(args)?;
            return Ok(None);
        }
        cargo.arg("--manifest-path").arg(manifest).args(&rest[1..]);
    } else {
        cargo.args(rest);
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        Err(format!(
            "cannot run cargo {}: {}",
            command.to_string_lossy(),
            cargo.exec()
        ))
    }
    #[cfg(not(unix))]
    {
        let status = cargo
            .status()
            .map_err(|e| format!("cannot run cargo: {e}"))?;
        Ok(Some(ExitCode::from(status.code().unwrap_or(1) as u8)))
    }
}
