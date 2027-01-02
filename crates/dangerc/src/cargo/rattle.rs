//! Use the same crate ordering, host transport and diagnostics as Cargo.
//! Only source files reached from literal Rattle entry points are staged.
//! This path never runs a BUILD file, invokes Cargo or evaluates Starlark.

use super::{check, direct, on_build_host, rattle_graph, Prepared, Request};
use crate::{backend, cli, DirectSource, Home, Invocation};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Result<Self, String> {
        let root = Home::find()?.work.join("danger-build/stage");
        fs::create_dir_all(&root).map_err(|e| format!("cannot create {}: {e}", root.display()))?;
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default();
        let dir = root.join(format!("rattle-{}-{}", std::process::id(), now.as_nanos()));
        // Never reuse another process's directory or follow an existing link.
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder
            .create(&dir)
            .map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        Ok(Self(dir))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn prepare(
    inv: &Invocation,
    project: Option<&Path>,
    source: &Path,
) -> Result<(Prepared, Scratch), String> {
    let project = project.ok_or("--rattle-deps needs src/main.rt or src/lib.rt in a Rattle project. Omit it for a standalone file.")?;
    let units = rattle_graph::discover(project, source)?.ok_or_else(|| {
        format!(
            "no BUILD.bazel in {}. Omit --rattle-deps for a standalone crate.",
            project.display()
        )
    })?;
    let program = units.last().ok_or("no Rattle crate declared")?.name.clone();
    let scratch = Scratch::new()?;
    let dir = scratch.0.clone();
    let mut origins = HashMap::new();
    let existing = inv
        .output
        .as_ref()
        .and_then(|output| output.canonicalize().ok());
    let mut crates = String::new();
    let mut options = String::new();
    for unit in &units {
        let name = &unit.name;
        let file = if unit.root == project && source.ends_with("src/main.rt") {
            "src/main.rt"
        } else {
            "src/lib.rt"
        };
        let files = direct::crate_files(&unit.root, &unit.root.join(file))?;
        let to = dir.join("units").join(name);
        if existing.as_ref() == Some(&unit.root.join("BUILD.bazel")) {
            return Err("refusing to overwrite BUILD.bazel. Choose another --output.".into());
        }
        for relative in &files.files {
            let src = files
                .modules
                .get(relative)
                .cloned()
                .unwrap_or_else(|| unit.root.join(relative));
            if existing.as_ref() == Some(&src) {
                return Err(format!(
                    "refusing to overwrite {}. Choose another --output.",
                    src.display()
                ));
            }
            let dest = to.join(relative);
            fs::create_dir_all(dest.parent().ok_or("missing source directory")?)
                .and_then(|()| fs::copy(&src, &dest))
                .map_err(|e| format!("cannot stage {}: {e}", src.display()))?;
        }
        if inv.verbose {
            let count = files.files.len();
            let noun = if count == 1 { "file" } else { "files" };
            eprintln!(
                "danger: {name} from {} ({count} {noun})",
                unit.root.display()
            );
        }
        origins.insert(name.clone(), unit.root.clone());
        let deps = if unit.deps.is_empty() {
            "-".into()
        } else {
            unit.deps.join(",")
        };
        crates.push_str(&format!("{name}\tunits/{name}/{file}\t{deps}\n"));
        if inv.release {
            options.push_str(&format!("--no-debug-assertions\n{name}\n"));
        }
    }
    if inv.command != "check" {
        for feature in &inv.variants {
            options.push_str(&format!("--feature\n{program}/{feature}\n"));
        }
    }
    for (name, contents) in [("crates.tsv", crates), ("options.txt", options)] {
        fs::write(dir.join(name), contents).map_err(|e| format!("cannot write {name}: {e}"))?;
    }
    Ok((
        Prepared {
            dir,
            origins,
            program,
            expansions: 0,
            transformed: false,
            direct_units: HashSet::new(),
            alone: Vec::new(),
        },
        scratch,
    ))
}

fn prepare_unwinds(prepared: &Prepared) -> bool {
    let Ok(tsv) = fs::read_to_string(prepared.dir.join("crates.tsv")) else {
        return false;
    };
    tsv.lines().any(|line| {
        line.split('\t').nth(1).is_some_and(|rel| {
            fs::read_to_string(prepared.dir.join(rel))
                .is_ok_and(|text| super::panic::has_attribute(&text))
        })
    })
}

fn validate(inv: &Invocation) -> Result<(), String> {
    for variant in &inv.variants {
        backend::validate_feature_name("variant", variant)?;
    }
    Ok(())
}

pub(crate) fn explore(inv: &Invocation, direct: &DirectSource) -> Result<ExitCode, String> {
    validate(inv)?;
    let started = Instant::now();
    let (prepared, _scratch) = prepare(inv, direct.project_root.as_deref(), &direct.source)?;
    let host = backend::BuildHost::choose()?;
    let target = backend::default_target(backend::Backend::Rattle);
    let panics = if prepare_unwinds(&prepared) {
        super::panic::Panics::UnwindMarked
    } else {
        super::panic::Panics::Abort
    };
    let mut output = check::from_prepared(inv, host, prepared, target, true, !inv.json, panics)?.run(
        &inv.variants,
        None,
        None,
    )?;
    if inv.verbose {
        eprintln!(
            "danger: MIR explorer {:.2} s",
            started.elapsed().as_secs_f64()
        );
    }
    if let Some(root) = &direct.project_root {
        crate::relaxed::judge_sources(&mut output, inv, &crate::relaxed::sources(&root.join("src")));
    }
    crate::search::mir(&mut output, inv, None);
    Ok(cli::report::check(inv, "mir", output))
}

pub(crate) fn build(
    inv: &Invocation,
    build: &backend::Build<'_>,
    library: bool,
) -> Result<ExitCode, String> {
    build.validate_for(library)?;
    validate(inv)?;
    if library && build.source.ends_with("src/main.rt") {
        return Err("use --lib with a Rattle project directory or pass src/lib.rt".into());
    }
    if build.verdict {
        return Err("Multi-crate Rattle proofs require the project's Bazel rules. Use Bazel for a verdict or explicitly choose --unproved to compile without proofs.".into());
    }
    let started = Instant::now();
    if !library
        && !inv.on_host
        && !inv.json
        && matches!(build.backend, backend::Backend::Rattle | backend::Backend::RattleO3)
    {
        let project = build.project_root.ok_or(
            "--rattle-deps needs src/main.rt or src/lib.rt in a Rattle project. Omit it for a standalone file.",
        )?;
        let units = rattle_graph::discover(project, build.source)?.ok_or_else(|| {
            format!(
                "no BUILD.bazel in {}. Omit --rattle-deps for a standalone crate.",
                project.display()
            )
        })?;
        let host = backend::BuildHost::choose()?;
        if let Some(tc) = host.local_toolchain() {
            let program = units.last().ok_or("no Rattle crate declared")?.name.clone();
            let mut unwinds = fs::read_to_string(build.source)
                .is_ok_and(|text| super::panic::has_attribute(&text));
            for unit in &units {
                let file = if unit.root == project && build.source.ends_with("src/main.rt") {
                    "src/main.rt"
                } else {
                    "src/lib.rt"
                };
                if fs::read_to_string(unit.root.join(file))
                    .is_ok_and(|text| super::panic::has_attribute(&text))
                {
                    unwinds = true;
                }
            }
            if unwinds {
                super::panic::refuse(
                    build.backend,
                    build.verdict,
                    library,
                    super::panic::Panics::UnwindMarked,
                    "#![panic(unwind)]",
                )?;
            }
            let panics = if unwinds {
                super::panic::Panics::UnwindMarked
            } else {
                super::panic::Panics::Abort
            };
            let (stdlib_key, stdlib_specs) =
                crate::daemon::ensure_stdlib_built(&tc, build.target, build.release, panics)?;
            let mut user_specs = Vec::with_capacity(units.len());
            let mut extra_options = Vec::new();
            if unwinds {
                extra_options.push("--panic".to_string());
                extra_options.push("unwind".to_string());
            }
            for unit in &units {
                let file = if unit.root == project && build.source.ends_with("src/main.rt") {
                    "src/main.rt"
                } else {
                    "src/lib.rt"
                };
                let entry = unit.root.join(file);
                let mut deps = String::from("core,std");
                for dep in &unit.deps {
                    deps.push(',');
                    deps.push_str(dep);
                }
                user_specs.push(format!("{}={},{}", unit.name, entry.display(), deps));
                if inv.release {
                    extra_options.push("--no-debug-assertions".to_string());
                    extra_options.push(unit.name.clone());
                }
            }
            if inv.command != "check" {
                for feature in &inv.variants {
                    extra_options.push("--feature".to_string());
                    extra_options.push(format!("{program}/{feature}"));
                }
            }
            let canonical = build
                .source
                .canonicalize()
                .unwrap_or_else(|_| build.source.to_path_buf());
            let mut key_mat = format!(
                "rattle-proj-v1\n{}\n{}\n{}\n{unwinds}\n{}\n",
                canonical.display(),
                build.target.name(),
                build.release,
                build.output.display(),
            );
            for v in &inv.variants {
                key_mat.push_str(v);
                key_mat.push('\n');
            }
            let daemon_key =
                crate::cli::toolchain::sha256_bytes(key_mat.as_bytes())[..24].to_string();
            let use_daemon =
                build.backend == backend::Backend::Rattle && crate::daemon::enabled();
            let spec = crate::daemon::DirectRattleSpec {
                rattle: tc.rattle.clone(),
                backend: build.backend,
                target: build.target,
                crate_name: program.clone(),
                output: build.output.to_path_buf(),
                stdlib_specs,
                user_specs,
                extra_options,
                work_dir: None,
                proof_facts: crate::daemon::resolve_proof_facts(Some(&canonical)),
            };
            if use_daemon {
                let label = format!("rattle:{program} ({})", canonical.display());
                crate::daemon::run_via_daemon(&daemon_key, &label, &stdlib_key, &spec, None)?;
            } else {
                crate::daemon::run_direct_once(&spec, None)?;
            }
            if inv.verbose {
                let secs = started.elapsed().as_secs_f64();
                if secs < 1.0 {
                    eprintln!("danger: {} Rattle crates in {:.1} ms", units.len(), secs * 1000.0);
                } else {
                    eprintln!("danger: {} Rattle crates in {:.2} s", units.len(), secs);
                }
            }
            eprintln!("danger: {} (unproved)", build.backend.name());
            return if inv.command == "build" {
                println!("{}", build.output.display());
                Ok(ExitCode::SUCCESS)
            } else {
                backend::run_program(build.output, build.backend, build.target, &inv.passthrough)
            };
        }
    }
    let (prepared, _scratch) = prepare(inv, build.project_root, build.source)?;
    let host = backend::BuildHost::choose()?;
    let request = Request {
        manifest: build.source.to_owned(),
        bin: None,
        bench: None,
        lib: library,
        backend: build.backend,
        target: build.target,
        release: build.release,
        verdict: false,
        machine: build.machine,
        trust_deps: false,
        target_cpu: build.target_cpu.map(str::to_owned),
        output: None,
        selection: Default::default(),
    };
    let panics = if prepare_unwinds(&prepared) {
        super::panic::refuse(
            build.backend,
            build.verdict,
            library,
            super::panic::Panics::UnwindMarked,
            "#![panic(unwind)]",
        )?;
        super::panic::Panics::UnwindMarked
    } else {
        super::panic::Panics::Abort
    };
    let remote = on_build_host(host, &prepared, &request, panics, None)?;
    if inv.on_host {
        return remote.execute(&inv.passthrough);
    }
    if inv.json {
        let output = remote.check_library()?;
        return Ok(cli::report::type_check(
            inv,
            build.backend,
            true,
            build.source,
            output,
        ));
    }
    let bytes = remote.download(library)?;
    if inv.verbose {
        eprintln!(
            "danger: {} Rattle crates in {:.2} s",
            prepared.origins.len(),
            started.elapsed().as_secs_f64()
        );
    }
    if library {
        return Ok(crate::library_complete(inv, false));
    }
    let output = build.output;
    if let Some(folder) = output.parent() {
        fs::create_dir_all(folder)
            .map_err(|e| format!("cannot create {}: {e}", folder.display()))?;
    }
    backend::write_executable(output, &bytes)?;
    eprintln!("danger: {} (unproved)", build.backend.name());
    if inv.command == "build" {
        println!("{}", output.display());
        Ok(ExitCode::SUCCESS)
    } else {
        backend::run_program(output, build.backend, build.target, &inv.passthrough)
    }
}
