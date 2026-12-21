//! Prepare a Cargo module once. Expectations differ only in the features
//! passed to Rattle. Every run still has a new process and scratch directory.
use super::{
    host, model_modules, module_name, prepare, scripts, units, Backend, Graph, Request, Target,
    END_OF_TEXT, LIBRARY_SCRIPT,
};
use crate::{backend, Explorer, Invocation};
use std::{path::Path, time::Instant};

const CHECK_SCRIPT: &str = include_str!("../../../../scripts/cargo-check.sh");

fn shell_quote(word: &str) -> String {
    format!("'{}'", word.replace('\'', "'\"'\"'"))
}

/// Model-checks one `.dg` module inside a Cargo package on the build host.
pub(crate) fn check(
    request: &Invocation,
    manifest: &Path,
) -> Result<std::process::ExitCode, String> {
    let package_dir = manifest.parent().map(Path::to_path_buf).unwrap_or_default();
    let modules = model_modules(&package_dir)?;
    let rust = modules.is_empty();
    if rust
        && (request.module.is_some()
            || request.model.is_some()
            || request.spec.is_some()
            || !request.variants.is_empty())
    {
        return Err(format!("{} contains no .dg models under src/. Pass a .dg file or select a package with -p NAME.", manifest.display()));
    }
    if rust && request.explorer != Some(Explorer::Mir) {
        let rust_check = if request.json {
            "`danger check --message-format=json` for Cargo diagnostics"
        } else {
            "`danger check --cargo` for a Rust type check"
        };
        return Err(format!("no .dg models found. Cargo packages use the MIR explorer for Rust binaries. Try `danger check --explorer mir` or {rust_check}."));
    }
    if rust && request.lib {
        return Err(
            "the MIR explorer needs an entry point. Select an executable with --bin NAME.".into(),
        );
    }
    let root_name = manifest.display();
    let chosen_module = match &request.module {
        Some(wanted) => {
            let normalized = module_name(wanted);
            if modules.iter().any(|(name, _)| name == &normalized) {
                normalized
            } else {
                let listed: Vec<&str> = modules
                    .iter()
                    .map(|(n, _)| if n.is_empty() { "<root>" } else { n.as_str() })
                    .collect();
                return Err(format!(
                    "{} has no .dg module `{wanted}`; found: {}",
                    root_name,
                    listed.join(", ")
                ));
            }
        }
        None if rust => String::new(),
        None if modules.len() == 1 => modules[0].0.clone(),
        None => {
            let listed: Vec<&str> = modules
                .iter()
                .map(|(n, _)| if n.is_empty() { "<root>" } else { n.as_str() })
                .collect();
            return Err(format!(
                "{} has several .dg modules ({}); pick one with `--module NAME`, or run `danger test {}` to check all of them",
                root_name,
                listed.join(", "),
                manifest.display()
            ));
        }
    };

    let module = (!rust).then_some(chosen_module.as_str());
    if !rust
        && (request.explorer == Some(Explorer::Prototype)
            || !request.variants.is_empty()
            || request.model.is_some()
            || request.spec.is_some())
    {
        let (_, path) = modules
            .iter()
            .find(|(name, _)| name == &chosen_module)
            .ok_or("missing model file")?;
        if request.explorer == Some(Explorer::Prototype) {
            if !request.json {
                eprintln!(
                    "Checking {} as a standalone model without Cargo dependencies.",
                    path.display()
                );
            }
            return crate::drive_model(request, path);
        }
        let source = crate::Source::load(path)?;
        source.validate_case(
            &request.variants,
            request.model.as_deref(),
            request.spec.as_deref(),
        )?;
    }
    let output = prepare_check(request, manifest, module)?.run(
        &request.variants,
        request.model.as_deref(),
        request.spec.as_deref(),
    )?;
    Ok(crate::cli::report::check(request, "mir", output))
}

pub(crate) struct CheckProgram {
    host: backend::BuildHost,
    program: String,
    setup: String,
    execute: String,
    stream: bool,
}

/// Keep the project lock only while populating the archive. Once packed,
/// concurrent agents are free to prepare another check or build here.
pub(crate) fn prepare_check(
    request: &Invocation,
    manifest: &Path,
    module: Option<&str>,
) -> Result<CheckProgram, String> {
    let started = Instant::now();
    let rust = module.is_none();
    let chosen_module = module.unwrap_or_default();
    let stream = request.command == "check" && !request.json;
    let host = backend::BuildHost::choose().map_err(|message| {
        if let Some(mod_name) = module {
            let pkg_dir = manifest.parent().unwrap_or(Path::new("."));
            let needs_mir = super::model_modules(pkg_dir)
                .ok()
                .and_then(|mods| mods.into_iter().find(|(n, _)| n == mod_name))
                .and_then(|(_, path)| crate::Source::load(&path).ok())
                .and_then(|src| src.program.requires_mir_explorer());
            if let Some(fn_name) = needs_mir {
                let label = if mod_name.is_empty() { "this crate's .dg root" } else { mod_name };
                format!(
                    "{message}\n  {label} uses Danger operations inside Rust function `{fn_name}`, so it requires the MIR explorer (a Linux Rattle toolchain). Use --cargo for Rust alone."
                )
            } else {
                format!(
                    "{message}\n  For self-contained .dg modules add --explorer local. Use --cargo for Rust alone."
                )
            }
        } else {
            message
        }
    })?;
    let (work, _lock) = crate::home::project_cache(manifest)?;
    let graph = Graph::load(manifest, &work, &request.selection)?;
    let root_pkg = graph.package(&graph.root)?;
    // Pick which target owns the module: explicit --lib/--bin, or prefer the target whose root
    // mentions the top-level module segment, falling back to lib if present else the sole bin.
    let top_segment = chosen_module.split("::").next().unwrap_or("");
    let target_mentions = |target: &Target| -> bool {
        if top_segment.is_empty() {
            return target.root.extension().is_some_and(|e| e == "dg");
        }
        std::fs::read_to_string(&target.root)
            .ok()
            .is_some_and(|text| {
                text.contains(&format!("mod {top_segment};"))
                    || text.contains(&format!("mod {top_segment} "))
            })
    };
    let (use_lib, use_bin) = if rust {
        (false, request.bin.clone())
    } else if request.lib {
        (true, None)
    } else if let Some(bin) = &request.bin {
        (false, Some(bin.clone()))
    } else if root_pkg.lib.as_ref().is_some_and(target_mentions) {
        (true, None)
    } else if let Some(bin) = root_pkg.bins.iter().find(|b| target_mentions(b)) {
        (false, Some(bin.name.clone()))
    } else if root_pkg.lib.is_some() {
        (true, None)
    } else if root_pkg.bins.len() == 1 {
        (false, Some(root_pkg.bins[0].name.clone()))
    } else {
        return Err(format!(
            "{} has multiple targets; pass --lib or --bin NAME to select where `{chosen_module}` lives",
            root_pkg.name
        ));
    };

    let dummy_build = Request {
        manifest: manifest.to_owned(),
        bin: use_bin.clone(),
        lib: use_lib,
        backend: Backend::Llvm,
        target: backend::Target::X86_64,
        release: false,
        verdict: false,
        trust_deps: false,
        target_cpu: None,
        output: None,
        selection: request.selection.clone(),
    };
    let (units, macros) = units(&graph, &dummy_build)?;
    let bin_name = if use_lib {
        None
    } else {
        units.last().map(|unit| unit.target.name.clone())
    };
    let outputs = scripts::run(
        &graph,
        &work,
        &request.selection,
        bin_name.as_deref(),
        false,
        !rust,
    )?;
    let crates = host::build(&graph, &outputs, &work, &macros)?;
    let prepared = prepare(&graph, false, &work, &units, &outputs, &crates, module)?;
    if stream || request.verbose {
        let label = if chosen_module.is_empty() {
            root_pkg.name.as_str()
        } else {
            chosen_module
        };
        eprintln!(
            "danger: checking `{label}` ({} crates prepared in {:.1} s)",
            units.len(),
            started.elapsed().as_secs_f64()
        );
    }

    from_prepared(request, host, prepared, rust)
}

pub(super) fn from_prepared(
    request: &Invocation,
    host: backend::BuildHost,
    prepared: super::Prepared,
    rust: bool,
) -> Result<CheckProgram, String> {
    let stream = request.command == "check" && !request.json;
    let rust_flag = if rust { " --rust" } else { "" };
    let fine_flag = if request.fine { " --fine" } else { "" };
    let extra_args: String = request
        .passthrough
        .iter()
        .map(|a| format!(" {}", shell_quote(a)))
        .collect();
    let program = &prepared.program;
    let setup = format!(
        "set -euo pipefail\nbuilds=${{DANGER_BUILD_DIR:-$HOME/.cache/danger/build}}\nmkdir -p \"$builds\"\ndir=$(mktemp -d \"$builds/cargo-check-{program}.XXXXXX\")\n\
         trap 'find \"$dir\" -type f -delete; find \"$dir\" -depth -type d -empty -delete' EXIT\n\
         base64 -d > \"$dir/crates.tar.gz\" <<'{END_OF_TEXT}'\n{}{END_OF_TEXT}\n\
         tar -C \"$dir\" -xzf \"$dir/crates.tar.gz\"\n\
         cat > \"$dir/rattle-library.sh\" <<'{END_OF_TEXT}'\n{LIBRARY_SCRIPT}{END_OF_TEXT}\n\
         cat > \"$dir/cargo-check.sh\" <<'{END_OF_TEXT}'\n{CHECK_SCRIPT}{END_OF_TEXT}\n",
        super::archive(&prepared)?
    );
    let execute =
        format!("bash \"$dir/cargo-check.sh\"{rust_flag}{fine_flag} \"$dir\" --{extra_args}\n");
    Ok(CheckProgram {
        host: host.with_packages(
            &format!("cargo-check-{program}"),
            prepared.transformed.then_some(prepared.dir),
            prepared.origins,
        ),
        program: prepared.program,
        setup,
        execute,
        stream,
    })
}

impl CheckProgram {
    pub(crate) fn run_cases(
        mut self,
        cases: &[crate::cli::report::Case],
    ) -> Result<backend::CheckResults, String> {
        // The archive is immutable. Always start from the original feature
        // list, including after a failed compile or an expected violation.
        self.setup
            .push_str("cp \"$dir/options.txt\" \"$dir/base-options\"\n");
        let body = format!(
            r#"cp "$dir/base-options" "$dir/options.txt"
for word in "$@"; do printf '%s\n' "$word" >> "$dir/options.txt"; done
{}"#,
            self.execute
        );
        self.host
            .check_cases(self.setup, &body, &self.program, cases)
    }

    pub(crate) fn run(
        &self,
        variants: &[String],
        model: Option<&str>,
        spec: Option<&str>,
    ) -> Result<backend::ExploreOutput, String> {
        let mut script = self.setup.clone();
        // Names come from the parsed model. Quote the complete word and
        // keep the one-option-per-line protocol used by cargo-check.sh.
        let spec = spec.map(|s| format!("danger_spec_{s}"));
        for name in variants
            .iter()
            .map(String::as_str)
            .chain(model)
            .chain(spec.as_deref())
        {
            if name.contains(['\n', '\r']) {
                return Err("a model feature contains a line break".into());
            }
            let word = shell_quote(&format!("{}/{name}", self.program));
            script.push_str(&format!(
                "printf '%s\\n' --feature {word} >> \"$dir/options.txt\"\n"
            ));
        }
        script.push_str(&self.execute);
        let output = self.host.run(
            script,
            if self.stream {
                backend::Capture::Stream
            } else {
                backend::Capture::Both
            },
        )?;
        Ok(output.into())
    }
}
