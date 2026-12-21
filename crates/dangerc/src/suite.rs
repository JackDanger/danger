//! Build a test plan once and report the same verdicts for each explorer.
use crate::backend::Explore;
use crate::cli::report::{Case, Report};
use crate::{cargo, Explorer, Invocation, Source, Verdict};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

fn cases(source: &Source, report: &mut Report<'_>, inv: &Invocation, local: bool) -> Vec<Case> {
    let mut cases = Vec::new();
    for e in &source.program.expectations {
        if e.slow && inv.quick {
            report.skipped += 1;
            continue;
        }
        if local && source.program.unwinds {
            report.deferred += 1;
            continue;
        }
        let modes: &[&str] = if local {
            &["coarse", "fine"]
        } else if inv.fine {
            &["fine"]
        } else {
            &["coarse"]
        };
        for mode in modes {
            cases.push(Case {
                mode,
                variants: e.variants.clone(),
                model: e.model.clone(),
                spec: None,
                expected: e.verdict.clone(),
            });
        }
    }
    for spec in &source.program.specs {
        if !spec.invariants.is_empty() || !spec.properties.is_empty() {
            if local && source.program.unwinds {
                report.deferred += 1;
                continue;
            }
            cases.push(Case {
                mode: "spec",
                variants: Vec::new(),
                model: None,
                spec: Some(spec.name.clone()),
                expected: Verdict::Pass,
            });
        }
    }
    cases
}

pub(crate) fn cargo(inv: &Invocation, manifest: PathBuf) -> Result<ExitCode, String> {
    let modules = cargo::model_modules(manifest.parent().unwrap_or(Path::new(".")))?;
    if modules.is_empty() {
        let action = if inv.list { "`danger test -- --list` to list Rust tests" } else { "`danger test --cargo` for Rust tests" };
        return Err(format!("{} has no .dg models under src/. Use {action} or `danger check --explorer mir` to explore a binary.", manifest.display()));
    }
    let selected = inv.module.as_deref().map(cargo::module_name);
    if let Some(name) = &selected {
        if !modules.iter().any(|(module, _)| module == name) {
            let available = modules
                .iter()
                .map(|(name, _)| if name.is_empty() { "<root>" } else { name })
                .collect::<Vec<_>>()
                .join(", ");
            return Err(format!(
                "unknown --module `{name}`. Available models: {available}"
            ));
        }
    }
    let local = inv.explorer == Some(Explorer::Prototype);
    let mut report = Report::start(inv, if local { "prototype" } else { "mir" });
    for (module, path) in modules {
        if selected.as_ref().is_some_and(|name| name != &module) {
            continue;
        }
        let mut source = Source::load(&path)?;
        source.show_timings = inv.verbose;
        let label = if module.is_empty() { "<root>" } else { &module };
        if local {
            let _lock = if inv.list {
                None
            } else {
                Some(crate::home::lock(&source.crate_dir)?)
            };
            file_cases(inv, &source, &mut report, Some(label))?;
            continue;
        }
        let mut cases = cases(&source, &mut report, inv, false);
        if cases.is_empty() && source.program.expectations.is_empty() {
            cases.push(Case {
                mode: if inv.fine { "fine" } else { "coarse" },
                variants: Vec::new(),
                model: None,
                spec: None,
                expected: Verdict::Pass,
            });
        }
        for case in &cases {
            source.validate_case(&case.variants, case.model.as_deref(), case.spec.as_deref())?;
        }
        if inv.list {
            for case in &cases {
                report.plan(Some(label), case);
            }
            continue;
        }
        if cases.is_empty() {
            continue;
        }
        let program = cargo::prepare_check(inv, &manifest, Some(&module))?;
        for case in cases {
            let progress = report.checking(&case);
            let started = Instant::now();
            let output =
                program.run(&case.variants, case.model.as_deref(), case.spec.as_deref())?;
            drop(progress);
            report.record(Some(label), &case, output, started.elapsed());
        }
    }
    Ok(report.finish())
}

pub(crate) fn file(inv: &Invocation, source: &Source) -> Result<ExitCode, String> {
    let local = inv.explorer != Some(Explorer::Mir);
    let mut report = Report::start(inv, if local { "prototype" } else { "mir" });
    file_cases(inv, source, &mut report, None)?;
    Ok(report.finish())
}

fn file_cases(
    inv: &Invocation,
    source: &Source,
    report: &mut Report<'_>,
    module: Option<&str>,
) -> Result<(), String> {
    let local = inv.explorer != Some(Explorer::Mir);
    if source.program.expectations.is_empty() {
        return Err(format!("{} has no `expect` lines. Add one per variant, such as `expect [] => pass;`, or run `danger check`.",source.display));
    }
    let cases = cases(source, report, inv, local);
    let mut weak = false;
    let mut previous: Option<&Case> = None;
    let mut binary = PathBuf::new();
    for case in &cases {
        source.validate_case(&case.variants, case.model.as_deref(), case.spec.as_deref())?;
        if inv.list {
            report.plan(module, case);
            continue;
        }
        let started = Instant::now();
        let progress = report.checking(case);
        let output = if local {
            // Atomicity is a runtime option. Coarse and fine tests of
            // the same generated model and features use one executable.
            if previous.is_none_or(|last| last.model != case.model) {
                weak |= source.generate(case.model.as_deref())?;
            }
            if previous
                .is_none_or(|last| last.model != case.model || last.variants != case.variants)
            {
                binary = source.build_checker(&case.variants)?;
            }
            let mut cmd = Command::new(&binary);
            if progress.0 {
                cmd.env("DANGER_CHECK_PROGRESS", "1")
                    .stderr(std::process::Stdio::inherit());
            } else {
                cmd.env_remove("DANGER_CHECK_PROGRESS");
            }
            cmd.args(&inv.passthrough);
            if case.mode == "fine" {
                cmd.arg("--fine");
            }
            if let Some(spec) = &case.spec {
                cmd.env("DANGER_SPEC", spec);
            } else {
                cmd.env_remove("DANGER_SPEC");
            }
            let output = cmd
                .output()
                .map_err(|e| format!("cannot run the checker built for {}: {e}", source.display))?;
            previous = Some(case);
            output.into()
        } else {
            Explore {
                source: &inv.file,
                project_root: None,
                crate_name: &source.stem,
                danger_model: true,
                edition: "2021",
                variants: &case.variants,
                model: case.model.as_deref(),
                spec: case.spec.as_deref(),
                fine: inv.fine,
                passthrough: &inv.passthrough,
                stream: false,
            }
            .run()?
        };
        drop(progress);
        report.record(module, case, output, started.elapsed());
    }
    if weak && !inv.json {
        println!("The checker explores weak memory orderings that native runs can miss.");
    }
    Ok(())
}
