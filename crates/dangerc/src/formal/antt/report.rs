//! A zero process status alone says nothing about which modules were checked.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Output;

use crate::cargo::json::Json;

use super::{Files, Source};

// The Cargo JSON reader permits duplicate keys. A verdict with conflicting
// fields must fail regardless of the order in which they arrived.
fn unambiguous(value: &Json) -> bool {
    match value {
        Json::Object(fields) => {
            let mut seen = BTreeSet::new();
            fields
                .iter()
                .all(|(key, value)| seen.insert(key) && unambiguous(value))
        }
        Json::Array(values) => values.iter().all(unambiguous),
        _ => true,
    }
}

pub(super) fn check(
    output: Output,
    root: &Path,
    library: &str,
    files: &Files,
    source: Source<'_>,
) -> Result<(), String> {
    let text = std::str::from_utf8(&output.stdout).map_err(|_| "AnTT returned non-UTF-8 output")?;
    let report = Json::parse(text).map_err(|err| {
        let stderr = String::from_utf8_lossy(&output.stderr);
        format!(
            "invalid AnTT report ({}): {err}. {}",
            output.status,
            stderr.lines().next().unwrap_or_default()
        )
    })?;
    if !unambiguous(&report) {
        return Err("ambiguous AnTT report with duplicate fields".into());
    }
    let src = root.join("src");
    if !output.status.success()
        || report.get("exit_status") != &Json::Number(0.0)
        || report.get("verdict").text() != "accepted"
    {
        return Err(diagnostic(&report, &src, source).unwrap_or_else(|| {
            format!(
                "AnTT rejected proof ({}): {}",
                output.status,
                report.get("verdict").text()
            )
        }));
    }

    let [lib] = report.get("libraries").array() else {
        return Err("AnTT did not report exactly one checked library".into());
    };
    let problems = [
        "files_that_are_no_modules",
        "libraries_unchecked",
        "modules_at_a_limit",
        "modules_at_a_limit_among_dependencies",
        "modules_over_axioms_not_accepted",
        "modules_stopped_early",
        "modules_with_errors",
        "modules_with_errors_among_dependencies",
        "not_admitted",
    ];
    if problems
        .iter()
        .any(|k| report.get("sums").get(k) != &Json::Number(0.0))
        || Path::new(report.get("project").text()) != root.join("antt-project.json")
        || Path::new(lib.get("src").text()) != src
        || lib.get("name").text() != library
        || lib.get("files_that_are_no_modules") != &Json::Array(Vec::new())
        || !lib.get("not_checked").is_null()
        || report.get("trust").get("assumed") != &Json::Array(Vec::new())
        || report.get("trust").get("on_trust_by_module") != &Json::Array(Vec::new())
        || !matches!(report.get("trust").get("native_extensions"), Json::Array(exts) if exts.iter().all(|e| e.text() == "nat"))
    {
        return Err(
            "AnTT report covers the wrong project, unchecked files, or additional assumptions"
                .into(),
        );
    }

    let mut missing: BTreeSet<_> = files.keys().map(|file| src.join(file)).collect();
    let mut admitted = 0;
    for module in report.get("modules").array() {
        let counts = module.get("counts");
        let name = module.get("name").text();
        let problems = [
            "admitted_by_signature",
            "axioms",
            "errors_outside",
            "rejected",
            "undetermined",
            "with_holes",
        ];
        if module.get("verdict").text() != "accepted"
            || module.get("kernel_checked") != &Json::Bool(true)
            || module.get("elaborated_this_run") != &Json::Bool(true)
            || problems.iter().any(|k| counts.get(k) != &Json::Number(0.0))
        {
            return Err(format!(
                "incomplete kernel check or unproved declarations in AnTT module {name}"
            ));
        }
        if module.get("library").text() == library {
            let file = Path::new(module.get("file").text());
            if !missing.remove(file) {
                return Err(format!(
                    "unexpected or repeated AnTT source {}",
                    file.display()
                ));
            }
            match counts.get("admitted") {
                Json::Number(n) if n.fract() == 0.0 && (0.0..=u32::MAX as f64).contains(n) => {
                    admitted += *n as u64
                }
                _ => return Err(format!("missing declaration count for AnTT module {name}")),
            }
        }
    }
    if let Some(path) = missing.first() {
        return Err(format!("AnTT skipped {}", path.display()));
    }
    if admitted == 0 || lib.get("sums").get("admitted") != &Json::Number(admitted as f64) {
        return Err("AnTT reported no declarations or inconsistent declaration counts".into());
    }
    if let Source::Generated(_, generated) = source {
        let names = report
            .get("declared")
            .get(library)
            .strings()
            .into_iter()
            .collect::<BTreeSet<_>>();
        if generated.lemmas.iter().any(|lemma| !names.contains(lemma))
            || admitted < generated.lemmas.len() as u64
        {
            return Err("AnTT did not check every generated lemma".into());
        }
    }
    Ok(())
}

fn diagnostic(report: &Json, src: &Path, source: Source<'_>) -> Option<String> {
    let mut found = Vec::new();
    for module in report.get("modules").array() {
        for decl in module.get("declaration_reports").array() {
            for error in decl.get("errors").array() {
                let span = error.get("span");
                let path = Path::new(span.get("file").text());
                let Ok(relative) = path.strip_prefix(src) else {
                    continue;
                };
                let Some(Json::Number(n)) = span.get("start").array().first() else {
                    continue;
                };
                let line = *n as usize;
                let location = match source {
                    Source::Generated(dg, generated) => {
                        let Some(mapped) = generated.lines.get(&line) else {
                            continue;
                        };
                        format!("{}:{mapped}", dg.display())
                    }
                    Source::Project(dir) => format!("{}:{line}", dir.join(relative).display()),
                };
                found.push(format!(
                    "{location}: {}: {}",
                    error.get("kind").text(),
                    error.get("summary").text()
                ));
            }
        }
    }
    if !found.is_empty() {
        return Some(found.join("\n  "));
    }
    report
        .get("modules")
        .array()
        .iter()
        .find(|m| m.get("verdict").text() != "accepted")
        .and_then(|m| Path::new(m.get("file").text()).strip_prefix(src).ok())
        .map(|file| match source {
            Source::Project(dir) => format!("AnTT rejected {}", dir.join(file).display()),
            Source::Generated(dg, _) => format!("AnTT rejected obligations for {}", dg.display()),
        })
}
