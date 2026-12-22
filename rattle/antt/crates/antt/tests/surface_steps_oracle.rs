// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The surface front end's step counts,
//! on every surface fixture. A declaration has three: of its
//! elaboration task, of its kernel check, of the definitions generated from it. The elaboration
//! steps' split by phase (`docs/elaborator/s7-report-and-formatter.md` §7.1) must add up to the
//! elaboration steps, and the declarations of an accepted fixture must not all report zero.

use antt_elab::session::{CheckOptions, check_path};
use std::path::{Path, PathBuf};

#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().is_some_and(|e| e == "antt")
            && !p.to_string_lossy().ends_with(".core.antt")
        {
            out.push(p);
        }
    }
}

/// A declaration's name, its elaboration, kernel and generated steps, then the elaboration steps by
/// phase.
type Observed = (String, u64, u64, u64, antt_elab::elab::PhaseSteps);

/// Every declaration of the file.
fn observe(path: &Path, src: &str, stack: antt_terms::StackBudget) -> Vec<Observed> {
    // a fixture stated under `-- flags: --allow-holes` runs under it here too
    let allow_holes = src
        .lines()
        .skip(1)
        .map_while(|l| l.trim().strip_prefix("-- "))
        .take_while(|r| {
            r.starts_with("message:") || r.starts_with("nf:") || r.starts_with("flags:")
        })
        .any(|r| {
            r.strip_prefix("flags:")
                .is_some_and(|f| f.split_whitespace().any(|f| f == "--allow-holes"))
        });
    let checked = check_path(
        path,
        src,
        CheckOptions {
            allow_holes,
            ..CheckOptions::on(stack)
        },
    );
    internal::none_in(path, checked)
        .decls
        .iter()
        .map(|d| {
            (
                d.name.clone(),
                d.steps.elaboration,
                d.steps.kernel,
                d.steps.generated,
                d.steps.phases,
            )
        })
        .collect()
}

#[test]
fn surface_step_counts_add_up_and_are_not_all_zero() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface");
    let mut files = Vec::new();
    walk(&root, &mut files);
    assert!(
        files.len() > 20,
        "surface fixtures not found under {}",
        root.display()
    );
    let failures = antt_terms::with_large_stack(move |stack| {
        let mut failures = String::new();
        for f in &files {
            let src = std::fs::read_to_string(f).unwrap_or_else(|e| panic!("{}: {e}", f.display()));
            let decls = observe(f, &src, stack);
            for d in decls.iter().filter(|d| d.4.0.iter().sum::<u64>() != d.1) {
                failures.push_str(&format!(
                    "{}: the phases of {} do not add up to its {} elaboration steps: {:?}\n",
                    f.display(),
                    d.0,
                    d.1,
                    d.4
                ));
            }
            // and something was counted: an accepted fixture's admitted declarations took steps
            if f.to_string_lossy().contains("/accept/")
                && !decls.is_empty()
                && decls.iter().all(|d| d.1 + d.2 + d.3 == 0)
            {
                failures.push_str(&format!(
                    "{}: every declaration reports zero steps\n",
                    f.display()
                ));
            }
        }
        failures
    });
    assert!(failures.is_empty(), "{failures}");
}
