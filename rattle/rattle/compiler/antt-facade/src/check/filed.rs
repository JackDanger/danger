// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt infers in or beneath an axiom's statement may differ from one check to the next. So a check that
//! accepts a folder's axiom takes each module that the check of the whole folders had from that check's files.

use std::collections::BTreeSet;
use std::path::Path;
use std::path::PathBuf;

use antt_elab::session::Cache;
use antt_elab::session::ModuleReport;

use crate::check::BUILT_IN;
use crate::project::Project;

/// Where a check of whole folders lists its modules, in its cache. The last line shows that it is whole.
const LIST: &str = "filed-modules";
const END: &str = ".";

#[derive(Default)]
pub(super) struct Filed {
    modules: BTreeSet<String>,
    caches: Vec<Cache>,
}

impl Filed {
    /// This comes before the check, which writes to `own`. antt prefers a file there, and may not report it.
    pub(super) fn needed_by(project: &Project, own: &Path) -> Result<Filed, String> {
        let axioms = || project.axioms.keys().filter(|it| !is_built_in(&it.module));
        if !project.whole.is_empty() || axioms().next().is_none() {
            return Ok(Filed::default());
        }

        let modules = BTreeSet::from_iter(project.caches.iter().flat_map(|it| listed_in(it)));
        if let Some(axiom) = axioms().find(|it| !modules.contains(&it.module)) {
            return Err(refusal(&axiom.module));
        }
        let own = cache(own);
        if let Some(name) = modules.iter().find(|it| own.path_of(it).exists()) {
            return Err(refusal(name));
        }
        let caches = project.caches.iter().map(|it| cache(it)).collect();
        Ok(Filed { modules, caches })
    }

    pub(super) fn were_taken(&self, reports: &[ModuleReport]) -> Result<(), String> {
        for report in reports.iter().filter(|it| self.modules.contains(&it.name)) {
            let is_there = |at: &PathBuf| self.caches.iter().any(|it| *at == it.path_of(&report.name));
            let is_taken = report.origin.taken_from_its_file().is_some();
            if !is_taken || !report.checked_file_at.as_ref().is_some_and(is_there) {
                return Err(refusal(&report.name));
            }
        }
        Ok(())
    }
}

/// It keeps those of an earlier check, which may not be reported again.
pub(super) fn add(folder: &Path, names: Vec<String>) -> std::io::Result<()> {
    let own = names.into_iter().filter(|it| !is_built_in(it));
    let all = BTreeSet::from_iter(listed_in(folder).into_iter().chain(own));
    let lines = all.iter().map(String::as_str).chain([END]);
    std::fs::write(folder.join(LIST), String::from_iter(lines.flat_map(|it| [it, "\n"])))
}

fn listed_in(folder: &Path) -> Vec<String> {
    let text = std::fs::read_to_string(folder.join(LIST)).unwrap_or_default();
    let whole = text.strip_suffix(&format!("\n{END}\n")).unwrap_or_default();
    whole.lines().map(String::from).collect()
}

fn cache(folder: &Path) -> Cache {
    let dir = folder.to_path_buf();
    Cache { dir, threads: 0 }
}

fn is_built_in(module: &str) -> bool {
    module.split('.').next() == Some(BUILT_IN)
}

fn refusal(module: &str) -> String {
    format!(
        "an axiom needs `{module}` as the logic step checked it, but `--checked-logic` lacks that, or none was given; remove each step's output and cache, and rebuild every step"
    )
}
