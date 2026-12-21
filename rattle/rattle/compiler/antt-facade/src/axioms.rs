// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The axioms that a check accepts.

use std::collections::BTreeSet;
use std::path::PathBuf;

use antt_elab::session::RestedOn;
use antt_terms::StackBudget;
use antt_terms::globals::Globals;
use antt_terms::globals::ItemRef;
use antt_text::session::print_items;

use crate::check::load;
use crate::check::report_of;
use crate::project::Project;
use crate::report::Accepted;
use crate::report::Error;
use crate::report::Report;

/// The one module of antt's own that declares axioms. Every session holds it.
const CLASSICAL: &str = "Prim.Axiom";

impl Project {
    /// Lets the check rest on an axiom that is built into antt, or is in a folder that was added. No other
    /// library's names begin as those do, by [`Project::find_shadowing_folder`].
    pub fn accept_axiom(&mut self, whole_name: &str) {
        if let Some((module, name)) = whole_name.rsplit_once('.')
            && let Some(place) = self.place_of(module)
        {
            let (module, name) = (module.to_string(), name.to_string());
            self.axioms.insert(RestedOn { module, name }, place);
        } else {
            self.problems.push(undeclared(whole_name));
        }
    }

    /// Gives [`Report::axioms`], or fails if an accepted name isn't an axiom's. It checks no proof.
    pub fn describe_axioms(&self, cache: &str, threads: usize) -> Report {
        let (project, cache) = (self.folders_alone(), PathBuf::from(cache));
        report_of(move |stack| {
            let described = describe(project, cache, threads, stack);
            Ok(Accepted {
                axioms: described.map_err(|message| vec![Error::without_location(message)])?,
                ..Accepted::default()
            })
        })
    }

    fn place_of(&self, module: &str) -> Option<String> {
        if module == CLASSICAL {
            return Some("antt itself".to_string());
        }

        let root = module.split('.').next()?;
        let (_, folder) = self.folders.iter().find(|(library, _)| library == root)?;
        Some(folder.display().to_string())
    }
}

fn describe(
    project: Project,
    cache: PathBuf,
    threads: usize,
    stack: StackBudget,
) -> Result<Vec<String>, String> {
    if let Some(problem) = project.problems.first() {
        return Err(problem.clone());
    }
    if project.axioms.is_empty() {
        return Ok(Vec::new());
    }

    let axioms = project.axioms.clone();
    let mut modules = BTreeSet::from_iter(axioms.keys().map(|it| it.module.clone()));
    modules.remove(CLASSICAL);
    let loaded = load(project, &Vec::from_iter(modules), cache, threads, stack)?;

    let mut descriptions = Vec::new();
    for (axiom, place) in &axioms {
        let name = axiom.whole_name();
        let statement = statement_of(&loaded.globals, &name, stack)?;
        let lines = statement.trim_end().replace('\n', "\n    ");
        descriptions.push(format!("axiom {name}, in {place}\n    {lines}\n"));
    }
    Ok(descriptions)
}

/// The axiom as antt's kernel holds it: with whole names and its module's parameters, and with no operator
/// or hidden argument. Its source could read as another statement.
fn statement_of(globals: &Globals, name: &str, stack: StackBudget) -> Result<String, String> {
    let is_axiom = |id: &_| globals.def(*id).is_some_and(|it| it.body.is_assumed());
    let Some(axiom) = globals.lookup(name).filter(is_axiom) else {
        return Err(undeclared(name));
    };

    print_items(globals, &[ItemRef::Def(axiom)], stack)
        .map_err(|refusal| format!("can't print the axiom `{name}`: {refusal}"))
}

fn undeclared(name: &str) -> String {
    format!("the logic declares no axiom `{name}`")
}
