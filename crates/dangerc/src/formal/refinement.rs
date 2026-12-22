//! The concrete map, initial predicate and abstract action bodies are compiled
//! into RefinementOf by model.rs. Only the explorer can check their simulation.

use crate::ast::Program;
use crate::formal::Finding;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    program.refinements.iter().map(|mapping| {
        let line = Some(mapping.line);
        let name = &mapping.spec;
        let Some(spec) = program.specs.iter().find(|s| &s.name == name) else {
            return Finding::error(module, "refines", line, format!("unknown `spec {name}`"));
        };
        for var in &spec.vars {
            if mapping.fields.iter().filter(|(field, _)| field == &var.name).count() != 1 {
                return Finding::error(module, "refines", line,
                    format!("`refines {name}` must map `{}` exactly once", var.name));
            }
        }
        Finding::info(module, "refines", line, format!(
            "mapping to `spec {name}` declared. The model explorer checks the initial state and each explored transition."
        ))
    }).collect()
}
