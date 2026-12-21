//! Select the same models and explorer for guidance, checking and tests.
//! Discovery never executes tools, contacts a host or creates a cache.
use crate::{Explorer, Invocation, Source};
use std::path::Path;

pub(crate) fn default_explorer() -> Explorer {
    // Never silently change an explicitly configured host into an isolated
    // check on this machine, even if its compiler is missing. An unrelated
    // stock Rattle on PATH alone need not understand Danger modules.
    let configured = [
        "DANGER_BUILD_HOST",
        "DANGER_TOOLCHAIN",
        "DANGER_FORK_ROOT",
        "RATTLE",
        "RATTLE_SOURCES",
    ]
    .iter()
    .any(|key| std::env::var_os(key).is_some_and(|s| !s.to_string_lossy().trim().is_empty()))
        || crate::home::Home::find().is_ok_and(|h| h.toolchain.is_some());
    if configured {
        Explorer::Mir
    } else {
        Explorer::Prototype
    }
}

pub(crate) fn explorer(inv: &Invocation) -> Explorer {
    inv.explorer.unwrap_or_else(|| {
        if inv.lib
            || inv.bin.is_some()
            || inv.selection != Default::default()
            || inv
                .passthrough
                .iter()
                .any(|s| s == "--preemptions" || s.starts_with("--preemptions="))
        {
            Explorer::Mir
        } else {
            default_explorer()
        }
    })
}

pub(crate) fn label(module: &str) -> &str {
    if module.is_empty() {
        "crate"
    } else {
        module
    }
}

pub(crate) fn select(
    inv: &Invocation,
    mut modules: Vec<(String, std::path::PathBuf)>,
) -> Result<Vec<(String, std::path::PathBuf)>, String> {
    // Always prefer an exact match. Only shorten an unambiguous suffix.
    if let Some(wanted) = &inv.module {
        let name = super::module_name(wanted);
        let exact = modules.iter().any(|(n, _)| *n == name);
        let suffix = format!("::{name}");
        let matches: Vec<_> = modules
            .iter()
            .filter(|(n, _)| *n == name || (!exact && !name.is_empty() && n.ends_with(&suffix)))
            .collect();
        if matches.len() != 1 {
            let choice = if matches.is_empty() {
                format!("unknown --module `{wanted}`")
            } else {
                format!("ambiguous --module `{wanted}`")
            };
            return Err(format!("{choice}. Available models: {}", names(&modules)));
        }
        return Ok(vec![matches[0].clone()]);
    }
    if modules.len() > 1 && (!inv.variants.is_empty() || inv.model.is_some() || inv.spec.is_some())
    {
        let mut matching = Vec::new();
        let mut available = Vec::new();
        for (name, path) in &modules {
            let source = Source::load(path)?;
            if source
                .validate_case(&inv.variants, inv.model.as_deref(), inv.spec.as_deref())
                .is_ok()
            {
                matching.push((name.clone(), path.clone()));
            }
            let mut choices = Vec::new();
            if !inv.variants.is_empty() {
                choices.extend(source.variants.iter().map(|v| format!("--variant {v}")));
            }
            if inv.model.is_some() {
                choices.extend(
                    source
                        .program
                        .models
                        .iter()
                        .filter_map(|m| m.name.as_ref())
                        .map(|v| format!("--model {v}")),
                );
            }
            if inv.spec.is_some() {
                choices.extend(
                    source
                        .program
                        .specs
                        .iter()
                        .map(|s| format!("--spec {}", s.name)),
                );
            }
            if !choices.is_empty() {
                available.push(format!("  {}  {}", label(name), choices.join(", ")));
            }
        }
        if matching.is_empty() {
            let wanted = inv
                .variants
                .iter()
                .chain(&inv.model)
                .chain(&inv.spec)
                .cloned()
                .collect::<Vec<_>>()
                .join(", ");
            let choices = if available.is_empty() {
                names(&modules)
            } else {
                available.join("\n")
            };
            return Err(format!(
                "no model declares the selection `{wanted}`. Available choices\n{choices}"
            ));
        }
        if matching.len() > 1 {
            return Err(format!(
                "more than one model matches. Choose one with --module from {}",
                names(&matching)
            ));
        }
        modules = matching;
    }
    Ok(modules)
}

fn names(modules: &[(String, std::path::PathBuf)]) -> String {
    modules
        .iter()
        .map(|(n, _)| label(n))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(crate) fn reason(program: &crate::Program) -> Option<String> {
    if program.unwinds {
        return Some("it uses panic unwinding".into());
    }
    program
        .requires_mir_explorer()
        .map(|function| format!("Rust function `{function}` uses Danger operations"))
}

pub(crate) fn need_mir(module: &str, reason: &str) -> String {
    format!("{} needs the MIR explorer because {reason}.\n  Use a Linux build of the Danger fork of Rattle. See `danger help backends`, then run `danger doctor --backend rattle --probe`.\n  For Rust alone, run `danger check --cargo`.",label(module))
}

// A prebuilt checkout may be called from any nested directory. Commands in
// reports must still target the manifest selected by -p or --manifest-path.
pub(crate) fn current_package(path: &Path) -> bool {
    crate::cli::project()
        .ok()
        .flatten()
        .as_ref()
        .is_some_and(|here| {
            here == path
                || here
                    .canonicalize()
                    .ok()
                    .zip(path.canonicalize().ok())
                    .is_some_and(|(a, b)| a == b)
        })
}
