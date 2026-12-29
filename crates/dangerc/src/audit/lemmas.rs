//! Lemma ablation for `danger audit`: drops each declared `lemma` one at a time and
//! checks whether all declared claims that proved in the baseline still prove without it.
//!
//! Inspired by `apenugon/maraca` (Apache-2.0).

use std::collections::BTreeSet;

use crate::ast::{Only, Program};
use crate::formal::{control, translation_val, unbounded};
use crate::Source;

/// Whether a declared `lemma` is required for proving at least one target claim.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LemmaStatus {
    /// Removing this lemma breaks the proof of at least one target claim.
    LoadBearing,
    /// Removing this lemma leaves every baseline-proved target claim still proved.
    Redundant,
    /// Could not determine necessity (e.g., Z3 unavailable or no target claims proved in baseline).
    Undecided,
}

impl LemmaStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            LemmaStatus::LoadBearing => "load_bearing",
            LemmaStatus::Redundant => "redundant",
            LemmaStatus::Undecided => "undecided",
        }
    }
}

/// Ablation result for one declared `lemma`.
#[derive(Debug, Clone)]
pub struct LemmaAudit {
    pub name: String,
    pub line: u32,
    pub status: LemmaStatus,
    pub dependents: Vec<String>,
    pub reason: String,
    pub accepted: Option<String>,
}

/// Whether `program` declares any top-level or `spec`-scoped `lemma`.
pub fn has_lemmas(program: &Program) -> bool {
    !program.lemmas.is_empty() || program.specs.iter().any(|s| !s.lemmas.is_empty())
}

type ActiveLemma = (usize, String, u32);

/// Runs lemma ablation on `source` when it declares one or more top-level or `spec`-scoped
/// `lemma`s. Returns an empty list immediately if there are no lemmas (zero overhead).
pub fn ablate(source: &Source, variants: &[String], model: Option<&str>) -> Vec<LemmaAudit> {
    let top_lemmas: Vec<ActiveLemma> = source
        .program
        .lemmas
        .iter()
        .enumerate()
        .filter(|(_, l)| l.claimed(variants))
        .map(|(i, l)| (i, l.name.clone(), l.expr.first().map_or(0, |t| t.line)))
        .collect();
    let spec_lemmas: Vec<(usize, String, Vec<ActiveLemma>)> = source
        .program
        .specs
        .iter()
        .enumerate()
        .filter_map(|(si, spec)| {
            let active: Vec<ActiveLemma> = spec
                .lemmas
                .iter()
                .enumerate()
                .filter(|(_, l)| l.claimed(variants))
                .map(|(li, l)| (li, l.name.clone(), l.expr.first().map_or(spec.line, |t| t.line)))
                .collect();
            (!active.is_empty()).then(|| (si, spec.name.clone(), active))
        })
        .collect();
    if top_lemmas.is_empty() && spec_lemmas.is_empty() {
        return Vec::new();
    }

    let accepted_of = |display_name: &str, raw_name: &str| {
        source
            .program
            .acceptances
            .iter()
            .find(|a| a.claim == display_name || a.claim == raw_name)
            .map(|a| a.reason.clone())
    };

    if let Err(why) = crate::formal::z3::prepare() {
        let mut out = Vec::new();
        for (_, name, line) in top_lemmas {
            out.push(LemmaAudit {
                accepted: accepted_of(&name, &name),
                name,
                line,
                status: LemmaStatus::Undecided,
                dependents: Vec::new(),
                reason: format!("solver unavailable for lemma ablation: {why}"),
            });
        }
        for (_, spec_name, active) in spec_lemmas {
            for (_, raw, line) in active {
                let name = format!("{spec_name}.{raw}");
                out.push(LemmaAudit {
                    accepted: accepted_of(&name, &raw),
                    name,
                    line,
                    status: LemmaStatus::Undecided,
                    dependents: Vec::new(),
                    reason: format!("solver unavailable for lemma ablation: {why}"),
                });
            }
        }
        return out;
    }

    let mut base = source.program.for_build(Only::Model);
    if base.apply_model(model).is_err() {
        return Vec::new();
    }

    let mut results = Vec::new();
    if !top_lemmas.is_empty() {
        results.extend(ablate_program(&source.stem, &base, top_lemmas, None, variants, &accepted_of));
    }
    for (si, spec_name, active) in spec_lemmas {
        let Some(spec) = base.specs.get(si) else { continue };
        match crate::spec_proof::lower_with(&base, spec, false) {
            Ok(spec_prog) => {
                let stem = format!("{}_{}", source.stem, spec_name.to_lowercase());
                results.extend(ablate_program(&stem, &spec_prog, active, Some(&spec_name), variants, &accepted_of));
            }
            Err(why) => {
                for (_, raw, line) in active {
                    let name = format!("{spec_name}.{raw}");
                    results.push(LemmaAudit {
                        accepted: accepted_of(&name, &raw),
                        name,
                        line,
                        status: LemmaStatus::Undecided,
                        dependents: Vec::new(),
                        reason: format!("could not lower spec `{spec_name}` for lemma ablation: {why}"),
                    });
                }
            }
        }
    }
    results
}

fn ablate_program(
    stem: &str,
    base: &Program,
    active_lemmas: Vec<(usize, String, u32)>,
    spec_prefix: Option<&str>,
    variants: &[String],
    accepted_of: &impl Fn(&str, &str) -> Option<String>,
) -> Vec<LemmaAudit> {
    let qualify = |raw: &str| match spec_prefix {
        Some(spec) => format!("{spec}.{raw}"),
        None => raw.to_owned(),
    };

    let targets = target_claims(base, variants);
    if targets.is_empty() {
        return active_lemmas
            .into_iter()
            .map(|(_, raw, line)| {
                let name = qualify(&raw);
                LemmaAudit {
                    accepted: accepted_of(&name, &raw),
                    name,
                    line,
                    status: LemmaStatus::Redundant,
                    dependents: Vec::new(),
                    reason: "no declared invariant or transition claims exist for this lemma to support".into(),
                }
            })
            .collect();
    }

    let baseline = proved_targets(stem, base, variants, &targets);
    if baseline.is_empty() {
        return active_lemmas
            .into_iter()
            .map(|(_, raw, line)| {
                let name = qualify(&raw);
                LemmaAudit {
                    accepted: accepted_of(&name, &raw),
                    name,
                    line,
                    status: LemmaStatus::Undecided,
                    dependents: Vec::new(),
                    reason: "no declared claim proved in the baseline, so lemma necessity could not be determined".into(),
                }
            })
            .collect();
    }

    let mut results = Vec::with_capacity(active_lemmas.len());
    for (idx, raw, line) in active_lemmas {
        let mut without = base.clone();
        if idx < without.lemmas.len() && without.lemmas[idx].name == raw {
            without.lemmas.remove(idx);
        } else {
            without.lemmas.retain(|l| l.name != raw);
        }
        let still_proved = proved_targets(stem, &without, variants, &targets);
        let lost: Vec<String> = baseline.difference(&still_proved).map(|d| qualify(d)).collect();
        let name = qualify(&raw);
        let accepted = accepted_of(&name, &raw);
        if lost.is_empty() {
            let proved_list = baseline.iter().map(|c| format!("`{}`", qualify(c))).collect::<Vec<_>>().join(", ");
            results.push(LemmaAudit {
                name,
                line,
                status: LemmaStatus::Redundant,
                dependents: Vec::new(),
                reason: format!("every baseline-proved claim ({proved_list}) still proves without this lemma"),
                accepted,
            });
        } else {
            let lost_list = lost.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ");
            results.push(LemmaAudit {
                name,
                line,
                status: LemmaStatus::LoadBearing,
                dependents: lost,
                reason: format!("load-bearing: dropping this lemma breaks the proof of {lost_list}"),
                accepted,
            });
        }
    }
    results
}

fn target_claims(program: &Program, variants: &[String]) -> BTreeSet<String> {
    program
        .invariants
        .iter()
        .chain(&program.transitions)
        .filter(|c| c.claimed(variants))
        .map(|c| c.name.clone())
        .collect()
}

/// Returns the subset of `targets` that prove using only `program`'s declared lemmas
/// (no `.proof` cache, no heuristic fact synthesis).
fn proved_targets(module: &str, program: &Program, variants: &[String], targets: &BTreeSet<String>) -> BTreeSet<String> {
    let mut findings = Vec::new();
    let induction = translation_val::discharge(module, program, &mut findings);
    let scalar = unbounded::prove_declared_only(module, &induction, variants);
    let mut proved = BTreeSet::new();
    for f in &scalar {
        if let Some(cert) = &f.certificate {
            if targets.contains(&cert.invariant) {
                proved.insert(cert.invariant.clone());
            }
        }
    }
    // If scalar induction did not prove every target, also try control-flow induction
    // with Effort::None (declared lemmas only, no synthesis).
    if proved.len() < targets.len() {
        let ctrl = control::prove_declared_only(module, &induction, variants);
        for f in &ctrl {
            if let Some(cert) = &f.certificate {
                if targets.contains(&cert.invariant) {
                    proved.insert(cert.invariant.clone());
                }
            }
        }
    }
    proved
}
