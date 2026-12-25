//! Proved invariants that may license native code. `Facts` is empty unless
//! `--prove` settled every invariant of the program and variants being
//! built. A bounded check never supplies one, because its params and process
//! counts can differ from the native ones.
//!
//! An optimization asks a typed question, such as `range`. To add one, answer
//! it here from the proved conjuncts and let the emitter fall back to the
//! source operation when there is no answer.
use crate::ast::*;
use crate::flow;
use crate::formal::{Analysis, Severity};
use crate::lexer::{Kind, Token};
use crate::{sugar, Invocation, Source};

/// The induction that treats every atomic update as possible at any time and
/// wraps on overflow, as a release build does. An engine with other
/// assumptions must not license native code before they are compared here.
const WRAPPING_INDUCTION: &str = "under arbitrary sequences of atomic updates";

#[derive(Default)]
pub struct Facts {
    conjuncts: Vec<Tokens>,
}

impl Facts {
    /// Prove the source for this build. An error means that a requested proof failed.
    pub(crate) fn prove(invocation: &Invocation, source: &Source) -> Result<Facts, String> {
        let program = &source.program;
        let same_program = program.procs.iter().all(|p| p.only.is_none())
            && program.rust_items.iter().all(|i| i.only.is_none() && i.module_source.is_none())
            && program.models.iter().all(|m| m.name.is_some() || (m.values.is_empty() && m.constraints.is_empty()));
        if !same_program {
            return Err("--prove: this file gives the model and the native build different code or params, so a proof of one does not cover the other".into());
        }
        let check = Invocation {
            command: "check".into(),
            model: None,
            passthrough: Vec::new(),
            ..invocation.clone()
        };
        let analysis = Analysis::check(&check, [(source.stem.as_str(), source)])?
            .ok_or("--prove: the prover returned no result")?;
        let proved = analysis
            .report
            .all_findings()
            .filter(|f| f.analysis == "unbounded" && f.severity == Severity::Pass && f.message.contains(WRAPPING_INDUCTION))
            .count();
        analysis.ensure_current()?;
        Ok(if proved == program.invariants.len() { Facts::of(program) } else { Facts::default() })
    }

    /// Weak orderings let a process combine values that no single state
    /// holds, and a function outside the processes can write unseen.
    fn of(program: &Program) -> Facts {
        if !flow::Flow::of(program, &[]).interleaved || program.requires_mir_explorer().is_some() {
            return Facts::default();
        }
        let conjuncts = program.invariants.iter().flat_map(|i| {
            let parts = sugar::split_top(&i.expr, "&&");
            if parts.is_empty() { vec![i.expr.clone()] } else { parts }
        });
        Facts { conjuncts: conjuncts.collect() }
    }

    #[cfg(test)]
    pub fn assumed(program: &Program) -> Facts {
        Facts::of(program)
    }

    /// Comparisons with a constant that every value of an integer word
    /// satisfies, as Rust conditions on `value`.
    pub fn range(&self, program: &Program, word: &str, value: &str) -> Option<String> {
        let shared = program.shared.iter().find(|s| s.name == word)?;
        if !matches!(&shared.kind, SharedKind::Atomic { prim } if flow::integer(prim)) {
            return None;
        }
        let constant = |t: &Token| {
            (t.kind == Kind::Literal && t.text.starts_with(|c: char| c.is_ascii_digit()))
                || program.params.iter().any(|p| t.is(&p.name))
        };
        let bounds: Vec<String> = self
            .conjuncts
            .iter()
            .filter_map(|c| match c.as_slice() {
                [l, op, r] if matches!(op.text.as_str(), "<" | "<=" | ">" | ">=" | "==") => {
                    if l.is(word) && constant(r) {
                        Some(format!("{value} {} {}", op.text, r.text))
                    } else if r.is(word) && constant(l) {
                        Some(format!("{} {} {value}", l.text, op.text))
                    } else {
                        None
                    }
                }
                _ => None,
            })
            .collect();
        (!bounds.is_empty()).then(|| bounds.join(" && "))
    }
}
