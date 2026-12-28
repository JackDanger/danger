//! Proved invariants that may license native code. Each needs a certificate
//! from `--prove` whose scope takes in the whole native program: its variants,
//! params, arithmetic and memory order. A bounded check never supplies one,
//! because its params and process counts can differ from the native ones.
//!
//! An optimization asks a typed question, such as `range`. To add one, answer
//! it here from the proved conjuncts and let the emitter fall back to the
//! source operation when there is no answer.
use crate::alone::{self, Alone};
use crate::backend::{self, Backend};
use crate::ast::*;
use crate::flow;
use crate::formal::{Analysis, Arithmetic, Certificate, MemoryOrder, ParamScope};
use crate::lexer::{render, Kind, Token};
use crate::{sugar, Invocation, Source};
use danger_rt::claims;

#[derive(Clone, Default)]
pub struct Facts {
    conjuncts: Vec<Tokens>,
    /// No process panics, so every index of a shared array is in range.
    pub in_range: bool,
    pub alone: Alone,
}

impl Facts {
    /// Prove the source for this build. An error means that a requested proof failed.
    pub(crate) fn prove(invocation: &Invocation, source: &Source) -> Result<Facts, String> {
        let program = &source.program;
        let same_program = program.procs.iter().all(|p| p.only.is_none())
            && program.rust_items.iter().all(|i| i.only.is_none() && i.module_source.is_none());
        if !same_program {
            return Err("--prove: this file gives the model and the native build different code, so a proof of one does not cover the other".into());
        }
        let check = Invocation {
            command: "check".into(),
            model: None,
            passthrough: Vec::new(),
            ..invocation.clone()
        };
        let analysis = Analysis::check(&check, [(source.stem.as_str(), source)])?
            .ok_or("--prove: the prover returned no result")?;
        if let Some(reason) = analysis.shortfall(program.invariants.len(), invocation.strict) {
            return Err(format!("--prove: {reason}"));
        }
        let wraps = |c: &&Certificate| c.kind == claims::Kind::Invariant && c.arithmetic == Arithmetic::UntilOverflow;
        if let Some(c) = analysis.report.all_findings().filter_map(|f| f.certificate.as_ref()).find(wraps) {
            return Err(format!(
                "--prove: the proof of `{}` ends at the first integer overflow, and this build wraps there and goes on. Rule the overflow out, or state a claim that survives it",
                c.invariant
            ));
        }
        let licensed: Vec<&str> = analysis
            .report
            .all_findings()
            .filter_map(|f| f.certificate.as_ref())
            .filter(|c| c.kind == claims::Kind::Invariant && covers(c, program, &invocation.variants))
            .map(|c| c.invariant.as_str())
            .collect();
        let in_range = analysis.report.all_findings().filter_map(|f| f.certificate.as_ref()).any(|c| c.kind == claims::Kind::Panic && covers(c, program, &invocation.variants));
        analysis.ensure_current()?;
        let mut facts = Facts::of(program, &licensed);
        // A verdict proves the generated code from its own text, which does not carry these reasons.
        let backend = invocation.backend.unwrap_or(Backend::Rustc);
        let target = invocation.target.unwrap_or_else(|| backend::default_target(backend));
        let verdict = invocation.verdict.unwrap_or_else(|| backend::verdict_by_default(backend, target, invocation.release));
        if invocation.release && !verdict && ordered(program) {
            let mut model = program.for_build(Only::Model);
            model.apply_model(None).map_err(|e| e.to_string())?;
            facts.in_range = in_range;
            facts.alone = alone::find(&model, &source.file, &invocation.variants, |c| covers(c, program, &invocation.variants));
            analysis.ensure_current()?;
        }
        Ok(facts)
    }

    /// Weak orderings let a process combine values that no single state
    /// holds, and a function outside the processes can write unseen.
    fn of(program: &Program, licensed: &[&str]) -> Facts {
        if !ordered(program) {
            return Facts::default();
        }
        let conjuncts = program.invariants.iter().filter(|i| licensed.contains(&i.name.as_str())).flat_map(|i| {
            let parts = sugar::split_top(&i.expr, "&&");
            if parts.is_empty() { vec![i.expr.clone()] } else { parts }
        });
        Facts { conjuncts: conjuncts.collect(), ..Facts::default() }
    }

    #[cfg(test)]
    pub fn assumed(program: &Program) -> Facts {
        let every: Vec<&str> = program.invariants.iter().map(|i| i.name.as_str()).collect();
        let mut facts = Facts::of(program, &every);
        if ordered(program) {
            facts.in_range = true;
            facts.alone = alone::assumed(&program.for_build(Only::Model));
        }
        facts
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

/// Whether every run of the native program is an interleaving that the checker knows.
fn ordered(program: &Program) -> bool {
    flow::Flow::of(program, &[]).interleaved && program.requires_mir_explorer().is_none()
}

/// Whether a proof holds of every execution of the release build of `native`.
/// A false range is undefined behavior there, so each assumption must be met.
fn covers(proof: &Certificate, native: &Program, variants: &[String]) -> bool {
    let selected = |all: &[String]| all.iter().cloned().collect::<std::collections::BTreeSet<_>>();
    let param = |p: &Param| {
        proof.params.iter().any(|(name, scope)| {
            *name == p.name
                && match scope {
                    ParamScope::Every => true,
                    ParamScope::Only(value) => *value == render(&p.value),
                }
        })
    };
    selected(&proof.variants) == selected(variants)
        && native.params.iter().all(param)
        && proof.assumptions.is_empty()
        && proof.bounds.is_empty()
        && proof.order == MemoryOrder::SequentiallyConsistent
        && proof.arithmetic == Arithmetic::Wraps
        && proof.outlives_panics
        && proof.given.is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::{Engine, Severity};

    fn licenses(source: &str, variants: &[String]) -> bool {
        let native = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
        let mut model = native.for_build(Only::Model);
        model.apply_model(None).unwrap();
        let found = crate::formal::inductive("test", &model, variants);
        assert!(found.iter().any(|f| f.severity == Severity::Pass), "{source}: {found:?}");
        let proofs: Vec<&Certificate> = found.iter().filter_map(|f| f.certificate.as_ref()).filter(|c| c.kind == claims::Kind::Invariant).collect();
        assert!(!proofs.is_empty());
        proofs.iter().all(|c| covers(c, &native, variants))
    }

    #[test]
    fn only_a_proof_that_covers_the_native_program_licenses_a_range() {
        if !crate::formal::live_z3() {
            return;
        }
        let none = &[][..];
        let capped = |head: &str, order: &str, cap: &str| {
            format!("{head} shared x: u8 = 0; proc p[i in 0..2] {{ loop {{ let v = load{order} x; if v < {cap} {{ cas{order} x: v => v + 1; }} }} }} invariant most: x <= {cap};")
        };
        assert!(licenses(&capped("", "", "9"), none));
        assert!(licenses(&capped("param N: u8 = 200; model { N = 2; }", "", "N"), none));
        assert!(licenses("shared x: u8 = 1; proc p { fetch x |= 1; } invariant low: x >= 1;", none));
        let bounded = capped("param N: u8 = 200; model { N = 2; constraint N <= 5; }", "", "N");
        assert!(licenses(&bounded, none), "a param bound that the proof does not need");
        assert!(!licenses(&bounded.replace("most: x <= N", "most: x <= 5"), none), "a param bound");
        assert!(!licenses("shared a: u8 = 0; shared b: u8 = 0; proc p { loop { fetch a += 1; fetch b += 1; } } invariant lag: b <= a;", none), "no overflow");
        assert!(!licenses("shared a: u8 = 0; shared b: u8 = 0; proc p { loop { fetch a += 1; fetch b += 1; } } invariant lag: b <= a; accept overflow: \"it wraps too rarely to matter\";", none), "an accepted overflow");
        assert!(!licenses("shared x: u8 = 1; proc p { fetch@relaxed x |= 1; } invariant low: x >= 1;", none), "a weak ordering");
    }

    #[test]
    fn a_proof_that_nothing_panics_covers_every_index() {
        if !crate::formal::live_z3() {
            return;
        }
        let in_range = |source: &str| {
            let native = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
            let mut model = native.for_build(Only::Model);
            model.apply_model(None).unwrap();
            let found = crate::formal::inductive("test", &model, &[]);
            found.iter().filter_map(|f| f.certificate.as_ref()).any(|c| c.kind == claims::Kind::Panic && covers(c, &native, &[]))
        };
        let source = |first: &str| format!("shared at: u8 = {first}; shared t: [u8; 4] = [0; 4]; proc p {{ let k = load at; store t[k as usize] = 1; }} invariant low: at <= 4;");
        assert!(in_range(&source("3")));
        assert!(!in_range(&source("4")));
    }

    #[test]
    fn every_field_of_a_certificate_is_compared() {
        let source = "param N: u8 = 4; shared x: u8 = 0; proc p { store x = N; } invariant i: x <= 4;";
        let native = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
        let whole = Certificate {
            kind: claims::Kind::Invariant,
            invariant: "i".into(),
            engine: Engine::Control,
            variants: Vec::new(),
            params: vec![("N".into(), ParamScope::Only("4".into()))],
            assumptions: Vec::new(),
            bounds: Vec::new(),
            order: MemoryOrder::SequentiallyConsistent,
            arithmetic: Arithmetic::Wraps,
            outlives_panics: true,
            given: Vec::new(),
        };
        assert!(covers(&whole, &native, &[]));
        assert!(!covers(&whole, &native, &["bug".into()]));
        for less in [
            Certificate { variants: vec!["bug".into()], ..whole.clone() },
            Certificate { params: vec![("N".into(), ParamScope::Only("2".into()))], ..whole.clone() },
            Certificate { params: Vec::new(), ..whole.clone() },
            Certificate { assumptions: vec!["N <= 5".into()], ..whole.clone() },
            Certificate { bounds: vec!["N <= 5".into()], ..whole.clone() },
            Certificate { order: MemoryOrder::Weaker, ..whole.clone() },
            Certificate { arithmetic: Arithmetic::UntilOverflow, ..whole.clone() },
            Certificate { arithmetic: Arithmetic::Unbounded, ..whole.clone() },
            Certificate { outlives_panics: false, ..whole.clone() },
            Certificate { given: vec!["j".into()], ..whole.clone() },
        ] {
            assert!(!covers(&less, &native, &[]), "{less:?}");
        }
    }
}
