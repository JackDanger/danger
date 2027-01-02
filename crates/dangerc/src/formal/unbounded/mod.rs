//! Induction over arbitrary sequences of literal updates to one fixed-width atomic.
//!
//! Declared properties, fairness and recovery blocks ride along: the temporal
//! obligations are separately machine-checked by exploration (see
//! `progress`), so they neither carry the induction nor block it.
//!
//! Each proof uses the actual invariant, initializer and every possible writer.
//! Forgetting control flow admits extra steps. It can prevent induction, but cannot
//! remove an execution. See docs/formal-induction.md for the supported fragment.

mod lower;
mod parse;
mod smt;
#[cfg(test)]
mod tests;

use danger_rt::engines::smt_induction::{prove_inductive_batch, BatchObligation, SmtResult};
use std::collections::BTreeMap;

use crate::ast::{FetchOp, Op, Program, Tokens};
use crate::formal::{Arithmetic, Certificate, Engine, Finding};
use crate::lexer::Token;

#[cfg(test)]
pub(super) use lower::lower_program;
pub(super) use lower::lower_program_with_variants;
pub(super) use parse::{antt_compare_group, parse_group, Atomic};
use smt::{query_named, Obligation};

pub(super) type Lowered<'a> = Result<Lowering<'a>, String>;

/// Checks which declared claims prove via scalar induction using only the program's
/// declared lemmas. Used by lemma ablation in `danger audit`.
pub(crate) fn prove_declared_only(module: &str, program: &Program, variants: &[String]) -> Vec<Finding> {
    let lowered = lower_program_with_variants(program, variants);
    analyze_with_smt(module, program, Some(&lowered), variants)
}

/// Every invariant's obligations, grouped by the words they read: a
/// word for the single-word shape, or its sorted pair for the relational
/// one. One invariant may carry several obligations: a conjunction of
/// comparisons is one obligation per conjunct, and a single-word predicate
/// is one. Conjoining per-conjunct proofs is exact: the transition
/// relation covers the words' writers, and a step that keeps every
/// conjunct keeps the conjunction.
type Grouped<'a> = BTreeMap<String, Vec<((usize, &'a crate::ast::Invariant), Vec<(usize, Tokens)>)>>;

pub(super) fn analyze_with_smt(
    module: &str,
    program: &Program,
    lowered: Option<&Lowered<'_>>,
    variants: &[String],
) -> Vec<Finding> {
    let _ = super::z3::prepare();
    super::control::remember_answers();
    let Some(lowered) = lowered else {
        return program
            .invariants
            .iter()
            .map(|inv| {
                Finding::info(
                    module,
                    "unbounded",
                    inv.expr.first().map(|t| t.line),
                    format!("invariant `{}`: induction not requested", inv.name),
                )
            })
            .collect();
    };
    crate::slice::record_ran();
    if program.invariants.is_empty() {
        return vec![Finding::error(module, "unbounded", None, "--prove requires a state invariant")];
    }

    let lowering = match lowered {
        Ok(lowering) => lowering,
        Err(reason) => {
            if super::loc_prove::supports(program) {
                return super::loc_prove::analyze_with_smt(module, program, variants);
            }
            return vec![Finding::error(module, "unbounded", None, format!("cannot prove: {reason}"))];
        }
    };

    // One obligation per invariant and conjunct. Obligations over the same
    // word — or the same word pair, for the relational shape — share one
    // solver session: each keeps its own define-fun and `push`/`pop`
    // segment, so its queries and its verdict stay isolated, and a session
    // only saves shared parsing and setup. Obligations that the session
    // could not answer fall back to runs of their own, which report the
    // counterexample.
    // The chain's lemmas: each is an obligation of its own, proved first in
    // declaration order, and every later proof assumes the ones before it.
    // The delegation is per word: a lemma over u8 and a target over u8 —
    // one session key — both see the lemma's define-funs, and the target's
    // transition gains the lemma pair `(lem0 x)`, `(lem0 y)`.
    let mut lemma_obligations: Vec<(String, Vec<Obligation>, Option<u32>)> = Vec::new();
    for (n, lemma) in program.lemmas.iter().enumerate() {
        let name = format!("lem{n}");
        let parts = conjoined(&lemma.expr);
        let group = parts
            .iter()
            .map(|(_, tokens)| query_named(&lowering.words, &lowering.pure_fns, &lowering.joints, tokens, &name))
            .collect::<Result<Vec<_>, String>>();
        let line = lemma.expr.first().map(|t| t.line);
        let group = match group {
            Ok(group) => group,
            Err(reason) => {
                return vec![Finding::error(module, "unbounded", line, format!("cannot prove lemma `{}`: {reason}", lemma.name))];
            }
        };
        let mut chain: Vec<Obligation> = Vec::new();
        for mut obligation in group {
            // Assume the lemmas proven earlier at both ends of every step.
            for (m, earlier) in program.lemmas.iter().take(n).enumerate() {
                let earlier_key = query_named(&lowering.words, &lowering.pure_fns, &lowering.joints, &conjoined(&earlier.expr)[0].1, &format!("lem{m}")).map(|ob| ob.key);
                match earlier_key {
                    Ok(earlier_key) if earlier_key == obligation.key => {
                        let earlier_name = format!("lem{m}");
                        if let Ok(own) = query_named(&lowering.words, &lowering.pure_fns, &lowering.joints, &conjoined(&earlier.expr)[0].1, &earlier_name) {
                            obligation.declarations = format!("{}\n{}", obligation.declarations, own.definition);
                            obligation.transition = format!("(and {} (lem{m} x) (lem{m} y))", obligation.transition);
                        }
                    }
                    _ => {}
                }
            }
            chain.push(obligation);
        }
        lemma_obligations.push((lemma.name.to_owned(), chain, line));
    }

    let mut grouped: Grouped = BTreeMap::new();
    for (k, inv) in program.invariants.iter().enumerate() {
        let parts = conjoined(&inv.expr);
        let key = match query_named(&lowering.words, &lowering.pure_fns, &lowering.joints, &parts[0].1, "inv") {
            Ok(obligation) => obligation.key,
            Err(reason) => {
                let line = inv.expr.first().map(|t| t.line);
                return vec![Finding::error(module, "unbounded", line, format!("cannot prove: {reason}"))];
            }
        };
        let entry = grouped.entry(key).or_default();
        entry.push(((k, inv), parts));
    }
    let mut findings = Vec::new();
    for (lemma_name, chain, line) in lemma_obligations.iter() {
        for obligation in chain {
            if let Err(fail) = obligation.clone().prove() {
                return vec![Finding::error(module, "unbounded", None, format!("lemma `{lemma_name}`: {fail}"))];
            }
        }
        findings.push(Finding::pass(module, "lemma", *line, format!("`{lemma_name}` proved inductive (z3), {} obligation(s)", chain.len()))
            .certified(Certificate::at_model_values(lemma_name, Engine::Word, Arithmetic::Wraps, program, variants)));
    }
    for obligations in grouped.into_values() {
        // One solver session per word: every part's define-fun is declared
        // once; each keeps its own `push`/`pop` segment and its own answered
        // pair, and nothing from one obligation informs another.
        let mut entries = Vec::new();
        for ((k, inv), parts) in &obligations {
            for (j, part) in parts {
                entries.push((*k, *j, *inv, part));
            }
        }
        // Everyone shares the plain `inv` name when the session holds one
        // obligation; otherwise each takes its own suffixed define-fun.
        let named = entries
            .iter()
            .map(|(k, j, inv, part)| {
                let name = if entries.len() == 1 {
                    "inv".to_owned()
                } else {
                    part_name(*k, *j)
                };
                query_named(&lowering.words, &lowering.pure_fns, &lowering.joints, part, &name)
                    .map(|obligation| (*inv, obligation))
            })
            .collect::<Result<Vec<_>, String>>();
        let named = match named {
            Ok(named) => named,
            Err(reason) => {
                let line = entries
                    .first()
                    .and_then(|(_, _, inv, _)| inv.expr.first().map(|t| t.line));
                return vec![Finding::error(module, "unbounded", line, format!("cannot prove: {reason}"))];
            }
        };
        // The chain for this group: every lemma that was settled before the
        // targets and reads the same session key stands as an assumption at
        // both ends of the target's transition.
        let settled: BTreeMap<String, (String, Vec<Obligation>)> = lemma_obligations.iter()
            .map(|(name, chain, _)| (chain[0].key.clone(), (name.clone(), chain.clone())))
            .collect();
        let mut named = named;
        for (_, q) in named.iter_mut() {
            if let Some((_, chain)) = settled.get(&q.key) {
                q.declarations = format!("{}\n{}", chain.iter().map(|ob| ob.definition.clone()).collect::<Vec<_>>().join("\n"), q.declarations);
                let pairs = chain.iter().enumerate().map(|(i, _)| format!("(lem{i} x) (lem{i} y)")).collect::<Vec<_>>().join(" ");
                q.transition = format!("(and {} {})", q.transition, pairs);
            }
        }
        let batch = named
            .iter()
            .map(|(_, q)| BatchObligation {
                init: &q.initial,
                trans: &q.transition,
                inv_cur: &q.inv_cur,
                inv_next: &q.inv_next,
            })
            .collect::<Vec<_>>();
        let definitions = named
            .iter()
            .map(|(_, q)| q.definition.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        let session = if named.len() > 1 {
            let declarations = format!("{definitions}\n{}", named[0].1.common);
            prove_inductive_batch("QF_BV", &declarations, &batch)
        } else {
            Vec::new()
        };
        let mut index = 0usize;
        for ((_, inv), expected_parts) in &obligations {
            let mut proved = true;
            let mut why = String::new();
            for part in 0..expected_parts.len() {
                let verdict = session.get(index);
                let result = match verdict {
                    Some(SmtResult::Proved) => Ok(()),
                    _ => named[index].1.clone().prove(),
                };
                if let Err(failure) = result {
                    proved = false;
                    why = match expected_parts.len() > 1 {
                        true => format!("conjunct {}: ", part + 1),
                        false => String::new(),
                    } + failure.as_str();
                }
                index += 1;
            }
            let certificate =
                Certificate::at_model_values(&inv.name, Engine::Word, Arithmetic::Wraps, program, variants);
            findings.push(judge(module, inv, proved.then_some(certificate).ok_or(why), expected_parts.len() > 1));
        }
        continue;
    }
    findings
}

/// Splits a predicate on top-level `&&`. Each sub-predicate must read one
/// word on its own; `predicate()` still refuses anything deeper.
pub(super) fn conjoined(expr: &[Token]) -> Vec<(usize, Tokens)> {
    let components = crate::sugar::split_top(expr, "&&");
    if components.len() <= 1 {
        return vec![(0, expr.to_owned())];
    }
    components.into_iter().enumerate().collect()
}

fn part_name(k: usize, j: usize) -> String {
    format!("inv_{k}_{j}")
}

fn judge(module: &str, inv: &crate::ast::Invariant, result: Result<Certificate, String>, split: bool) -> Finding {
    let line = inv.expr.first().map(|t| t.line);
    match result {
        Ok(certificate) => {
            let sessions = if split { ", one solver session per conjunct" } else { "" };
            let message = format!(
                "invariant `{}` proved inductive under arbitrary sequences of atomic updates{sessions} (z3)",
                inv.name
            );
            Finding::pass(module, "unbounded", line, message).certified(certificate)
        }
        Err(reason) => {
            let (short, stuck) = match reason.split_once(": inductive step CTI: ") {
                Some((short, model)) => (short, Some(model.split_whitespace().collect::<Vec<_>>().join(" "))),
                None => (reason.as_str(), None),
            };
            let subject = super::claims::Subject {
                kind: danger_rt::claims::Kind::Invariant,
                id: inv.name.clone(),
                reason: format!("no proof of it: {short}"),
                stuck,
                elsewhere: false,
                run: None,
                movers: Vec::new(),
                taken: false,
                declined: false,
                cause: None,
                trace: None,
                next: String::new(),
            };
            Finding::error(module, "unbounded", line, format!("invariant `{}` not proved: {reason}", inv.name)).about(subject)
        }
    }
}

pub(super) type Words<'a> = BTreeMap<&'a str, Word<'a>>;

/// One statement's complete set of scalar-word writes. Statements are the
/// model's atomic steps, so a multi-word write — an aux block that moves
/// two ghost counters together — is one joint: the relational transition
/// applies each recorded joint exactly as written and never splits it.
pub(super) type Joint<'a> = BTreeMap<&'a str, Update>;

/// Everything the induction queries need: the scalar words, the
/// per-statement joint writes that the multi-word predicates' transition
/// relation is built from, and the model's pure-scalar `fn` views.
pub(super) struct Lowering<'a> {
    pub words: Words<'a>,
    pub joints: Vec<Joint<'a>>,
    pub pure_fns: PureFns,
}

/// The model's pure-scalar `fn` items: `fn NAME(w: PRIM) -> PRIM2 { expr }`
/// whose body names only the parameter, numerals and `- + * / %` — the
/// packed-word derived views (`state_of`, `attempts_of`). The parameter
/// name is kept with the body so a call site renders the view over its
/// argument's rendered term.
pub(super) type PureFns = BTreeMap<String, (String, Vec<Token>)>;

/// A rendered operand tree for a state-dependent store rhs or a
/// helper-call argument. `Self_` reads the written word's own pre-state;
/// a helper `fn`'s body renders INLINE (no call remains in the SMT).
#[derive(Clone, Debug)]
pub(super) enum PureTerm {
    /// The written word's own pre-state.
    Self_,
    Num(u64),
    /// Flat binary `bvadd`/`bvsub`/`bvmul`/`bvudiv`/`bvurem` over rendered
    /// sub-terms (unsigned reads for the packed-word shape the helpers
    /// carry; nothing here goes negative under the port's state laws).
    Rf(Bop, Box<PureTerm>, Box<PureTerm>),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Bop {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

// The solver and AnTT use these same checked bit patterns and transitions.
// Neither emitted proof can contain raw source tokens.
pub(super) struct Word<'a> {
    pub prim: &'a str,
    pub bits: u32,
    pub init: u64,
    pub writes: Vec<Update>,
}

#[derive(Clone)]
#[derive(Debug)]
pub(super) enum Update {
    Set(u64),
    Fetch(FetchOp, u64),
    Cas(u64, u64),
    /// A state-dependent store: the rhs's rendered operand tree over the
    /// written word's own pre-state (`PureTerm::Self_`). Only a pure
    /// function of the word itself renders — any other word read refuses
    /// the model. `current` says that the word still holds the value read.
    /// Without it the operand is some earlier value: enough for a claim about
    /// this word alone, which every earlier value met, and wrong beside
    /// another word's present value.
    Expr { term: PureTerm, current: bool },
}

pub(super) struct Predicate<'a> {
    pub word: &'a Word<'a>,
    pub mask: Option<u64>,
    pub constant: u64,
    pub comparison: Comparison,
    /// A helper-`fn` view read: the predicate compares the rendered call
    /// (`state_of(row)`) rather than the word directly.
    pub view: Option<&'a (String, Vec<Token>)>,
}

#[derive(Clone, Copy)]
pub(super) enum Comparison {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Word<'_> {
    // Only validated numbers reach SMT. In particular, signed comparisons and
    // the single representable minimum negative value use the declared width.
    fn literal(&self, tokens: &[Token]) -> Result<u64, String> {
        if self.prim == "bool" {
            return match tokens {
                [t] if t.is("false") => Ok(0),
                [t] if t.is("true") => Ok(1),
                _ => Err("expected `true` or `false` for a `bool` word".into()),
            };
        }
        let invalid = || format!("expected an in-range integer literal of type `{}`", self.prim);
        let signed = self.prim.starts_with('i');
        let (negative, token) = match tokens {
            [t] => (false, t),
            [minus, t] if signed && minus.is("-") => (true, t),
            _ => return Err(invalid()),
        };
        let magnitude = u128::from(super::scalar::magnitude(self.prim, token).ok_or_else(invalid)?);
        let modulus = 1u128 << self.bits;
        let limit = if signed { modulus / 2 } else { modulus };
        if magnitude >= limit && !(negative && magnitude == limit) {
            return Err(invalid());
        }
        let value = if negative {
            (modulus - magnitude) % modulus
        } else {
            magnitude
        };
        Ok(value as u64)
    }

    fn record(&mut self, op: &Op, rhs: impl FnOnce(&[Token]) -> Result<Update, String>) -> Result<Option<Update>, String> {
        let update = match op {
            Op::Store { value, .. } | Op::Swap { value, .. } => match self.literal(value) {
                Ok(constant) => Update::Set(constant),
                // A non-literal rhs is a pure function of the written
                // word itself — the packed-word writer shape (`store
                // row = attempts_of(w) * 6 + 4;` with `w` bound by
                // `load row`). Anything else refuses out of the
                // fragment. Booleans and signed words keep the literal rule.
                Err(why) if self.prim == "bool" || self.prim.starts_with('i') => return Err(why),
                Err(why) => rhs(value).map_err(|_| why)?,
            },
            // Atomic fetch arithmetic wraps, including every successful checked
            // model step. Inductiveness does not prove overflow freedom.
            Op::Fetch { kind, value, .. } => Update::Fetch(*kind, self.literal(value)?),
            Op::Cas { old, new, .. } => Update::Cas(self.literal(old)?, self.literal(new)?),
            Op::Load { until: None, .. } => return Ok(None),
            _ => return Err("unsupported atomic operation".into()),
        };
        self.writes.push(update.clone());
        Ok(Some(update))
    }
}

