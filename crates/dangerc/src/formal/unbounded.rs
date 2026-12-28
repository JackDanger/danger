//! Induction over arbitrary sequences of literal updates to one fixed-width atomic.
//!
//! Declared properties, fairness and recovery blocks ride along: the temporal
//! obligations are separately machine-checked by exploration (see
//! `progress`), so they neither carry the induction nor block it.
//!
//! Each proof uses the actual invariant, initializer and every possible writer.
//! Forgetting control flow admits extra steps. It can prevent induction, but cannot
//! remove an execution. See docs/formal-induction.md for the supported fragment.

use danger_rt::engines::smt_induction::{
    prove_inductive, prove_inductive_batch, BatchObligation, SmtResult,
};
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    FetchOp, InvariantScope, Op, Ordering, Place, Program, Rhs, SharedKind, Stmt, StmtKind, Tokens,
};
use crate::formal::{Arithmetic, Certificate, Engine, Finding};
use crate::lexer::{Kind, Token};

pub(super) type Lowered<'a> = Result<Lowering<'a>, String>;

/// Every invariant's obligations, grouped by the words they read: a
/// word for the single-word shape, or its sorted pair for the relational
/// one. One invariant may carry several obligations: a conjunction of
/// comparisons is one obligation per conjunct, and a single-word predicate
/// is one. Conjoining per-conjunct proofs is exact: the transition
/// relation covers the words' writers, and a step that keeps every
/// conjunct keeps the conjunction.
type Grouped<'a> =
    BTreeMap<String, Vec<((usize, &'a crate::ast::Invariant), Vec<(usize, Tokens)>)>>;

pub(super) fn analyze_with_smt(
    module: &str,
    program: &Program,
    lowered: Option<&Lowered<'_>>,
    variants: &[String],
) -> Vec<Finding> {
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
    if program.invariants.is_empty() {
        return vec![Finding::error(
            module,
            "unbounded",
            None,
            "--prove requires a state invariant",
        )];
    }

    let lowering = match lowered {
        Ok(lowering) => lowering,
        Err(reason) => {
            if super::loc_prove::supports(program) {
                return super::loc_prove::analyze_with_smt(module, program, variants);
            }
            return vec![Finding::error(
                module,
                "unbounded",
                None,
                format!("cannot prove: {reason}"),
            )];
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
            .map(|(_, tokens)| {
                query_named(
                    &lowering.words,
                    &lowering.pure_fns,
                    &lowering.joints,
                    tokens,
                    &name,
                )
            })
            .collect::<Result<Vec<_>, String>>();
        let line = lemma.expr.first().map(|t| t.line);
        let group = match group {
            Ok(group) => group,
            Err(reason) => {
                return vec![Finding::error(
                    module,
                    "unbounded",
                    line,
                    format!("cannot prove lemma `{}`: {reason}", lemma.name),
                )];
            }
        };
        let mut chain: Vec<Obligation> = Vec::new();
        for mut obligation in group {
            // Assume the lemmas proven earlier at both ends of every step.
            for (m, earlier) in program.lemmas.iter().take(n).enumerate() {
                let earlier_key = query_named(
                    &lowering.words,
                    &lowering.pure_fns,
                    &lowering.joints,
                    &conjoined(&earlier.expr)[0].1,
                    &format!("lem{m}"),
                )
                .map(|ob| ob.key);
                match earlier_key {
                    Ok(earlier_key) if earlier_key == obligation.key => {
                        let earlier_name = format!("lem{m}");
                        if let Ok(own) = query_named(
                            &lowering.words,
                            &lowering.pure_fns,
                            &lowering.joints,
                            &conjoined(&earlier.expr)[0].1,
                            &earlier_name,
                        ) {
                            obligation.declarations =
                                format!("{}\n{}", obligation.declarations, own.definition);
                            obligation.transition =
                                format!("(and {} (lem{m} x) (lem{m} y))", obligation.transition);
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
        let key = match query_named(
            &lowering.words,
            &lowering.pure_fns,
            &lowering.joints,
            &parts[0].1,
            "inv",
        ) {
            Ok(obligation) => obligation.key,
            Err(reason) => {
                let line = inv.expr.first().map(|t| t.line);
                return vec![Finding::error(
                    module,
                    "unbounded",
                    line,
                    format!("cannot prove: {reason}"),
                )];
            }
        };
        let entry = grouped.entry(key).or_default();
        entry.push(((k, inv), parts));
    }
    let mut findings = Vec::new();
    for (lemma_name, chain, line) in lemma_obligations.iter() {
        for obligation in chain {
            if let Err(fail) = obligation.clone().prove() {
                return vec![Finding::error(
                    module,
                    "unbounded",
                    None,
                    format!("lemma `{lemma_name}`: {fail}"),
                )];
            }
        }
        findings.push(Finding::pass(
            module,
            "lemma",
            *line,
            format!(
                "`{lemma_name}` proved inductive (z3), {} obligation(s)",
                chain.len()
            ),
        ));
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
                query_named(
                    &lowering.words,
                    &lowering.pure_fns,
                    &lowering.joints,
                    part,
                    &name,
                )
                .map(|obligation| (*inv, obligation))
            })
            .collect::<Result<Vec<_>, String>>();
        let named = match named {
            Ok(named) => named,
            Err(reason) => {
                let line = entries
                    .first()
                    .and_then(|(_, _, inv, _)| inv.expr.first().map(|t| t.line));
                return vec![Finding::error(
                    module,
                    "unbounded",
                    line,
                    format!("cannot prove: {reason}"),
                )];
            }
        };
        // The chain for this group: every lemma that was settled before the
        // targets and reads the same session key stands as an assumption at
        // both ends of the target's transition.
        let settled: BTreeMap<String, (String, Vec<Obligation>)> = lemma_obligations
            .iter()
            .map(|(name, chain, _)| (chain[0].key.clone(), (name.clone(), chain.clone())))
            .collect();
        let mut named = named;
        for (_, q) in named.iter_mut() {
            if let Some((_, chain)) = settled.get(&q.key) {
                q.declarations = format!(
                    "{}\n{}",
                    chain
                        .iter()
                        .map(|ob| ob.definition.clone())
                        .collect::<Vec<_>>()
                        .join("\n"),
                    q.declarations
                );
                let pairs = chain
                    .iter()
                    .enumerate()
                    .map(|(i, _)| format!("(lem{i} x) (lem{i} y)"))
                    .collect::<Vec<_>>()
                    .join(" ");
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
            let certificate = Certificate::at_model_values(
                &inv.name,
                Engine::Word,
                Arithmetic::Wraps,
                program,
                variants,
            );
            findings.push(judge(
                module,
                inv,
                proved.then_some(certificate).ok_or(why),
                expected_parts.len() > 1,
            ));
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

fn judge(
    module: &str,
    inv: &crate::ast::Invariant,
    result: Result<Certificate, String>,
    split: bool,
) -> Finding {
    let line = inv.expr.first().map(|t| t.line);
    match result {
        Ok(certificate) => {
            let sessions = if split {
                ", one solver session per conjunct"
            } else {
                ""
            };
            let message = format!(
                "invariant `{}` proved inductive under arbitrary sequences of atomic updates{sessions} (z3)",
                inv.name
            );
            Finding::pass(module, "unbounded", line, message).certified(certificate)
        }
        Err(reason) => {
            let (short, stuck) = match reason.split_once(": inductive step CTI: ") {
                Some((short, model)) => (
                    short,
                    Some(model.split_whitespace().collect::<Vec<_>>().join(" ")),
                ),
                None => (reason.as_str(), None),
            };
            let subject = super::claims::Subject {
                kind: danger_rt::claims::Kind::Invariant,
                id: inv.name.clone(),
                reason: format!("no proof of it: {short}"),
                stuck,
                elsewhere: false,
                run: None,
                declined: false,
                next: String::new(),
            };
            Finding::error(
                module,
                "unbounded",
                line,
                format!("invariant `{}` not proved: {reason}", inv.name),
            )
            .about(subject)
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

/// A local's value as a function of one value that one read of one word returned.
#[derive(Clone, Debug)]
struct Snapshot {
    /// The word and which read of it, or `None` for a constant.
    read: Option<(String, usize)>,
    term: PureTerm,
}

/// What each local of a process holds. A name with no snapshot is known to
/// hold something else, so it never falls back to the word of that name.
type Locals = BTreeMap<String, Option<Snapshot>>;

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

#[derive(Clone, Debug)]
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
    Expr {
        term: PureTerm,
        current: bool,
    },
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
        let invalid = || {
            format!(
                "expected an in-range integer literal of type `{}`",
                self.prim
            )
        };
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

    fn record(
        &mut self,
        op: &Op,
        rhs: impl FnOnce(&[Token]) -> Result<Update, String>,
    ) -> Result<Option<Update>, String> {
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

#[cfg(test)]
pub(super) fn lower_program(program: &Program) -> Lowered<'_> {
    lower_program_with_variants(program, &[])
}

/// Lowers the program for induction under a `--variant` selection: a
/// branch whose condition names a declared variant (or its negation) only
/// contributes the side the selection takes, so the folded transition
/// relation covers the selected run — the base selection (`[]`) keeps
/// every variant-false arm, and a broken variant's amputation stays out
/// of the base program's proof.
pub(super) fn lower_program_with_variants<'a>(
    program: &'a Program,
    selected: &[String],
) -> Lowered<'a> {
    let active: BTreeSet<String> = selected.iter().cloned().collect();
    let declared: BTreeSet<String> = program.variants.iter().map(|v| v.name.clone()).collect();
    let (_, infos) = crate::sema::analyze(program).map_err(|e| e.to_string())?;
    // Translation validation removes only the guarantees it has already proved.
    // A remaining contract can neither supply an assumption nor inherit a pass.
    if let Some(contract) = program.contracts.first() {
        return Err(format!(
            "unproved or unsupported contract `{}`",
            contract.name
        ));
    }
    // A `use` item only names a type the element code needs (the lock's
    // std::sync::Mutex is the one that appears); it cannot touch the
    // proof state, so it does not gate the lowering. A pure-scalar `fn`
    // wraps one parameter's `- + * / %` arithmetic over numerals — a
    // derived view whose call sites (stores, invariant atoms) the
    // induction renders into SMT. Its body shape is validated in the
    // collection below, and every shape-invalid `fn` (ops over state
    // words, `aux` blocks, statements) stays OUT of the map, gating the
    // model: the accepted fragment fails closed.
    let pure_fns = collect_pure_fns(&program.rust_items);
    // A model with `spec`/`refines` machines still lowers: the induction
    // covers the MODEL's own invariants (the spec's obligations ride the
    // pair machinery separately), so a refinement and an inductive proof
    // coexist — each engine owns its own verdict, and --prove's pass
    // count reads the model's invariant list.
    if !program.params.is_empty() {
        return Err(format!(
            "the model's param `{}` bounds the exploration but has no solver scalar: the induction covers bounds-less models",
            program.params[0].name
        ));
    }
    if !program.rust_items.iter().all(|item| {
        item.keyword == "use"
            || item
                .name
                .as_deref()
                .is_some_and(|name| pure_fns.contains_key(name))
    }) || !program.transitions.is_empty()
        || !program.monitors.is_empty()
        || !program.bindings.is_empty()
        || program
            .models
            .iter()
            .any(|m| !m.values.is_empty() || !m.constraints.is_empty())
        || program
            .invariant_scopes
            .iter()
            .any(|(_, scope)| *scope == InvariantScope::Assumed)
    {
        return Err(
            "only unconditional state invariants in a scalar atomic model are supported".into(),
        );
    }
    let mut names = BTreeSet::new();
    for inv in &program.invariants {
        if !names.insert(&inv.name) {
            return Err(format!("duplicate invariant `{}`", inv.name));
        }
    }

    let mut words = Words::new();
    for shared in &program.shared {
        let prim = match &shared.kind {
            SharedKind::Atomic { prim } if !shared.havoc && !shared.durable => prim.as_str(),
            // The region lock is bookkeeping: no invariant reads it, and
            // the statements below just descend the region's body.
            SharedKind::Mutex { .. } => continue,
            SharedKind::AtomicArray { .. } => {
                return Err(format!(
                    "the model's shared array `{}` has no solver scalar form: the induction covers scalar words (the explorer and the refines engine check the array model)",
                    shared.name
                ));
            }
            _ => return Err(format!("unsupported shared state `{}`", shared.name)),
        };
        let bits = match prim {
            "i8" | "u8" | "bool" => 8,
            "i16" | "u16" => 16,
            "i32" | "u32" => 32,
            "i64" | "u64" => 64,
            _ => return Err(format!("unsupported atomic type `{prim}`")),
        };
        let mut word = Word {
            prim,
            bits,
            init: 0,
            writes: Vec::new(),
        };
        word.init = word.literal(&shared.init)?;
        words.insert(&shared.name, word);
    }
    for aux in &program.auxes {
        // A ghost word shares the shared words' fixed widths and literal
        // rules. Nothing else about it changes: its updates join the same
        // transition relation below, and an invariant over it proves like
        // one over a shared word.
        if aux.init.first().is_some_and(|t| t.is("|")) {
            return Err(format!("unsupported ghost initializer for `{}`", aux.name));
        }
        let prim = match aux.ty.as_slice() {
            [t] => t.text.as_str(),
            _ => return Err(format!("unsupported ghost state `{}`", aux.name)),
        };
        let bits = match prim {
            "i8" | "u8" | "bool" => 8,
            "i16" | "u16" => 16,
            "i32" | "u32" => 32,
            "i64" | "u64" => 64,
            _ => return Err(format!("unsupported atomic type `{prim}`")),
        };
        let mut word = Word {
            prim,
            bits,
            init: 0,
            writes: Vec::new(),
        };
        word.init = word.literal(&aux.init)?;
        words.insert(&aux.name, word);
    }
    let ghosts: BTreeSet<String> = program.auxes.iter().map(|a| a.name.clone()).collect();
    let mut guards = BTreeMap::new();
    for proc in &program.procs {
        guarded(&proc.body, &mut Vec::new(), &mut guards);
    }
    let mut joints = Vec::new();
    for (proc, info) in program.procs.iter().zip(infos) {
        if let Some((name, lo, hi)) = &proc.index {
            let bound = |tokens: &[Token]| matches!(tokens, [t] if t.kind == Kind::Literal && t.text.parse::<usize>().is_ok());
            if words.contains_key(name.as_str()) || !bound(lo) || !bound(hi) {
                return Err(format!("unsupported index for proc `{}`", proc.name));
            }
        }
        if proc.mailbox.is_some() {
            return Err("mailboxes are unsupported".into());
        }
        let mut lowerer = Lowerer {
            words: &mut words,
            joints: &mut joints,
            assignable: &info.real_locals,
            ghosts: &ghosts,
            declared: &declared,
            active: &active,
            pure_fns: &pure_fns,
            guards: &guards,
            locals: Locals::new(),
            current: BTreeSet::new(),
            held: Vec::new(),
            reads: 0,
        };
        if let Some((index, _, _)) = &proc.index {
            lowerer.locals.insert(index.clone(), None);
        }
        lowerer.statements(&proc.body)?;
    }
    Ok(Lowering {
        words,
        joints,
        pure_fns,
    })
}

/// Collects the model's pure-scalar `fn` views. The accepted shape:
/// `fn NAME(w: PRIM) -> PRIM2 { <expr> }` whose body is one parameter's
/// arithmetic over numerals and `- + * / %`, optionally parenthesized and
/// closed by one `as`-cast (the `usize` reads). Anything else about the
/// item leaves it out, and the rust-items gate refuses the model.
fn collect_pure_fns(items: &[crate::ast::RustItem]) -> PureFns {
    let mut pure_fns = PureFns::new();
    for item in items {
        if item.keyword != "fn" {
            continue;
        }
        let Some(name) = item.name.as_deref() else {
            continue;
        };
        let Some(open) = item.body.iter().position(|t| t.is("{")) else {
            continue;
        };
        let Some(close) = item.body.iter().rposition(|t| t.is("}")) else {
            continue;
        };
        if close <= open + 1 {
            continue;
        }
        let inner = &item.body[open + 1..close];
        // The one parameter is a plain unsigned word: a reference could change
        // the caller's local.
        let unsigned = |t: &Token| match t.text.as_str() {
            "u8" => Some(8),
            "u16" => Some(16),
            "u32" => Some(32),
            "u64" | "usize" => Some(64),
            _ => None,
        };
        let Some(paren) = item.body.iter().position(|t| t.is("(")) else {
            continue;
        };
        let [param_tok, colon, ty, end, ..] = &item.body[paren + 1..] else {
            continue;
        };
        let Some(width) = unsigned(ty) else { continue };
        if !param_tok.is_ident() || !colon.is(":") || !end.is(")") {
            continue;
        }
        // A trailing cast (`(w % 5) as usize`) belongs to the view's own
        // return type: the call site renders over the written word's
        // declared width instead, so the cast must keep every value.
        let mut toks = inner;
        if toks.len() >= 2 && toks[toks.len() - 2].is("as") {
            if unsigned(&toks[toks.len() - 1]).is_none_or(|to| to < width) {
                continue;
            }
            toks = &toks[..toks.len() - 2];
        }
        let param = param_tok.text.clone();
        let ok = toks.iter().all(|t| {
            t.kind == crate::lexer::Kind::Literal
                || t.kind == crate::lexer::Kind::Punct
                || t.text == param
        });
        if !ok || toks.is_empty() {
            continue;
        }
        pure_fns.insert(name.to_owned(), (param, toks.to_owned()));
    }
    pure_fns
}

/// The locks held at every write of a word, over the whole program.
fn guarded(
    stmts: &[Stmt],
    held: &mut Vec<String>,
    guards: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for stmt in stmts {
        if let Some(op) = stmt.op().filter(|op| !matches!(op, Op::Load { .. })) {
            if let Some(place) = op.place() {
                let here: BTreeSet<String> = held.iter().cloned().collect();
                guards
                    .entry(place.name.clone())
                    .and_modify(|all| all.retain(|l| here.contains(l)))
                    .or_insert(here);
            }
        }
        let lock = match &stmt.kind {
            StmtKind::Lock {
                lock, index: None, ..
            } => Some(lock.clone()),
            _ => None,
        };
        held.extend(lock.clone());
        for child in stmt.children() {
            guarded(child, held, guards);
        }
        if lock.is_some() {
            held.pop();
        }
    }
}

/// The names an expression may change: all it mentions, once it holds
/// anything that could write a local.
fn disturbed(tokens: &[Token]) -> Vec<String> {
    let writes = |t: &Token| {
        t.kind == Kind::Punct
            && (matches!(t.text.as_str(), "{" | "." | "|" | "||")
                || (t.text.ends_with('=') && !matches!(t.text.as_str(), "==" | "!=" | "<=" | ">=")))
    };
    if tokens
        .iter()
        .any(|t| writes(t) || t.is("mut") || t.is("let"))
    {
        tokens
            .iter()
            .filter(|t| t.is_ident())
            .map(|t| t.text.clone())
            .collect()
    } else {
        Vec::new()
    }
}

struct Lowerer<'l, 'a> {
    words: &'l mut Words<'a>,
    joints: &'l mut Vec<Joint<'a>>,
    assignable: &'l BTreeSet<String>,
    ghosts: &'l BTreeSet<String>,
    declared: &'l BTreeSet<String>,
    active: &'l BTreeSet<String>,
    pure_fns: &'l PureFns,
    guards: &'l BTreeMap<String, BTreeSet<String>>,
    locals: Locals,
    /// The reads whose word cannot have changed since: under a lock held at
    /// every write of it, with no write by this process after the read.
    current: BTreeSet<(String, usize)>,
    /// The locks around the statement. Holders of different elements of a
    /// lock array exclude nobody, so an indexed one has no name here.
    held: Vec<String>,
    reads: usize,
}

impl Lowerer<'_, '_> {
    fn forget(&mut self, names: impl IntoIterator<Item = String>) {
        for name in names {
            self.locals.insert(name, None);
        }
    }

    /// Every name and word that some statement of `body` writes or binds.
    fn forget_writes(&mut self, body: &[Stmt]) {
        let (mut names, mut words) = (Vec::new(), BTreeSet::new());
        crate::ast::walk(body, &mut |s| {
            names.extend(binds(s));
            if let Some(place) = s
                .op()
                .filter(|op| !matches!(op, Op::Load { .. }))
                .and_then(Op::place)
            {
                words.insert(place.name.clone());
            }
        });
        self.forget(names);
        self.current.retain(|(word, _)| !words.contains(word));
    }

    /// A body that may run or not, or whose bindings end with it: afterwards
    /// a local is known only if the body left it alone.
    fn nested(&mut self, body: &[Stmt]) -> Result<(), String> {
        let (locals, current) = (self.locals.clone(), self.current.clone());
        self.statements(body)?;
        self.locals = locals;
        self.current = current;
        self.forget_writes(body);
        Ok(())
    }

    fn statements(&mut self, stmts: &[Stmt]) -> Result<(), String> {
        for stmt in stmts {
            let unsupported = || format!("unsupported statement at line {}", stmt.line);
            match &stmt.kind {
                StmtKind::Let {
                    name,
                    aux: false,
                    rhs: Rhs::Expr(tokens),
                    ..
                } => {
                    self.forget(disturbed(tokens));
                    let value = self.render(tokens, None, u64::BITS).ok();
                    self.locals.insert(name.clone(), value);
                }
                StmtKind::Let {
                    name,
                    aux: false,
                    rhs: Rhs::Op(op),
                    ..
                } => self.bind(stmt.line, name, op)?,
                StmtKind::Assign { name, op } if self.assignable.contains(name) => {
                    self.bind(stmt.line, name, op)?
                }
                StmtKind::OpStmt(op) => self.leaf_op(stmt.line, op)?,
                // Control flow is forgotten: every branch's updates join the
                // transition relation, so a pass covers the model and every
                // variant it can gate. Statements that only observe (an `aux`
                // assertion) and labels contribute nothing.
                StmtKind::Loop { body }
                | StmtKind::While { body, .. }
                | StmtKind::For { body, .. } => {
                    self.forget(binds(stmt));
                    self.forget_writes(body);
                    self.nested(body)?;
                }
                StmtKind::Block(body) => self.nested(body)?,
                StmtKind::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    // A branch whose condition names a declared variant (or
                    // its negation) contributes only the side the selection
                    // takes: the folded relation then covers exactly the
                    // selected run. Every other condition folds both sides as
                    // before.
                    self.forget(binds(stmt));
                    let side = variant_side(cond, self.declared, self.active);
                    let (before, current) = (self.locals.clone(), self.current.clone());
                    if side != Some(false) {
                        self.nested(then)?;
                    }
                    let after = std::mem::replace(&mut self.locals, before);
                    let still = std::mem::replace(&mut self.current, current);
                    if let (Some(otherwise), true) = (otherwise, side != Some(true)) {
                        self.nested(otherwise)?;
                    }
                    self.forget(
                        after
                            .into_iter()
                            .filter(|(_, v)| v.is_none())
                            .map(|(name, _)| name),
                    );
                    self.current.retain(|read| still.contains(read));
                }
                StmtKind::Match { arms, .. } => {
                    self.forget(binds(stmt));
                    for (_, body) in arms {
                        self.forget_writes(body);
                    }
                    for (_, body) in arms {
                        self.nested(body)?;
                    }
                }
                StmtKind::Lock {
                    guard,
                    lock,
                    index,
                    until,
                    body,
                    ..
                } => {
                    // The region's ops join the same transition relation; the
                    // relation's forgetting admits extra interleavings inside
                    // the region, never fewer than the explorer's steps.
                    self.forget(
                        until
                            .iter()
                            .flat_map(|u| disturbed(u))
                            .chain([guard.clone()]),
                    );
                    self.held.push(if index.is_none() {
                        lock.clone()
                    } else {
                        String::new()
                    });
                    self.nested(body)?;
                    self.held.pop();
                    let (guards, held) = (self.guards, &self.held);
                    self.current.retain(|(word, _)| {
                        guards
                            .get(word)
                            .is_none_or(|g| g.iter().any(|l| held.contains(l)))
                    });
                }
                StmtKind::Aux(tokens) => self
                    .aux_block(tokens)
                    .map_err(|e| format!("line {}: {e}", stmt.line))?,
                StmtKind::Label(_)
                | StmtKind::Pause
                | StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Return => {}
                _ => return Err(unsupported()),
            }
        }
        Ok(())
    }

    /// `name` takes the value `op` returns: for a load, a swap or a fetch,
    /// what the word held then.
    fn bind(&mut self, line: u32, name: &str, op: &Op) -> Result<(), String> {
        self.leaf_op(line, op)?;
        let place = op
            .place()
            .ok_or_else(|| format!("unsupported statement at line {line}"))?;
        let value = matches!(op, Op::Load { .. } | Op::Swap { .. } | Op::Fetch { .. }).then(|| {
            self.reads += 1;
            let read = (place.name.clone(), self.reads);
            let steady = self
                .guards
                .get(&place.name)
                .is_none_or(|g| g.iter().any(|l| self.held.contains(l)));
            if steady && matches!(op, Op::Load { .. }) {
                self.current.insert(read.clone());
            }
            Snapshot {
                read: Some(read),
                term: PureTerm::Self_,
            }
        });
        self.locals.insert(name.to_owned(), value);
        Ok(())
    }

    fn render(&self, tokens: &[Token], own: Option<&str>, bits: u32) -> Result<Snapshot, String> {
        let read = std::cell::RefCell::new(None);
        let resolve = Resolve {
            own,
            bits,
            locals: &self.locals,
            pure_fns: self.pure_fns,
            read: &read,
        };
        let term = pure_tokens(tokens, &resolve, 0)?;
        Ok(Snapshot {
            read: read.into_inner(),
            term,
        })
    }

    /// One leaf statement's write: the scalar-place resolution, the word's
    /// record (its own pure-view fallback on a non-literal store), and the
    /// statement's own one-write joint push. One leaf statement is one joint
    /// write: every op in the model is its own atomic step here, and the
    /// relational transition adds each recorded joint as a unit.
    fn leaf_op(&mut self, line: u32, op: &Op) -> Result<(), String> {
        if matches!(op, Op::Fence) {
            return Ok(());
        }
        let place = op
            .place()
            .filter(|p| p.index.is_none())
            .ok_or_else(|| format!("expected a scalar atomic operation at line {line}"))?;
        if let Some((name, update)) = self
            .record(op, place, false)
            .map_err(|e| format!("line {line}: {e}"))?
        {
            self.joints.push([(name, update)].into_iter().collect());
        }
        Ok(())
    }
}

impl<'a> Lowerer<'_, 'a> {
    fn record(
        &mut self,
        op: &Op,
        place: &Place,
        ghost: bool,
    ) -> Result<Option<(&'a str, Update)>, String> {
        let unknown = || format!("unknown word `{}`", place.name);
        let (name, bits) = self
            .words
            .get_key_value(place.name.as_str())
            .map(|(k, w)| (*k, w.bits))
            .ok_or_else(unknown)?;
        let mut word = self.words.remove(name).ok_or_else(unknown)?;
        let update = word.record(op, |value| {
            let Snapshot { read, term } = self.render(value, ghost.then_some(name), bits)?;
            if !fits(&term, bits) {
                return Err("numeral out of the written word's range".into());
            }
            let current = match &read {
                None => true,
                // Outside a region the model gains nothing from a snapshot
                // that another process may already have replaced.
                Some((from, _)) if from != name || (self.held.is_empty() && !ghost) => {
                    return Err("a stale or foreign read".into());
                }
                Some(read) => read.1 == 0 || self.current.contains(read),
            };
            Ok(Update::Expr { term, current })
        });
        self.words.insert(name, word);
        let update = update?;
        if update.is_some() {
            self.current.retain(|(from, _)| from != name);
        }
        Ok(update.map(|u| (name, u)))
    }

    /// The only `aux { .. }` content induction accepts: whole statements of the
    /// form `ghost += lit;`, `ghost -= lit;` or `ghost = lit;`, where the place
    /// is a declared scalar ghost word and the literal is in range for its type.
    /// Anything else in an aux block — loads, calls, conditionals, arrays,
    /// shared words — keeps the model outside the prover's fragment, exactly
    /// like other unsupported syntax. The statements are checked with the same
    /// literal and update rules as the shared words, so only validated numbers
    /// reach the solver.
    fn aux_block(&mut self, tokens: &Tokens) -> Result<(), String> {
        let unsupported = "unsupported update in an aux block (a scalar ghost with an in-range literal is the accepted fragment)";
        // The whole block is one statement, so all its ghost writes are one
        // joint: the paired counters move together in the relational
        // transition, never split.
        let mut group: Joint<'a> = Joint::new();
        for segment in tokens.split(|t| t.is(";")) {
            if segment.is_empty() {
                continue;
            }
            let line = segment.first().map(|t| t.line).unwrap_or(0);
            let refused = || format!("line {line}: {unsupported}");
            let [name, assign, value @ ..] = segment else {
                return Err(refused());
            };
            match value {
                [_] => {}
                [minus, _] if minus.is("-") => {}
                _ => return Err(refused()),
            }
            let place = Place {
                name: name.text.clone(),
                index: None,
            };
            let fetch = |kind| Op::Fetch {
                place: place.clone(),
                order: Ordering::SeqCst,
                kind,
                value: value.to_owned(),
            };
            let op = match assign.text.as_str() {
                "+=" => fetch(FetchOp::Add),
                "-=" => fetch(FetchOp::Sub),
                "|=" => fetch(FetchOp::Or),
                "&=" => fetch(FetchOp::And),
                "^=" => fetch(FetchOp::Xor),
                "=" => Op::Store {
                    place: place.clone(),
                    order: Ordering::SeqCst,
                    value: value.to_owned(),
                },
                _ => return Err(refused()),
            };
            // The place must name a declared scalar ghost: aux code mutates
            // model-only state. A shared, unknown, or non-ghost name cannot lower.
            if !self.ghosts.contains(name.text.as_str()) {
                return Err(format!(
                    "line {line}: `{}` is not a declared ghost word",
                    name.text
                ));
            }
            if let Some((word, update)) = self
                .record(&op, &place, true)
                .map_err(|e| format!("line {line}: {e}"))?
            {
                // A joint holds one update of each word, so a second would
                // hide the first.
                if group.insert(word, update).is_some() {
                    return Err(format!(
                        "line {line}: a second update of `{word}` in one aux block"
                    ));
                }
            }
        }
        if !group.is_empty() {
            self.joints.push(group);
        }
        Ok(())
    }
}

/// The names a statement writes or binds itself, apart from its nested bodies'.
fn binds(stmt: &Stmt) -> Vec<String> {
    let mentioned = |tokens: &[Token]| {
        tokens
            .iter()
            .filter(|t| t.is_ident())
            .map(|t| t.text.clone())
            .collect::<Vec<_>>()
    };
    match &stmt.kind {
        StmtKind::Let { name, rhs, .. } => {
            let mut names = vec![name.clone()];
            if let Rhs::Expr(tokens) = rhs {
                names.extend(disturbed(tokens));
            }
            names
        }
        StmtKind::Assign { name, .. } => vec![name.clone()],
        StmtKind::If { cond, .. } | StmtKind::While { cond, .. } => disturbed(cond),
        StmtKind::For { var, iter, .. } => {
            disturbed(iter).into_iter().chain([var.clone()]).collect()
        }
        StmtKind::Match {
            scrutinee, arms, ..
        } => disturbed(scrutinee)
            .into_iter()
            .chain(arms.iter().flat_map(|(pattern, _)| mentioned(pattern)))
            .collect(),
        StmtKind::Lock { guard, until, .. } => until
            .iter()
            .flat_map(|u| disturbed(u))
            .chain([guard.clone()])
            .collect(),
        StmtKind::Rust(tokens) => mentioned(tokens),
        _ => Vec::new(),
    }
}

/// Whether an `if` condition is a plain variant gate (the identifier of a
/// declared variant, or its negation, optionally parenthesized): `Some`
/// carries whether the selected run takes the `then` branch. Only a
/// declared variant gates — any other identifier folds both sides, exactly
/// as before.
fn variant_side(
    cond: &[Token],
    declared: &BTreeSet<String>,
    active: &BTreeSet<String>,
) -> Option<bool> {
    let cond = unparen(cond);
    let (negative, ident) = match cond {
        [t] if t.is_ident() => (false, t.text.clone()),
        [bang, t] if bang.is("!") && t.is_ident() => (true, t.text.clone()),
        _ => return None,
    };
    if !declared.contains(&ident) {
        return None;
    }
    let taken = active.contains(&ident);
    Some(if negative { !taken } else { taken })
}

fn unparen(tokens: &[Token]) -> &[Token] {
    // Only remove parentheses around the entire expression. In (x) == (0)
    // the first closing parenthesis belongs to the left operand.
    if let [open, body @ .., close] = tokens {
        if open.is("(") && close.is(")") {
            let mut depth = 0;
            for token in body {
                if token.is("(") {
                    depth += 1;
                } else if token.is(")") {
                    if depth == 0 {
                        return tokens;
                    }
                    depth -= 1;
                }
            }
            if depth == 0 {
                return body;
            }
        }
    }
    tokens
}

// Use a single SMT definition for both occurrences of the predicate, so
// renaming a variable cannot accidentally change any other term. The
// definition is kept beside the state declarations: the batched session
// declares every obligation's definition once and asserts each one under its
// own `push`/`pop`.
#[derive(Clone)]
struct Obligation {
    key: String,
    definition: String,
    common: String,
    declarations: String,
    initial: String,
    transition: String,
    inv_cur: String,
    inv_next: String,
}

impl Obligation {
    fn prove(self) -> Result<(), String> {
        match prove_inductive(
            "QF_BV",
            &self.declarations,
            &self.initial,
            &self.transition,
            &self.inv_cur,
            &self.inv_next,
        ) {
            SmtResult::Proved => Ok(()),
            SmtResult::Counterexample(model) if model.starts_with("base case failed:") => {
                Err("initial state violates the invariant (z3)".into())
            }
            SmtResult::Counterexample(model) => Err(format!(
                "an allowed update can break the invariant (z3 induction step): {model}"
            )),
            SmtResult::Unavailable => {
                Err("z3 unavailable, failed or returned incomplete or unknown evidence".into())
            }
        }
    }
}

/// The AnTT comparison term for one parsed alternative, and the group
/// rendering: alternatives joined by AnTT's own `||`, so a disjunction over
/// one word is one predicate for AnTT the way it is for the SMT define-fun.
pub(super) fn antt_compare(p: &Predicate<'_>) -> String {
    let mut a = p
        .mask
        .map_or_else(|| "x".to_owned(), |mask| format!("(bit_and x {mask})"));
    let mut b = p.constant.to_string();
    // Rotating both sides by half the modulus turns signed order into
    // unsigned order. Do this after masking, including for i64::MIN.
    if p.word.prim.starts_with('i') && !matches!(p.comparison, Comparison::Eq | Comparison::Ne) {
        let modulus = 1u128 << p.word.bits;
        let half = modulus / 2;
        a = format!("(({a} + {half}) % {modulus})");
        b = ((u128::from(p.constant) + half) % modulus).to_string();
    }
    match p.comparison {
        Comparison::Eq => format!("eqb {a} {b}"),
        Comparison::Ne => format!("not (eqb {a} {b})"),
        Comparison::Lt => format!("ltb {a} {b}"),
        Comparison::Le => format!("leb {a} {b}"),
        Comparison::Gt => format!("ltb {b} {a}"),
        Comparison::Ge => format!("leb {b} {a}"),
    }
}

pub(super) fn antt_compare_group(group: &[Predicate<'_>]) -> String {
    match group {
        [one] => antt_compare(one),
        many => many
            .iter()
            .map(antt_compare)
            .collect::<Vec<_>>()
            .join(" || "),
    }
}

/// One comparison side after the structure check: a word (kept with its
/// map key, its optional mask and an optional helper-`fn` view) or a
/// literal token run waiting for the pair's width.
#[derive(Clone)]
enum Side<'a> {
    Word {
        name: &'a str,
        word: &'a Word<'a>,
        mask: Option<u64>,
        view: Option<&'a (String, Vec<Token>)>,
    },
    Literal {
        tokens: Tokens,
    },
}

fn parse_side<'a>(
    words: &'a Words<'a>,
    pure_fns: &'a PureFns,
    side: &[Token],
    unsupported: &str,
) -> Result<Side<'a>, String> {
    let side = unparen(side);
    let Some((t, rest)) = side.split_first() else {
        return Err(unsupported.to_owned());
    };
    if t.is_ident() {
        if let Some(word) = words.get(t.text.as_str()) {
            let name = words
                .keys()
                .copied()
                .find(|k| *k == t.text.as_str())
                .ok_or_else(|| unsupported.to_owned())?;
            let mask = match rest {
                [] => None,
                [and, mask @ ..] if and.is("&") => Some(word.literal(mask)?),
                _ => return Err(unsupported.to_owned()),
            };
            return Ok(Side::Word {
                name,
                word,
                mask,
                view: None,
            });
        }
        if let Some(view_entry) = pure_fns.get(t.text.as_str()) {
            // A pure-scalar view's own body shape rides in the map entry:
            // both the invariant-side parse and the render read the same
            // skeleton, and the render passes the parameter through.
            // Not a word: a helper-`fn` view read (`state_of(row) <= 3`).
            // The call reads ONE word — its parameter's argument — and the
            // view's skeleton renders over that word's own pre-state.
            let [view @ .., close] = rest else {
                return Err(unsupported.to_owned());
            };
            if !close.is(")") || view.is_empty() || !view[0].is("(") {
                return Err(unsupported.to_owned());
            }
            let arg = unparen(&view[1..]);
            if arg.len() != 1 || !arg[0].is_ident() {
                return Err(unsupported.to_owned());
            }
            let word = words
                .get(arg[0].text.as_str())
                .ok_or_else(|| unsupported.to_owned())?;
            let name = words
                .keys()
                .copied()
                .find(|k| *k == arg[0].text.as_str())
                .ok_or_else(|| unsupported.to_owned())?;
            // The view's own: the helper's return type vs the arg word's —
            // the view's body renders at the WORD's declared width, so the
            // parameter's shape rides along and nothing checks a mismatch
            // here (a wrong-typed call cannot compile in the model's own
            // checker).
            let tail = &rest[view.len() + 1..];
            let mask = match tail {
                [] => None,
                [and, mask @ ..] if and.is("&") => Some(word.literal(mask)?),
                _ => return Err(unsupported.to_owned()),
            };
            return Ok(Side::Word {
                name,
                word,
                mask,
                view: Some(view_entry),
            });
        }
        return Err(unsupported.to_owned());
    }
    Ok(Side::Literal {
        tokens: side.to_owned(),
    })
}

/// One invariant alternative: a one-word predicate (as before) or a
/// two-word relational comparison. The relation's words are stored in
/// canonical order (sorted by name), with the comparison already carried
/// over that order.
pub(super) enum Atomic<'a> {
    OneWord(Predicate<'a>),
    Relation(Relation<'a>),
}

pub(super) struct Relation<'a> {
    pub(super) words: [(&'a str, &'a Word<'a>); 2],
    pub(super) masks: [Option<u64>; 2],
    pub(super) comparison: Comparison,
}

impl Comparison {
    /// Negates one comparison for a per-part `!`: `Eq` ↔ `Ne`, and the
    /// strict/loose mirror (`Lt` ↔ `Ge`, `Le` ↔ `Gt`). Not the operand
    /// swap: a reordered relation never negates.
    fn negate(self) -> Self {
        match self {
            Comparison::Eq => Comparison::Ne,
            Comparison::Ne => Comparison::Eq,
            Comparison::Lt => Comparison::Ge,
            Comparison::Le => Comparison::Gt,
            Comparison::Gt => Comparison::Le,
            Comparison::Ge => Comparison::Lt,
        }
    }
}

fn parse_alternative<'a>(
    words: &'a Words<'a>,
    pure_fns: &'a PureFns,
    tokens: &[Token],
    unsupported: &str,
) -> Result<Atomic<'a>, String> {
    let tokens = unparen(tokens);
    if tokens.iter().any(|t| t.is("&&") || t.is("||")) {
        return Err("one alternative must be a single comparison: a nested `&&` or `||` does not lower inside a group".into());
    }
    let i = tokens
        .iter()
        .position(|t| matches!(t.text.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">="))
        .ok_or_else(|| unsupported.to_owned())?;
    let operation = tokens[i].text.as_str();
    let compare = |reversed: bool| match (operation, reversed) {
        ("==", _) => Comparison::Eq,
        ("!=", _) => Comparison::Ne,
        ("<", false) | (">", true) => Comparison::Lt,
        ("<=", false) | (">=", true) => Comparison::Le,
        (">", false) | ("<", true) => Comparison::Gt,
        (">=", false) | ("<=", true) => Comparison::Ge,
        _ => unreachable!("the position pass matched one of these operators"),
    };
    let lhs = parse_side(words, pure_fns, &tokens[..i], unsupported)?;
    let rhs = parse_side(words, pure_fns, &tokens[i + 1..], unsupported)?;
    match (lhs, rhs) {
        (
            Side::Word {
                word, mask, view, ..
            },
            Side::Literal { tokens: constant },
        ) => Ok(Atomic::OneWord(Predicate {
            word,
            mask,
            view,
            constant: word.literal(&constant)?,
            comparison: compare(false),
        })),
        (
            Side::Literal { tokens: constant },
            Side::Word {
                word, mask, view, ..
            },
        ) => Ok(Atomic::OneWord(Predicate {
            word,
            mask,
            view,
            constant: word.literal(&constant)?,
            comparison: compare(true),
        })),
        (
            Side::Word {
                name: n0,
                word: w0,
                mask: m0,
                view: v0,
            },
            Side::Word {
                name: n1,
                word: w1,
                mask: m1,
                view: v1,
            },
        ) if v0.is_none() && v1.is_none() => {
            // Canonical order is the sorted pair, so `x >= y` and `y <= x`
            // name one obligation shape. The comparison is the operator as
            // written over the parsed operands, flipped exactly once when
            // the canonical order swaps them — the constant-side reversed
            // logic does not apply to a word-vs-word relation, and a
            // double flip certifies false invariants.
            let flip_on_reorder = n1 < n0;
            let written = match (tokens[i].text.as_str(), flip_on_reorder) {
                ("==", _) => Comparison::Eq,
                ("!=", _) => Comparison::Ne,
                ("<", false) | (">", true) => Comparison::Lt,
                ("<=", false) | (">=", true) => Comparison::Le,
                (">", false) | ("<", true) => Comparison::Gt,
                (">=", false) | ("<=", true) => Comparison::Ge,
                _ => unreachable!("the position pass matched one of these operators"),
            };
            let (pair, masks) = if flip_on_reorder {
                ([(n1, w1), (n0, w0)], [m1, m0])
            } else {
                ([(n0, w0), (n1, w1)], [m0, m1])
            };
            Ok(Atomic::Relation(Relation {
                words: pair,
                masks,
                comparison: written,
            }))
        }
        // A residual word-vs-word comparison carries a helper view on one
        // side: the fragment's relations are the words' own states; the
        // view's cross-word refusal already stopped plain reads.
        (Side::Word { .. }, Side::Word { .. }) => Err(
            "a helper-call side must be accompanied by a literal side in this fragment".to_owned(),
        ),
        (Side::Literal { .. }, Side::Literal { .. }) => Err(unsupported.to_owned()),
    }
}

/// Groups an invariant's `||` alternatives. Two shapes are accepted,
/// uniformly: every alternative compares ONE word (optionally under a
/// helper view) with a literal, or every alternative compares the SAME
/// canonical pair of words (the define-fun reads the pair; the transition
/// is the model's joint statement writes).
pub(super) fn parse_group<'a>(
    words: &'a Words<'a>,
    pure_fns: &'a PureFns,
    tokens: &'a [Token],
) -> Result<Vec<Atomic<'a>>, String> {
    let alternatives = crate::sugar::split_top(tokens, "||");
    let disjoined = alternatives.len() > 1;
    let mut atoms = Vec::with_capacity(alternatives.len());
    for (j, alternative) in alternatives.iter().enumerate() {
        let one = parse_alternative(
            words,
            pure_fns,
            alternative,
            "expected a comparison between one atomic word (optionally masked) and a literal",
        )
        .map_err(|reason| match disjoined {
            true => format!("disjunct {}: {reason}", j + 1),
            false => reason,
        })?;
        atoms.push(one);
    }
    for atom in atoms.iter() {
        match (&atoms[0], atom) {
            (Atomic::OneWord(first_word), Atomic::OneWord(one)) => {
                if !std::ptr::eq(first_word.word, one.word) {
                    return Err(match disjoined {
                        true => "a disjunction must compare one word: its alternatives read different words"
                            .to_owned(),
                        false => "a disjunction must compare one word: its alternatives read different words".into(),
                    });
                }
            }
            (Atomic::Relation(first), Atomic::Relation(one)) => {
                if first.words[0].0 != one.words[0].0 || first.words[1].0 != one.words[1].0 {
                    return Err(match disjoined {
                        true => "a disjunction must compare one word pair: its alternatives read different words"
                            .to_owned(),
                        false => "a disjunction must compare one word pair: its alternatives read different words".into(),
                    });
                }
            }
            _ => {
                return Err(
                    "a disjunction must compare consistently: one word or one pair of words".into(),
                )
            }
        }
    }
    Ok(atoms)
}

/// `!(A && B && ...)`: one negated conjunction of word-vs-literal
/// comparisons and bare bool words, over up to a handful of distinct
/// words. The define-fun reads every distinct word in the group (x0..xn
/// in sorted order); the transition is the model's joint statements
/// touching any of them, and an entirely-inactive statement stutters.
const MIXED: &str =
    "expected a negated conjunction of word comparisons and bool words (`!(a == 0 && flag)` shape)";

/// One comparison atom of the conjunction: the word's name, its layout,
/// an optional mask, the comparison, its constant, and either none (the
/// bare word) or a pure-scalar `fn` view standing in for the word.
type MixedAtom<'a> = (
    &'a str,
    &'a Word<'a>,
    Option<u64>,
    Comparison,
    u64,
    Option<&'a (String, Vec<Token>)>,
);

struct Mixed<'a> {
    /// (name, word, mask, comparison, constant, view) per atom; a bool
    /// word's bare `word` form carries Comparison::Eq with constant 1 and
    /// a bare `!word` comparison::Eq with constant 0. The view reads a
    /// helper `fn` view (`state_of(row) <= 3`) rather than the word.
    atoms: Vec<MixedAtom<'a>>,
    /// the group's words in first-seen order: the define-fun's x0..xn.
    words_order: Vec<&'a str>,
    /// whether the group carried a leading `!`: mixed_obligation then
    /// renders the define-fun body as the or-of-negated-atoms.
    negation: bool,
}

fn parse_mixed<'a>(
    words: &'a Words<'a>,
    pure_fns: &'a PureFns,
    tokens: &[Token],
) -> Result<Mixed<'a>, String> {
    let strip = unparen(tokens);
    // The shape is `!(inner)` or `!inner`, or an inner conjunction without
    // a negation (the invariant is then a plain conjunction shape).
    let (negation, inner) = match strip.split_first() {
        Some((t, rest)) if t.is("!") => (true, unparen(rest)),
        _ => (false, strip),
    };
    let parts = crate::sugar::split_top(inner, "&&");
    if parts.len() > 4 {
        return Err(MIXED.to_owned());
    }
    let mut atoms = Vec::with_capacity(parts.len());
    let mut words_order: Vec<&'a str> = Vec::new();
    for part in &parts {
        let part = unparen(part);
        // A part may be a bare bool word (or its negation), a comparison
        // between one word (optionally masked) and a literal, or the same
        // shapes with the word replaced by a helper-`fn` view.
        let (negated, inner_part) = match part.split_first() {
            Some((t, rest)) if t.is("!") => (true, unparen(rest)),
            _ => (false, unparen(part)),
        };
        let i = inner_part
            .iter()
            .position(|t| matches!(t.text.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">="));
        if i.is_none() {
            // bare word part: bool dynamics
            let Some((t, mask_rest)) = inner_part.split_first() else {
                return Err(MIXED.to_owned());
            };
            if !mask_rest.is_empty() {
                return Err(MIXED.to_owned());
            }
            let word = words.get(t.text.as_str()).ok_or_else(|| MIXED.to_owned())?;
            if word.prim != "bool" {
                return Err(MIXED.to_owned());
            }
            let name = words
                .keys()
                .copied()
                .find(|key| *key == t.text.as_str())
                .ok_or_else(|| MIXED.to_owned())?;
            // A bare `flag` asserts `flag == 1`; a bare `!flag` asserts
            // `flag == 0` — the identity reading, never the inverse.
            let comparison = Comparison::Eq;
            let constant = if negated { 0u64 } else { 1u64 };
            if !words_order.contains(&name) {
                words_order.push(name);
            }
            atoms.push((name, word, None, comparison, constant, None));
            continue;
        }
        let i = i.unwrap();
        let operation = inner_part[i].text.as_str();
        let lhs = unparen(&inner_part[..i]);
        let rhs = unparen(&inner_part[i + 1..]);
        let reversed = !lhs.first().is_some_and(Token::is_ident);
        let (term, constant_side) = if reversed { (rhs, lhs) } else { (lhs, rhs) };
        let Some((name_t, mask_rest)) = term.split_first() else {
            return Err(MIXED.to_owned());
        };
        if !name_t.is_ident() {
            return Err(MIXED.to_owned());
        }
        let (read_name, word, mask, view) = match parse_side(words, pure_fns, term, MIXED)? {
            Side::Word {
                name,
                word,
                mask,
                view,
            } => (name, word, mask, view),
            Side::Literal { .. } => return Err(MIXED.to_owned()),
        };
        let _ = mask_rest;
        let _ = name_t;
        let constant = word.literal(constant_side)?;
        let comparison = match (operation, reversed) {
            ("==", _) => Comparison::Eq,
            ("!=", _) => Comparison::Ne,
            ("<", false) | (">", true) => Comparison::Lt,
            ("<=", false) | (">=", true) => Comparison::Le,
            (">", false) | ("<", true) => Comparison::Gt,
            (">=", false) | ("<=", true) => Comparison::Ge,
            _ => return Err(MIXED.to_owned()),
        };
        let comparison = if negated {
            comparison.negate()
        } else {
            comparison
        };
        if !words_order.contains(&read_name) {
            words_order.push(read_name);
        }
        atoms.push((read_name, word, mask, comparison, constant, view));
    }
    // The group's define-fun body: the conjunction un-negated, or the
    // disjunction of each atom's negation when the group carried a `!`.
    Ok(Mixed {
        atoms,
        words_order,
        negation,
    })
}

fn mixed_obligation<'a>(
    mixed: &Mixed<'a>,
    joints: &[Joint<'a>],
    negation: bool,
    suffix: &str,
) -> Result<Obligation, String> {
    let names: Vec<&str> = mixed.words_order.clone();
    let by_name: BTreeMap<&str, &'a Word<'a>> = names
        .iter()
        .copied()
        .map(|name| (name, mixed.atoms.iter().find(|a| a.0 == name).unwrap().1))
        .collect();
    // The group's state width: the non-bool words' common width (bool
    // words render as 0/1 at that width — their image is width-agnostic),
    // so a numeric row and a bool marker can share one mixed invariant.
    let ints = names
        .iter()
        .filter(|name| by_name[*name].prim != "bool")
        .map(|name| by_name[*name].bits)
        .collect::<Vec<_>>();
    if ints.iter().any(|b| *b != ints[0]) {
        return Err(MIXED.to_owned());
    }
    let bits = ints.first().copied().unwrap_or(8);
    let literal = |v: u64| format!("(_ bv{v} {bits})");
    let var = |i: usize| format!("x{i}");
    let yvar = |i: usize| format!("y{i}");
    let atom_term = |a: &MixedAtom<'a>, v: &str| -> Result<String, String> {
        let name = a.0;
        let base = match a.5 {
            Some(view) => view_smt(view, v, bits)?,
            None => v.to_owned(),
        };
        let masked = a.2.map_or_else(
            || base.clone(),
            |m| format!("(bvand {base} {})", literal(m)),
        );
        let cmp = match (a.3, by_name[name].prim.starts_with('i')) {
            (Comparison::Eq, _) => "=",
            (Comparison::Ne, _) => "distinct",
            (Comparison::Lt, true) => "bvslt",
            (Comparison::Lt, false) => "bvult",
            (Comparison::Le, true) => "bvsle",
            (Comparison::Le, false) => "bvule",
            (Comparison::Gt, true) => "bvsgt",
            (Comparison::Gt, false) => "bvugt",
            (Comparison::Ge, true) => "bvsge",
            (Comparison::Ge, false) => "bvuge",
        };
        Ok(format!("({cmp} {masked} {})", literal(a.4)))
    };
    let body = if negation {
        format!(
            "(or {})",
            mixed
                .atoms
                .iter()
                .map(|a| {
                    let index = names.iter().position(|n| *n == a.0).unwrap();
                    atom_term(a, &var(index)).map(|each| format!("(not {each})"))
                })
                .collect::<Result<Vec<String>, String>>()?
                .join(" ")
        )
    } else {
        format!(
            "(and {})",
            mixed
                .atoms
                .iter()
                .map(|a| {
                    let index = names.iter().position(|n| *n == a.0).unwrap();
                    atom_term(a, &var(index))
                })
                .collect::<Result<Vec<String>, String>>()?
                .join(" ")
        )
    };
    // The body's vars: rebuild the conjunction over the group's vars.
    let body = if negation {
        format!("(or {})", body)
    } else {
        format!("(and {})", body)
    };
    let params = names
        .iter()
        .enumerate()
        .map(|(i, _)| format!("(x{i} (_ BitVec {bits}))"))
        .collect::<Vec<_>>()
        .join(" ");
    let definition = format!("(define-fun {} ({params}) Bool {body})", suffix);
    let common = names
        .iter()
        .enumerate()
        .map(|(i, _)| {
            format!(
                "(declare-const x{i} (_ BitVec {bits}))\n(declare-const y{i} (_ BitVec {bits}))"
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let initial = names
        .iter()
        .enumerate()
        .map(|(i, name)| format!("(= x{i} {})", literal(by_name[name].init)))
        .collect::<Vec<_>>()
        .join(" ");
    let mut obligations = BTreeSet::new();
    let stutter = names
        .iter()
        .enumerate()
        .map(|(i, _)| format!("(= {} {})", yvar(i), var(i)))
        .collect::<Vec<_>>()
        .join(" ");
    let stutter = format!("(and {stutter})");
    obligations.insert(stutter.clone());
    for joint in joints {
        if !joint.keys().any(|name| names.contains(name)) {
            continue;
        }
        in_step(joint)?;
        let mut parts = Vec::with_capacity(names.len());
        for (i, name) in names.iter().enumerate() {
            let term = joint
                .get(name)
                .map(|u| update_term(u, &var(i), &literal))
                .transpose()?;
            match term {
                Some(term) => parts.push(format!("(= {} {})", yvar(i), term)),
                None => parts.push(format!("(= {} {})", yvar(i), var(i))),
            }
        }
        obligations.insert(format!("(and {})", parts.join(" ")));
    }
    let mut transition = String::new();
    for o in &obligations {
        if !transition.is_empty() {
            transition.push(' ');
        }
        transition.push_str(o);
    }
    let transition = format!("(or {transition})");
    let inv_cur = format!(
        "({} {})",
        suffix,
        names
            .iter()
            .enumerate()
            .map(|(i, _)| var(i))
            .collect::<Vec<_>>()
            .join(" ")
    );
    let inv_next = format!(
        "({} {})",
        suffix,
        names
            .iter()
            .enumerate()
            .map(|(i, _)| yvar(i))
            .collect::<Vec<_>>()
            .join(" ")
    );
    Ok(Obligation {
        key: format!("mixed\u{1}{}", names.join("\u{1}")),
        declarations: format!("{definition}\n{common}"),
        definition,
        common,
        initial: format!("(and {initial})"),
        transition,
        inv_cur,
        inv_next,
    })
}

fn query_named<'a>(
    words: &'a Words<'a>,
    pure_fns: &'a PureFns,
    joints: &[Joint<'a>],
    tokens: &[Token],
    suffix: &str,
) -> Result<Obligation, String> {
    let single = parse_group(words, pure_fns, tokens);
    let mixed_atoms = match &single {
        Err(_) => parse_mixed(words, pure_fns, tokens).ok(),
        Ok(_) => None,
    };
    if let Some(mixed) = mixed_atoms {
        return mixed_obligation(&mixed, joints, mixed.negation, suffix);
    }
    let atoms = single?;
    // Shared session key: one word for the single-word shape, the sorted
    // pair for the relational one (obligations over the same words share
    // one solver session).
    let key = match &atoms[0] {
        Atomic::OneWord(first) => words
            .iter()
            .find_map(|(key, value)| std::ptr::eq(value, first.word).then(|| (*key).to_owned()))
            .ok_or_else(|| "unknown word".to_owned())?,
        Atomic::Relation(first) => format!("{}\u{1}{}", first.words[0].0, first.words[1].0),
    };
    let name = suffix.to_owned();
    match &atoms[0] {
        Atomic::OneWord(_) => {
            let parsed = atoms
                .into_iter()
                .map(|atom| match atom {
                    Atomic::OneWord(one) => one,
                    _ => unreachable!("parse_group keeps the group uniform"),
                })
                .collect::<Vec<_>>();
            // Every alternative reads the same word; `parse_group` enforces it.
            let word = parsed[0].word;
            let bits = word.bits;
            let literal = |value: u64| format!("(_ bv{value} {bits})");
            let atom = |p: &Predicate| -> Result<String, String> {
                let base = match p.view {
                    Some(view) => view_smt(view, "x", bits)?,
                    None => "x".to_owned(),
                };
                let a = p.mask.map_or_else(
                    || base.clone(),
                    |mask| format!("(bvand {base} {})", literal(mask)),
                );
                let b = literal(p.constant);
                let compare = match (p.comparison, word.prim.starts_with('i')) {
                    (Comparison::Eq, _) => "=",
                    (Comparison::Ne, _) => "distinct",
                    (Comparison::Lt, true) => "bvslt",
                    (Comparison::Lt, false) => "bvult",
                    (Comparison::Le, true) => "bvsle",
                    (Comparison::Le, false) => "bvule",
                    (Comparison::Gt, true) => "bvsgt",
                    (Comparison::Gt, false) => "bvugt",
                    (Comparison::Ge, true) => "bvsge",
                    (Comparison::Ge, false) => "bvuge",
                };
                Ok(format!("({compare} {a} {b})"))
            };
            let compare = match parsed.as_slice() {
                [one] => atom(one)?,
                many => many
                    .iter()
                    .map(atom)
                    .collect::<Result<Vec<_>, String>>()?
                    .join(" "),
            };
            let mut writes = BTreeSet::new();
            for update in &word.writes {
                let term = update_term(update, "x", &literal)?;
                writes.insert(format!("(= y {term})"));
            }
            let writes = writes.into_iter().collect::<Vec<_>>().join(" ");
            // A multi-alternative definition writes an SMT or; the single
            // one is the comparison itself, whose shape existing sinks
            // read as before.
            let body = match parsed.len() {
                1 => compare,
                _ => format!("(or {compare})"),
            };
            let definition = format!("(define-fun {name} ((x (_ BitVec {bits}))) Bool {body})");
            let common =
                format!("(declare-const x (_ BitVec {bits}))\n(declare-const y (_ BitVec {bits}))");
            Ok(Obligation {
                key,
                declarations: format!("{definition}\n{common}"),
                definition,
                common,
                initial: format!("(= x {})", literal(word.init)),
                transition: format!("(or (= y x) {writes})"),
                inv_cur: format!("({name} x)"),
                inv_next: format!("({name} y)"),
            })
        }
        Atomic::Relation(first) => {
            let [(w0name, w0), (w1name, w1)] = first.words;
            if w0.bits != w1.bits || w0.prim != w1.prim {
                return Err(format!(
                    "a relational comparison must read two words of one type and width (`{w0name}` is `{}`, `{w1name}` is `{}`)",
                    w0.prim, w1.prim
                ));
            }
            let bits = w0.bits;
            let var = |i: usize| format!("x{i}");
            let yvar = |i: usize| format!("y{i}");
            let literal = |value: u64| format!("(_ bv{value} {bits})");
            let signed = w0.prim.starts_with('i');
            let side = |i: usize, mask: Option<u64>| {
                mask.map_or_else(
                    || var(i),
                    |mask| format!("(bvand {} {})", var(i), literal(mask)),
                )
            };
            let atom = |p: &Relation| {
                let a = side(0, p.masks[0]);
                let b = side(1, p.masks[1]);
                let compare = match (p.comparison, signed) {
                    (Comparison::Eq, _) => "=",
                    (Comparison::Ne, _) => "distinct",
                    (Comparison::Lt, true) => "bvslt",
                    (Comparison::Lt, false) => "bvult",
                    (Comparison::Le, true) => "bvsle",
                    (Comparison::Le, false) => "bvule",
                    (Comparison::Gt, true) => "bvsgt",
                    (Comparison::Gt, false) => "bvugt",
                    (Comparison::Ge, true) => "bvsge",
                    (Comparison::Ge, false) => "bvuge",
                };
                format!("({compare} {a} {b})")
            };
            let compare = match atoms.as_slice() {
                [one] => match one {
                    Atomic::Relation(p) => atom(p),
                    _ => unreachable!("parse_group keeps the group uniform"),
                },
                many => many
                    .iter()
                    .map(|alt| match alt {
                        Atomic::Relation(p) => atom(p),
                        _ => unreachable!("parse_group keeps the group uniform"),
                    })
                    .collect::<Vec<_>>()
                    .join(" "),
            };
            // A multi-alternative definition writes an SMT or; the single
            // one is the comparison itself.
            let body = match atoms.len() {
                1 => compare,
                _ => format!("(or {compare})"),
            };
            let params = format!("(x0 (_ BitVec {bits})) (x1 (_ BitVec {bits}))");
            let definition = format!("(define-fun {name} ({params}) Bool {body})");
            let common = format!(
                "(declare-const x0 (_ BitVec {bits}))\n(declare-const y0 (_ BitVec {bits}))\n\
                 (declare-const x1 (_ BitVec {bits}))\n(declare-const y1 (_ BitVec {bits}))"
            );
            let initial = format!(
                "(and (= x0 {}) (= x1 {}))",
                literal(w0.init),
                literal(w1.init)
            );
            // The transition lifts the model's joint statement writes. Each
            // recorded joint applies to the words it names exactly as
            // written, in one atomic step; every other joint word stutters.
            // A step that writes none of the pair is the plain stutter.
            let stutter = "(and (= y0 x0) (= y1 x1))".to_owned();
            let mut obligations = BTreeSet::new();
            for joint in joints {
                if !joint.contains_key(w0name) && !joint.contains_key(w1name) {
                    continue;
                }
                in_step(joint)?;
                let mut parts = Vec::with_capacity(2);
                for (i, name) in [(0usize, w0name), (1usize, w1name)] {
                    let term = joint
                        .get(name)
                        .map(|update| update_term(update, &var(i), &literal))
                        .transpose()?;
                    match term {
                        Some(term) => parts.push(format!("(= {} {})", yvar(i), term)),
                        // The joint does not write this word of the pair.
                        None => parts.push(format!("(= {} {})", yvar(i), var(i))),
                    }
                }
                obligations.insert(format!("(and {})", parts.join(" ")));
            }
            obligations.insert(stutter.clone());
            let mut transition = String::new();
            for part in &obligations {
                if !transition.is_empty() {
                    transition.push(' ');
                }
                transition.push_str(part);
            }
            let transition = format!("(or {transition})");
            Ok(Obligation {
                key,
                declarations: format!("{definition}\n{common}"),
                definition,
                common,
                initial,
                transition,
                inv_cur: format!("({name} x0 x1)"),
                inv_next: format!("({name} y0 y1)"),
            })
        }
    }
}

/// A proof about two words needs each step as the words' present values.
fn in_step(joint: &Joint<'_>) -> Result<(), String> {
    match joint.iter().find(|(_, u)| matches!(u, Update::Expr { current: false, .. })) {
        Some((word, _)) => Err(format!(
            "`{word}` is stored from a read that another write may have overtaken, so its step beside another word is unknown"
        )),
        None => Ok(()),
    }
}

/// One recorded update, rendered as the SMT function of one state variable.
fn update_term(
    update: &Update,
    from: &str,
    literal: &dyn Fn(u64) -> String,
) -> Result<String, String> {
    match update {
        Update::Set(value) => Ok(literal(*value)),
        Update::Fetch(kind, value) => {
            let f = match kind {
                FetchOp::Add => "bvadd",
                FetchOp::Sub => "bvsub",
                FetchOp::And => "bvand",
                FetchOp::Or => "bvor",
                FetchOp::Xor => "bvxor",
            };
            Ok(format!("({f} {from} {})", literal(*value)))
        }
        Update::Cas(old, new) => Ok(format!(
            "(ite (= {from} {}) {} {from})",
            literal(*old),
            literal(*new)
        )),
        Update::Expr { term, .. } => pure_smt(term, from, literal),
    }
}

/// The SMT term for a rendered operand tree, `Self_` read as `from`, and
/// every numeral at the written word's own width.
fn pure_smt(t: &PureTerm, from: &str, literal: &dyn Fn(u64) -> String) -> Result<String, String> {
    match t {
        PureTerm::Self_ => Ok(from.to_owned()),
        PureTerm::Num(v) => Ok(literal(*v)),
        PureTerm::Rf(op, a, b) => {
            let fop = match op {
                Bop::Add => "bvadd",
                Bop::Sub => "bvsub",
                Bop::Mul => "bvmul",
                Bop::Div => "bvudiv",
                Bop::Rem => "bvurem",
            };
            Ok(format!(
                "({fop} {} {})",
                pure_smt(a, from, literal)?,
                pure_smt(b, from, literal)?
            ))
        }
    }
}

/// A helper view rendered over one word's own pre-state: the view's
/// skeleton names only the parameter (the collector validated the shape),
/// so the parameter reads render as `Self_`, whose SMT is the compared
/// word's own term. Invariant atoms compare the rendered call — the same
/// shape the store rhs renders.
fn view_smt(view: &(String, Vec<Token>), from: &str, bits: u32) -> Result<String, String> {
    let term = view_term(view, bits)?;
    pure_smt(&term, from, &|v: u64| format!("(_ bv{v} {bits})"))
}

/// A helper's body over its parameter, which renders as `Self_`.
fn view_term((param, body): &(String, Vec<Token>), bits: u32) -> Result<PureTerm, String> {
    let read = std::cell::RefCell::new(None);
    let (locals, pure_fns) = (Locals::new(), PureFns::new());
    pure_tokens(
        body,
        &Resolve {
            own: Some(param),
            bits,
            locals: &locals,
            pure_fns: &pure_fns,
            read: &read,
        },
        0,
    )
}

/// What each token in a rendered operand names: a numeral, a tracked local,
/// or the name whose present value the expression reads directly.
struct Resolve<'v> {
    own: Option<&'v str>,
    bits: u32,
    locals: &'v Locals,
    pure_fns: &'v PureFns,
    /// The one read the whole operand depends on. Two reads of a word can
    /// return different values, which no function of one value can express.
    read: &'v std::cell::RefCell<Option<(String, usize)>>,
}

impl Resolve<'_> {
    fn depend(&self, read: &(String, usize)) -> Result<(), String> {
        let mut known = self.read.borrow_mut();
        if known.as_ref().is_some_and(|k| k != read) {
            return Err("two reads in one operand".to_owned());
        }
        *known = Some(read.clone());
        Ok(())
    }
}

/// The widest rendered nesting: an expression-local chain's own levels
/// (each `+ *` segment descends one) plus the helper call's argument and
/// the helper body's fresh tree. The accepted shapes never nest deeper
/// than a two-level chain through one named view.
const MAX_PURE_DEPTH: u8 = 12;

/// The recursive operand render: literals, ident reads (the written word,
/// a tracked local, the view's parameter), helper calls (`f ( arg )`), and
/// flat `- + * / %` arithmetic grouped by Rust's own precedences.
fn pure_tokens(tokens: &[Token], resolve: &Resolve<'_>, depth: u8) -> Result<PureTerm, String> {
    if depth > MAX_PURE_DEPTH {
        return Err("unsupported expression depth".to_owned());
    }
    let tokens = unparen(tokens);
    if let [only] = tokens {
        return pure_atom(only, resolve);
    }
    // The rightmost operator of the loosest level splits last, as Rust groups.
    for level in [&["+", "-"][..], &["*", "/", "%"][..]] {
        let mut open = 0i32;
        let mut split = None;
        for (at, t) in tokens
            .iter()
            .enumerate()
            .filter(|(_, t)| t.kind == Kind::Punct)
        {
            open += i32::from(t.is("(")) - i32::from(t.is(")"));
            if open == 0 && level.contains(&t.text.as_str()) {
                split = Some(at);
            }
        }
        let Some(at) = split else { continue };
        let bop = match tokens[at].text.as_str() {
            "+" => Bop::Add,
            "-" => Bop::Sub,
            "*" => Bop::Mul,
            "/" => Bop::Div,
            _ => Bop::Rem,
        };
        let left = pure_tokens(&tokens[..at], resolve, depth + 1)?;
        let right = pure_tokens(&tokens[at + 1..], resolve, depth + 1)?;
        if matches!(bop, Bop::Div | Bop::Rem) && !matches!(right, PureTerm::Num(n) if n != 0) {
            return Err("a divisor that may be zero".to_owned());
        }
        return Ok(PureTerm::Rf(bop, Box::new(left), Box::new(right)));
    }
    if tokens.len() >= 3
        && tokens[0].is_ident()
        && tokens[1].is("(")
        && tokens[tokens.len() - 1].is(")")
    {
        if let Some(view) = resolve.pure_fns.get(tokens[0].text.as_str()) {
            let arg = pure_tokens(unparen(&tokens[2..tokens.len() - 1]), resolve, depth + 1)?;
            return Ok(substitute(&view_term(view, resolve.bits)?, &arg));
        }
    }
    Err("unsupported expression".to_owned())
}

fn pure_atom(token: &Token, resolve: &Resolve<'_>) -> Result<PureTerm, String> {
    if token.kind == crate::lexer::Kind::Ident {
        let text = token.text.as_str();
        return match resolve.locals.get(text) {
            Some(Some(Snapshot { read, term })) => {
                read.as_ref().map_or(Ok(()), |read| resolve.depend(read))?;
                Ok(term.clone())
            }
            None if resolve.own == Some(text) => {
                resolve.depend(&(text.to_owned(), 0))?;
                Ok(PureTerm::Self_)
            }
            _ => Err(format!(
                "`{text}` names state the written word's pure function cannot read"
            )),
        };
    }
    if token.kind == crate::lexer::Kind::Literal {
        let magnitude = u128::from(
            super::scalar::magnitude("u64", token)
                .ok_or_else(|| "unsupported numeral".to_owned())?,
        );
        if magnitude >= 1u128 << resolve.bits {
            return Err("numeral out of the written word's range".to_owned());
        }
        return Ok(PureTerm::Num(magnitude as u64));
    }
    Err("unsupported expression atom".to_owned())
}

fn fits(term: &PureTerm, bits: u32) -> bool {
    match term {
        PureTerm::Self_ => true,
        PureTerm::Num(n) => bits >= u64::BITS || *n < 1 << bits,
        PureTerm::Rf(_, a, b) => fits(a, bits) && fits(b, bits),
    }
}

/// Substitutes the argument's term for the view's own parameter read: the
/// view's body names the parameter as `Self_`, so every `Self_` leaf in
/// the rendered body reads the argument (the tree walk covers the flat
/// `Rf` shapes the accepted bodies render).
fn substitute(term: &PureTerm, arg: &PureTerm) -> PureTerm {
    match term {
        PureTerm::Self_ => arg.clone(),
        PureTerm::Num(v) => PureTerm::Num(*v),
        PureTerm::Rf(op, a, b) => PureTerm::Rf(
            *op,
            Box::new(substitute(a, arg)),
            Box::new(substitute(b, arg)),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::Severity;
    use crate::{lexer, parser};

    fn parse(src: &str) -> Program {
        parser::parse(lexer::lex(src).unwrap()).unwrap()
    }

    /// Each body once let a local stand for a value it no longer held, or a
    /// word for a value another write had replaced.
    #[test]
    fn a_local_stands_only_for_the_value_it_holds() {
        let accepted = |body: &str, claim: &str, rest: &str| {
            let program = parse(&format!(
                "shared m: Mutex<u8> = Mutex::new(0); shared x: u8 = 1; shared y: u8 = 0; aux n: u8 = 0;
                 fn same(w: u8) -> u8 {{ w }} fn next(w: u8) -> u8 {{ w + 1 }}
                 proc a {{ lock g = m {{ {body} }} }} {rest} invariant claim: {claim};"
            ));
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
            findings.iter().all(|f| f.severity == Severity::Pass)
        };
        for body in [
            "let mut v: u8 = load y; v = load x; store y = same(v);",
            "let mut v: u8 = load y; if v < 1 { v = load x; } store y = same(v);",
            "let mut v: u8 = load y; loop { store y = same(v); v = load x; }",
            "let mut v: u8 = load y; while v < 1 { v = load x; } store y = same(v);",
            "let mut v: u8 = load y; { v = load x; } store y = same(v);",
            "let v: u8 = load y; let w: u8 = load x; match w { v => { store y = same(v); } }",
            "let v: u8 = load y; for v in 1..3u8 { store y = same(v); }",
            "let v: u8 = load y; let w: u8 = v; let v: u8 = load x; let w: u8 = v; store y = same(w);",
            "let v: u8 = load y; let w: u8 = load x; store y = v + w;",
        ] {
            assert!(!accepted(body, "y == 0", ""), "{body}");
        }
        assert!(accepted(
            "let mut v: u8 = load x; v = load y; store y = same(v);",
            "y == 0",
            ""
        ));
        assert!(accepted(
            "let v: u8 = load y; let w: u8 = v; let v: u8 = load x; store y = same(w);",
            "y == 0",
            ""
        ));
        let raise = "let v: u8 = load y; store y = same(v);";
        assert!(accepted(raise, "y <= x", ""));
        assert!(!accepted(
            raise,
            "y != x",
            "proc b { store y = 3; store x = 0; }"
        ));
        assert!(!accepted(
            "let v: u8 = load y; store y = 2; store x = 0; store y = same(v);",
            "y != x",
            ""
        ));
        assert!(!accepted("aux { n += 1; n += 1; }", "n != 2", ""));
        assert!(!accepted(
            "let v: u8 = load y; store y = 14 / 7 % 4;",
            "y != 2",
            ""
        ));
    }

    #[test]
    fn refuses_unsupported_models_and_partial_token_matches() {
        for src in [
            "shared x: u8 = 0; proc p { fetch x += 1; }",
            "shared x: u8 = 0; proc p { fetch x += 1; } invariant bad: xx >= 0;",
            "shared x: u8 = 0; invariant bad: x >= 0 && false;",
            "shared x: u8 = 0; assumed invariant assumed_ok: x >= 0;",
            "shared x: u8 = 0; guarantees wrong: false; invariant bad: x >= 0;",
            "shared x: u8 = 0; requires assumption: true; invariant bad: x >= 0;",
            "shared x: u8 = 256; invariant bad: x >= 0;",
            "shared x: i8 = 0x80i8; invariant bad: x < 0;",
            "shared x: i8 = -129; invariant bad: x < 0;",
            "shared x: u8 = 0; invariant bad: x >= -1;",
            "shared x: u8 = 0; invariant bad: x >= 0i8;",
            "#[model(havoc)] shared x: u8 = 0; invariant bad: x >= 0;",
            "shared x: usize = 0; invariant bad: x >= 0;",
            "shared x: u8 = 0; proc p { fetch x += 2; store x = f(); } invariant bad: x >= 0;",
            "shared x: u8 = 0; proc p { let v = load x; store x = v; } invariant bad: x >= 0;",
            "shared x: u8 = 0; proc p { loop { f(); } } invariant bad: x >= 0;",
        ] {
            let program = parse(src);
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
            assert!(!findings.is_empty());
            for finding in findings {
                assert_eq!(finding.severity, Severity::Error, "{src}");
                assert!(
                    !finding.message.contains("z3"),
                    "{src}: {}",
                    finding.message
                );
            }
        }
    }

    #[test]
    fn lowers_actual_predicate_and_all_writers_without_a_solver() {
        let program = parse(
            "
            shared x: i8 = -128;
            shared xx: u8 = 0;
            proc p {
                let mut old = load x;
                loop {
                    old = fetch x += 1;
                    fetch xx += 7;
                    let prev = swap x = -2;
                    cas_weak x: 3 => 4;
                    store x = 5;
                }
            }
            invariant mask: (x & 0x7f) < 12;
        ",
        );
        let lowering = lower_program(&program).unwrap();
        let words = &lowering.words;
        let joints: &[Joint<'_>] = &lowering.joints;
        let goal = query_named(
            words,
            &lowering.pure_fns,
            joints,
            &program.invariants[0].expr,
            "inv",
        )
        .unwrap();
        assert!(goal
            .declarations
            .contains("(bvslt (bvand x (_ bv127 8)) (_ bv12 8))"));
        assert_eq!(goal.initial, "(= x (_ bv128 8))");
        for expected in [
            "(= y x)",
            "(= y (bvadd x (_ bv1 8)))",
            "(= y (_ bv254 8))",
            "(= y (ite (= x (_ bv3 8)) (_ bv4 8) x))",
            "(= y (_ bv5 8))",
        ] {
            assert!(goal.transition.contains(expected), "{}", goal.transition);
        }
        assert!(!goal.transition.contains("bv7 "));
    }

    #[test]
    fn z3_checks_initial_state_closure_and_fixed_width_arithmetic() {
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        for (ty, init, body, predicate, expected) in [
            ("u8", "0", "fetch x += 1;", "x > 7", "initial state"),
            ("u8", "0", "fetch x += 1;", "x == 0", "induction step"),
            ("u8", "0", "fetch x += 1;", "(x) <= (1)", "induction step"),
            ("i8", "127", "fetch x += 1;", "x >= 0", "induction step"),
            ("u8", "255", "fetch x += 1;", "x != 0", "induction step"),
            ("u8", "0", "fetch x -= 1;", "x <= 1", "induction step"),
            (
                "u8",
                "0",
                "fetch x += 2; store x = 1;",
                "x & 1 == 0",
                "induction step",
            ),
            ("u8", "0", "swap x = 1;", "x == 0", "induction step"),
            ("u8", "0", "cas x: 0 => 1;", "x == 0", "induction step"),
            (
                "u8",
                "0",
                "cas_weak x: 1 => 2;",
                "x == 0",
                "proved inductive",
            ),
            (
                "u64",
                "18446744073709551615",
                "",
                "0 < x",
                "proved inductive",
            ),
            (
                "i8",
                "-128i8",
                "store x = -1;",
                "-1 >= x",
                "proved inductive",
            ),
            (
                "u32",
                "0",
                "fetch x += 2; fetch x -= 4;",
                "(x & 1) == 0",
                "proved inductive",
            ),
            (
                "u16",
                "2",
                "fetch x |= 4; fetch x &= 0xff; fetch x ^= 6;",
                "x & 1 == 0",
                "proved inductive",
            ),
        ] {
            let src = format!("shared x: {ty} = {init}; proc p[i in 0..2] {{ {body} }} invariant test: {predicate};");
            let program = parse(&src);
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
            assert_eq!(findings.len(), 1);
            let severity = if expected == "proved inductive" {
                Severity::Pass
            } else {
                Severity::Error
            };
            assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
            assert!(
                findings[0].message.contains(expected),
                "{src}: {findings:?}"
            );
        }
    }

    #[test]
    fn a_disjunction_of_same_word_comparisons_is_one_predicate() {
        let src = "shared x: u8 = 0; proc p { fetch x += 1; } invariant ok: x == 255 || x < 255;";
        let program = parse(src);
        let lowering = lower_program(&program).unwrap();
        let words = &lowering.words;
        let joints: &[Joint<'_>] = &lowering.joints;
        let goal = query_named(
            words,
            &lowering.pure_fns,
            joints,
            &program.invariants[0].expr,
            "inv",
        )
        .unwrap();
        assert!(
            goal.declarations
                .contains("(define-fun inv ((x (_ BitVec 8))) Bool (or (= x (_ bv255 8)) (bvult x (_ bv255 8))))"),
            "{}",
            goal.declarations
        );
        let refused =
            "shared x: u8 = 0; shared y: u8 = 0; proc p { } invariant bad: x == 0 || y == 0;";
        let program = parse(refused);
        let lowering = lower_program(&program).unwrap();
        let words = &lowering.words;
        let joints: &[Joint<'_>] = &lowering.joints;
        let reason = match query_named(
            words,
            &lowering.pure_fns,
            joints,
            &program.invariants[0].expr,
            "inv",
        ) {
            Err(reason) => reason,
            Ok(_) => panic!("a disjunction over two words must be refused"),
        };
        assert!(
            reason.contains("a disjunction must compare one word"),
            "{reason}"
        );
    }

    #[test]
    fn a_disjunction_is_proved_as_an_invariant_by_z3() {
        let src = "
            shared x: u8 = 0;
            proc p { loop { fetch x += 1; } }
            invariant wrap_or_below: x == 255 || x < 255;
        ";
        let program = parse(src);
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].severity, Severity::Pass, "{findings:?}");
    }

    #[test]
    fn a_ghost_word_lowers_as_an_ordinary_word() {
        let src = "
            shared present: u8 = 0;
            aux rows_born: u64 = 0;
            proc p {
                let won = cas present: 0 => 1;
                if won.is_ok() {
                    aux { rows_born += 1; }
                }
            }
            invariant counted: rows_born <= 2;
        ";
        let program = parse(src);
        let lowering = lower_program(&program).unwrap();
        let words = &lowering.words;
        let joints: &[Joint<'_>] = &lowering.joints;
        let goal = query_named(
            words,
            &lowering.pure_fns,
            joints,
            &program.invariants[0].expr,
            "inv",
        )
        .unwrap();
        assert_eq!(goal.initial, "(= x (_ bv0 64))");
        assert!(
            goal.transition
                .contains("(or (= y x) (= y (bvadd x (_ bv1 64))))"),
            "{}",
            goal.transition
        );
    }

    #[test]
    fn an_inductive_ghost_law_is_proved_and_a_free_counter_refuted() {
        // `|=` only ever sets bits: the mask law survives every finite run.
        let src = "
            aux flags: u8 = 3;
            proc p { aux { flags |= 3; } }
            invariant low_bit_free: (flags & 3) == 3;
        ";
        // A ghost counter with a free `+=` increments past any fixed bound:
        // refuted exactly the way a shared word's counter would be.
        let refuted = "
            aux requests: u64 = 0;
            proc p { aux { requests += 1; } }
            invariant bounded: requests <= 3;
        ";
        for (src, expected) in [(&src, "proved inductive"), (&refuted, "induction step")] {
            let program = parse(src);
            if !crate::formal::live_z3() {
                eprintln!("z3 unavailable, skipping live solver cases");
                return;
            }
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
            assert_eq!(findings.len(), 1, "{findings:?}");
            let severity = if expected == "proved inductive" {
                Severity::Pass
            } else {
                Severity::Error
            };
            assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
            assert!(
                findings[0].message.contains(expected),
                "{src}: {findings:?}"
            );
        }
    }

    #[test]
    fn a_mutex_region_model_lowers_and_proves() {
        // The lock's `use` and the Mutex word are region bookkeeping: the
        // invariant over a shared word proves through the region's ops.
        let src = "
            use std::sync::Mutex;
            shared x: u8 = 0;
            shared g: Mutex<()> = ();
            proc p {
                lock k = g {
                    fetch x += 2; fetch x += 2;
                }
            }
            invariant even: (x & 1) == 0;
        ";
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let program = parse(src);
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].severity, Severity::Pass, "{findings:?}");
    }

    #[test]
    fn a_mixed_conjunction_lowers_and_reports_the_fold() {
        // The group shape: `!(row == 1 && marker)` lowers; z3 carries the
        // mixed define-fun, but the folded update set admits both of the
        // model's conditional writes unconditionally, so the verdict reports
        // the over-approximation rather than the explorer's reach. This is
        // the engine's honest mixed-tier behavior.
        let src = "shared row: u64 = 0; shared marker: bool = false; proc p { cas row: 0 => 2; } invariant ok: !(row == 1 && marker);";
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let program = parse(src);
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].severity, Severity::Pass, "{findings:?}");
        assert!(
            findings[0].message.contains("proved inductive"),
            "{findings:?}"
        );
    }

    #[test]
    fn dbg_mixed_render() {
        let src = "shared a: bool = false; proc p { } invariant ok: !a;";
        let program = parse(src);
        let lowering = lower_program(&program).unwrap();
        let cap = query_named(
            &lowering.words,
            &lowering.pure_fns,
            &lowering.joints,
            &program.invariants[0].expr,
            "inv",
        )
        .unwrap();
        eprintln!(
            "DBGDEF {} ||| {} ||| {} ||| {} ||| {}",
            cap.declarations, cap.initial, cap.transition, cap.inv_cur, cap.inv_next
        );
    }

    #[test]
    fn a_relation_pair_spells_agree() {
        // The four spellings of one pair truth: the two true spellings
        // prove, the two spellings of the FALSE claim fail (the F1
        // regression certified a false invariant in the reversed
        // spelling). The write keeps the true claim's induction: `bb |= 1`
        // never lets the pair leave aa <= bb. Hold claim: `aa <= bb` /
        // `bb >= aa` with boot (0, 1). False claim: `aa >= bb` /
        // `bb <= aa` — true at boot but broken after the joint write.
        for (src, expect_pass) in [
            ("shared aa: u8 = 0; shared bb: u8 = 1; proc p { fetch bb |= 1; } invariant good: aa <= bb;", true),
            ("shared aa: u8 = 0; shared bb: u8 = 1; proc p { fetch bb |= 1; } invariant good: bb >= aa;", true),
            ("shared aa: u8 = 0; shared bb: u8 = 0; proc p { fetch bb |= 1; } invariant bad: aa >= bb;", false),
            ("shared aa: u8 = 0; shared bb: u8 = 0; proc p { fetch bb |= 1; } invariant bad: bb <= aa;", false),
        ] {
            if !crate::formal::live_z3() {
                eprintln!("z3 unavailable, skipping live solver cases");
                return;
            }
            let program = parse(src);
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
            assert_eq!(findings.len(), 1, "{src}: {findings:?}");
            let severity = if expect_pass { Severity::Pass } else { Severity::Error };
            assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
        }
    }

    #[test]
    fn a_mixed_bang_on_one_comparison_negates_once() {
        // Two bangs at two levels: the inner `!` negates the inner
        // comparison through the mirror (`b < 1` renders `b >= 1`), and
        // the group `!` folds the body into the or-of-nots. The
        // operand-swap read rendered `b > 1` here — the strictness fell
        // out of the negation.
        let src = "shared a: u8 = 0; shared b: u8 = 0; proc p { fetch a += 1; } invariant ok: !(a > 0 && !(b < 1));";
        let program = parse(src);
        let lowering = lower_program(&program).unwrap();
        let cap = query_named(
            &lowering.words,
            &lowering.pure_fns,
            &lowering.joints,
            &program.invariants[0].expr,
            "inv",
        )
        .unwrap();
        assert!(
            cap.declarations.contains("(not (bvugt x0 (_ bv0 8)))"),
            "{}",
            cap.declarations
        );
        assert!(
            cap.declarations.contains("(not (bvuge x1 (_ bv1 8)))"),
            "{}",
            cap.declarations
        );
        assert!(
            !cap.declarations.contains("bvugt x1"),
            "{}",
            cap.declarations
        );
    }

    #[test]
    fn the_mixed_per_part_bang_polarity_matches_the_truth() {
        // `!(a > 0 && !(b < 1))` reads `a == 0 || b < 1`: the truth
        // proves over the model's steps, and the false base refuses —
        // the swapped-read negation certified the false one instead.
        for (src, expect_pass) in [
            ("shared a: u8 = 0; shared b: u8 = 0; proc p { } invariant ok: !(a > 0 && !(b < 1));", true),
            ("shared a: u8 = 1; shared b: u8 = 1; proc p { fetch a += 1; } invariant bad: !(a > 0 && !(b < 1));", false),
        ] {
            if !crate::formal::live_z3() {
                eprintln!("z3 unavailable, skipping live solver cases");
                return;
            }
            let program = parse(src);
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
            assert_eq!(findings.len(), 1, "{src}: {findings:?}");
            let severity = if expect_pass { Severity::Pass } else { Severity::Error };
            assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
        }
    }

    #[test]
    fn the_mixed_bool_polarity_matches_the_truth() {
        // `!(a == 1 && b)` with both true is FALSE at t=0 and must refuse
        // the base case (the F3 regression rendered the bare bool's
        // negation to its own inverse and certified a proof inside the
        // mixed proposal's... the polarity fell to the identity reading).
        for (src, expect_pass) in [
            ("shared a: bool = false; shared b: bool = false; proc p { } invariant ok: !(a && b);", true),
            ("shared a: bool = true; shared b: bool = true; proc p { } invariant bad: !(a && b);", false),
        ] {
            if !crate::formal::live_z3() {
                eprintln!("z3 unavailable, skipping live solver cases");
                return;
            }
            let program = parse(src);
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
            assert_eq!(findings.len(), 1, "{src}: {findings:?}");
            let severity = if expect_pass { Severity::Pass } else { Severity::Error };
            assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
        }
    }

    #[test]
    fn a_bool_negation_bakes_a_bare_negated_bool() {
        // `!(a == 1)`-families: a negated bare bool on the navy group.
        for (src, expect_pass) in [
            ("shared a: bool = false; proc p { } invariant ok: !a;", true),
            (
                "shared a: bool = true; proc p { } invariant bad: !a;",
                false,
            ),
            ("shared a: bool = true; proc p { } invariant ok: a;", true),
            (
                "shared a: bool = false; proc p { } invariant bad: a;",
                false,
            ),
        ] {
            if !crate::formal::live_z3() {
                eprintln!("z3 unavailable, skipping live solver cases");
                return;
            }
            let program = parse(src);
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
            assert_eq!(findings.len(), 1, "{src}: {findings:?}");
            let severity = if expect_pass {
                Severity::Pass
            } else {
                Severity::Error
            };
            assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
        }
    }

    #[test]
    fn a_variant_gate_scopes_the_induction_to_the_selected_branches() {
        // The base selection folds the else arm: the invariant is proved
        // inductively. Selecting the amputating variant folds the then arm
        // instead, and z3 reports the break the run can now reach.
        let src = "
            shared row: u8 = 0;
            variant amputate;
            proc w { if amputate { store row = 9; } else { cas row: 0 => 1; } }
            invariant closed: row <= 3;
        ";
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let program = parse(src);
        let base = analyze_with_smt(
            "test",
            &program,
            Some(&lower_program_with_variants(&program, &[])),
            &[],
        );
        assert_eq!(base.len(), 1, "{base:?}");
        assert_eq!(base[0].severity, Severity::Pass, "{base:?}");
        assert!(base[0].message.contains("proved inductive"), "{base:?}");
        let amputated = analyze_with_smt(
            "test",
            &program,
            Some(&lower_program_with_variants(
                &program,
                &["amputate".to_owned()],
            )),
            &[],
        );
        assert_eq!(amputated.len(), 1, "{amputated:?}");
        assert_eq!(amputated[0].severity, Severity::Error, "{amputated:?}");
        assert!(
            amputated[0].message.contains("induction step"),
            "{amputated:?}"
        );
    }

    #[test]
    fn a_relational_low_binds_two_words_into_one_define_fun() {
        let src = "
            aux a: u8 = 0;
            aux b: u8 = 0;
            proc p { aux { a += 1; b += 1; } }
            invariant synced: a == b;
        ";
        let program = parse(src);
        let lowering = lower_program(&program).unwrap();
        let goal = query_named(
            &lowering.words,
            &lowering.pure_fns,
            &lowering.joints,
            &program.invariants[0].expr,
            "inv",
        )
        .unwrap();
        assert!(
            goal.declarations
                .contains("(define-fun inv ((x0 (_ BitVec 8)) (x1 (_ BitVec 8))) Bool (= x0 x1))"),
            "{}",
            goal.declarations
        );
        // The aux block is one statement, so both counters move in one
        // joint step; every other step stutters the pair.
        assert!(
            goal.transition
                .contains("(and (= y0 (bvadd x0 (_ bv1 8))) (= y1 (bvadd x1 (_ bv1 8))))"),
            "{}",
            goal.transition
        );
        assert!(
            goal.transition.contains("(and (= y0 x0) (= y1 x1))"),
            "{}",
            goal.transition
        );
        assert!(goal
            .initial
            .contains("(and (= x0 (_ bv0 8)) (= x1 (_ bv0 8)))"));
        assert_eq!(goal.inv_cur, "(inv x0 x1)");
    }

    #[test]
    fn a_paired_ghost_law_is_proved_and_split_counters_are_refuted() {
        // The pair moves in one aux block: `a <= b` survives every finite
        // run, including both word's wrap.
        let pair = "
            aux a: u8 = 0;
            aux b: u8 = 0;
            proc p { aux { a += 1; b += 1; } }
            invariant synced: a == b;
        ";
        // Two blocks are two statements: the relational transition keeps
        // them apart, and the a-only step breaks the equality of the pair.
        let split = "
            aux a: u8 = 0;
            aux b: u8 = 0;
            proc p {
                aux { a += 1; }
                aux { b += 2; }
            }
            invariant keeps: a <= b;
        ";
        for (src, expected) in [(&pair, "proved inductive"), (&split, "induction step")] {
            let program = parse(src);
            if !crate::formal::live_z3() {
                eprintln!("z3 unavailable, skipping live solver cases");
                return;
            }
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
            assert_eq!(findings.len(), 1, "{findings:?}");
            let severity = if expected == "proved inductive" {
                Severity::Pass
            } else {
                Severity::Error
            };
            assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
            assert!(
                findings[0].message.contains(expected),
                "{src}: {findings:?}"
            );
        }
    }

    #[test]
    fn relational_disjunctions_and_mixed_groups_are_refused_or_kept() {
        // The two directions of one pair name the same obligation; the
        // canonical order flips the comparison, so both spellings lower.
        let src = "
            aux a: u8 = 0;
            aux b: u8 = 0;
            proc p { aux { a += 1; b += 1; } }
            invariant synced: a == b || b == a;
        ";
        let program = parse(src);
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].severity, Severity::Pass, "{findings:?}");
        assert!(
            findings[0].message.contains("proved inductive"),
            "{findings:?}"
        );
    }

    #[test]
    fn aux_blocks_outside_the_fragment_are_refused() {
        for src in [
            // a non-literal ghost value is not the accepted fragment
            "shared x: u8 = 0; aux d: u64 = 0; proc p { aux { d = x; } } invariant ok: d <= 1;",
            // a compound ghost value is not a flat literal update
            "aux d: u64 = 0; proc p { aux { d = d + 1; } } invariant ok: d <= 1;",
            // a branch with updates inside is not a flat literal block
            "aux d: u64 = 0; proc p { aux { if true { d += 1; } } } invariant ok: d <= 1;",
            // shared words are not ghost writable
            "shared x: u8 = 0; proc p { aux { x += 1; } } invariant ok: x <= 1;",
            // unknown names are refused like shared unknowns are
            "aux d: u64 = 0; proc p { aux { u += 1; } } invariant ok: d <= 1;",
            // arrays stay unsupported, as do unsupported widths
            "aux arr: [u64; 2] = |k| 0; proc p { aux { arr[0] += 1; } } invariant ok: arr[0] <= 1;",
            "aux wide: usize = 0; proc p { aux { wide += 1; } } invariant ok: wide <= 1;",
            // out-of-range literals fail the same literal rules
            "aux d: u8 = 0; proc p { aux { d += 256; } } invariant ok: d <= 1;",
        ] {
            let program = parse(src);
            let lowered = lower_program(&program);
            assert!(lowered.is_err(), "{src}");
            let findings = analyze_with_smt("test", &program, Some(&lowered), &[]);
            assert!(!findings.is_empty(), "{src}");
            for finding in findings {
                assert_eq!(finding.severity, Severity::Error, "{src}");
                assert!(
                    !finding.message.contains("z3"),
                    "{src}: {}",
                    finding.message
                );
            }
        }
    }

    #[test]
    fn splits_top_level_conjunctions_only() {
        for (src, expected) in [
            ("x & 1 == 0", 1),
            ("(x & 1) == 0 && y < 9", 2),
            ("a == 0 && b == 0 && c == 0", 3),
            ("(x == 0 && x < 9)", 1),
        ] {
            let tokens = crate::lexer::lex(src).unwrap();
            let parts = conjoined(&tokens);
            assert_eq!(parts.len(), expected, "{src}");
        }
    }

    #[test]
    fn a_conjunction_is_one_obligation_per_conjunct() {
        let src = "
            shared x: u8 = 0;
            shared y: u8 = 0;
            proc p { fetch x += 2; fetch y += 2; }
            invariant both: (x & 1) == 0 && (y & 1) == 0;
        ";
        let program = parse(src);
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].severity, Severity::Pass, "{findings:?}");
        assert!(
            findings[0]
                .message
                .contains("one solver session per conjunct"),
            "{findings:?}"
        );
    }

    #[test]
    fn a_failing_conjunct_names_its_position() {
        let src = "
            shared x: u8 = 0;
            shared y: u8 = 0;
            proc p { fetch x += 2; fetch y += 2; }
            invariant mixed: (x & 1) == 0 && y == 0;
        ";
        let program = parse(src);
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].severity, Severity::Error, "{findings:?}");
        assert!(findings[0].message.contains("conjunct 2"), "{findings:?}");
    }
}
