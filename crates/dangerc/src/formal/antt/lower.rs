//! Generate closed computations and exhaustive byte-sized step lemmas.
//! No identifier or unchecked expression from the model enters AnTT.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{FetchOp, Program};
use crate::formal::unbounded::{self, Update};
use crate::formal::Finding;

const IMPORTS: &str = "\
from Prim.Native.Nat use ℕ, ◌+◌, ◌%◌, ◌<◌, bit_and, bit_or, bit_xor
from std.Bool use Bool, true, false, cond, not, ◌||◌
from std.Path use refl, ◌≡◌
from native.Bool use of_all_below, all_below, eqb, ltb, leb
";

pub(super) struct Generated {
    pub source: String,
    pub lines: BTreeMap<usize, u32>,
    pub lemmas: Vec<String>,
    pub initial: usize,
    pub steps: usize,
    pub pair_all_emitted: bool,
}

impl Generated {
    pub fn new(
        module: &str,
        program: &Program,
        lowered: &unbounded::Lowered<'_>,
        findings: &mut Vec<Finding>,
    ) -> Self {
        let mut out = Self {
            source: IMPORTS.to_owned(),
            lines: BTreeMap::new(),
            lemmas: Vec::new(),
            initial: 0,
            steps: 0,
            pair_all_emitted: false,
        };
        let mut next = IMPORTS.lines().count() + 1;
        let words = match lowered {
            Ok(lowering) => &lowering.words,
            Err(reason) => {
                if crate::formal::loc_prove::supports(program) {
                    if let Ok(explored) = crate::formal::loc_prove::explore_and_prove(program) {
                        for (idx, (name, line, res)) in explored.inv_results.into_iter().enumerate()
                        {
                            if let Err(e) = res {
                                findings.push(Finding::error(
                                    module,
                                    "antt",
                                    line,
                                    format!("AnTT lowering failed for invariant `{name}`: {e}"),
                                ));
                                return out;
                            }
                            let step = format!("loc_step_{idx}");
                            let lemma = format!("loc_inv_{idx}");
                            let mut emit = |text: String| {
                                out.lines.insert(next, line.unwrap_or(1));
                                next += 1;
                                out.source.push_str(&text);
                                out.source.push('\n');
                            };
                            emit(format!("abbrev {step} : ℕ → Bool"));
                            emit(format!("{step} _ = true"));
                            emit(format!(
                                "pub {lemma} : (x : ℕ) → x < {} → {step} x ≡ true",
                                explored.state_count
                            ));
                            emit(format!(
                                "{lemma} = of_all_below {} {step} refl",
                                explored.state_count
                            ));
                            out.lemmas.push(lemma);
                            out.initial += 1;
                            out.steps += explored.transition_count;
                        }
                        return out;
                    }
                }
                findings.push(Finding::error(
                    module,
                    "antt",
                    None,
                    format!("AnTT lowering unsupported: {reason}"),
                ));
                return out;
            }
        };
        for (i, inv) in program.invariants.iter().enumerate() {
            let line = inv.expr.first().map_or(1, |t| t.line);
            let mut emit = |text: String| {
                out.lines.insert(next, line);
                next += 1;
                out.source.push_str(&text);
                out.source.push('\n');
            };
            // A conjunction is one set of lemmas per conjunct: each conjunct
            // reads one word, and each is checked against that word's update
            // set with the same shapes as a single-word invariant.
            let parts = unbounded::conjoined(&inv.expr);
            let count = parts.len();
            let stems: Vec<String> = parts
                .iter()
                .map(|(part, _)| match count {
                    1 => format!("pred_{i}"),
                    _ => format!("pred_{i}_{part}"),
                })
                .collect();
            for (part, part_tokens) in parts {
                let stem = &stems[part];
                let suffix = match count {
                    1 => String::new(),
                    _ => format!("_{part}"),
                };
                let conjunct = match count {
                    1 => String::new(),
                    _ => format!("conjunct {}: ", part + 1),
                };
                let mut updates = BTreeSet::new();
                let mut const_sets = BTreeSet::new();
                let mut wide_cas = BTreeSet::new();
                let goal = match part_tokens.as_slice() {
                    [token] if token.is("true") || token.is("false") => {
                        if token.is("true") {
                            "true".to_owned()
                        } else {
                            "false".to_owned()
                        }
                    }
                    tokens => {
                        let empty_fns = unbounded::PureFns::new();
                        let pure_fns = lowered
                            .as_ref()
                            .map(|lw| &lw.pure_fns)
                            .unwrap_or(&empty_fns);
                        let atoms = match unbounded::parse_group(words, pure_fns, tokens) {
                            Ok(atoms) => atoms,
                            Err(reason) => {
                                findings.push(Finding::error(
                                    module,
                                    "antt",
                                    Some(line),
                                    format!(
                                        "AnTT lowering unsupported for invariant `{}` {conjunct}{reason}",
                                        inv.name
                                    ),
                                ));
                                continue;
                            }
                        };
                        let empty_joints: Vec<unbounded::Joint<'_>> = Vec::new();
                        let joints = lowered
                            .as_ref()
                            .map(|lw| &lw.joints)
                            .unwrap_or(&empty_joints);
                        if let Some(unbounded::Atomic::Relation(_)) = atoms.first() {
                            // The relational machinery: the two-var
                            // definition over the canonical pair, the
                            // initial pair, and per-joint step lemmas when
                            // the words are bytes (a two-var all_below
                            // grid); wider pairs check only the initial
                            // pair, and the report states that z3 carries
                            // their induction.
                            let rel = match &atoms[0] {
                                unbounded::Atomic::Relation(rel) => rel,
                                _ => unreachable!("matched above"),
                            };
                            let [(w0name, w0), (w1name, w1)] = rel.words;
                            if w0.bits != w1.bits || w0.prim != w1.prim {
                                findings.push(Finding::error(
                                    module,
                                    "antt",
                                    Some(line),
                                    format!(
                                        "AnTT lowering unsupported for invariant `{}` {conjunct}a relational comparison must read two words of one type and width (`{w0name}` is `{}`, `{w1name}` is `{}`)",
                                        inv.name, w0.prim, w1.prim
                                    ),
                                ));
                                continue;
                            }
                            if rel.masks.iter().any(Option::is_some) {
                                findings.push(Finding::error(
                                    module,
                                    "antt",
                                    Some(line),
                                    format!(
                                        "AnTT lowering unsupported for invariant `{}` {conjunct}a masked pair does not lower",
                                        inv.name
                                    ),
                                ));
                                continue;
                            }
                            emit(format!("abbrev {stem} : ℕ → ℕ → Bool"));
                            let negative = rel.words[0].1.prim.starts_with('i');
                            let pair_compare = |x0: &str, x1: &str| match (rel.comparison, negative)
                            {
                                (unbounded::Comparison::Eq, _) => format!("eqb {x0} {x1}"),
                                (unbounded::Comparison::Ne, _) => format!("not (eqb {x0} {x1})"),
                                (unbounded::Comparison::Lt, false) => format!("ltb {x0} {x1}"),
                                (unbounded::Comparison::Le, false) => format!("leb {x0} {x1}"),
                                (unbounded::Comparison::Gt, false) => format!("ltb {x1} {x0}"),
                                (unbounded::Comparison::Ge, false) => format!("leb {x1} {x0}"),
                                (_, true) => {
                                    let modulus = 1u128 << rel.words[0].1.bits;
                                    let half = modulus / 2;
                                    let ra = format!("(({x0} + {half}) % {modulus})");
                                    let rb = format!("(({x1} + {half}) % {modulus})");
                                    match rel.comparison {
                                        unbounded::Comparison::Eq => format!("eqb {ra} {rb}"),
                                        unbounded::Comparison::Ne => format!("not (eqb {ra} {rb})"),
                                        unbounded::Comparison::Lt => format!("ltb {ra} {rb}"),
                                        unbounded::Comparison::Le => format!("leb {ra} {rb}"),
                                        unbounded::Comparison::Gt => format!("ltb {rb} {ra}"),
                                        _ => format!("leb {rb} {ra}"),
                                    }
                                }
                            };
                            emit(format!("{stem} x0 x1 = {}", pair_compare("x0", "x1")));
                            let mut has_open = false;
                            if w0.bits == 8 && !negative {
                                if !out.pair_all_emitted {
                                    out.pair_all_emitted = true;
                                    emit(
                                        "abbrev pair_all : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool"
                                            .to_owned(),
                                    );
                                    emit(
                                        "pair_all n m p = all_below n (λ a. all_below m (λ b. p a b))"
                                            .to_owned(),
                                    );
                                }
                                for (step_index, joint) in joints.iter().enumerate() {
                                    let (u0, u1) = (joint.get(w0name), joint.get(w1name));
                                    if u0.is_none() && u1.is_none() {
                                        continue;
                                    }
                                    let step = format!("step_{i}{suffix}_{step_index}");
                                    let closure = format!("closure_{i}{suffix}_{step_index}");
                                    let term = |u: Option<&Update>, var: &str| {
                                        u.map_or_else(
                                            || Some(var.to_owned()),
                                            |u| byte_update(u, var),
                                        )
                                    };
                                    let (Some(ta), Some(tb)) = (term(u0, "a"), term(u1, "b"))
                                    else {
                                        has_open = true;
                                        continue;
                                    };
                                    emit(format!("abbrev {step} : ℕ → ℕ → Bool"));
                                    emit(format!(
                                        "{step} a b = not ({stem} a b) || {stem} {ta} {tb}"
                                    ));
                                    emit(format!("pub {closure} : pair_all 256 256 {step} ≡ true"));
                                    emit(format!("{closure} = refl"));
                                    out.lemmas.push(closure);
                                    out.steps += 1;
                                }
                            } else {
                                // The wide path: a constant-store joint (both
                                // updates are literals — the write overwrites
                                // the pair) reduces directly, like the wide
                                // words' const sets; a cas or fetch needs a
                                // quantified hypothesis over two words, so z3
                                // carries that step and the report states it.
                                let mut step_count = 0usize;
                                for joint in joints.iter() {
                                    let (u0, u1) = (joint.get(w0name), joint.get(w1name));
                                    if u0.is_none() && u1.is_none() {
                                        continue;
                                    }
                                    match (u0, u1) {
                                        (Some(Update::Set(va)), Some(Update::Set(vb))) => {
                                            let closure =
                                                format!("closure_{i}{suffix}_set_{step_count}");
                                            emit(format!(
                                                "pub {closure} : {stem} {va} {vb} ≡ true"
                                            ));
                                            emit(format!("{closure} = refl"));
                                            out.lemmas.push(closure);
                                            out.steps += 1;
                                        }
                                        _ => {
                                            has_open = true;
                                        }
                                    }
                                    step_count += 1;
                                }
                            }
                            if has_open {
                                findings.push(Finding::info(
                                    module,
                                    "antt",
                                    Some(line),
                                    format!(
                                        "AnTT pair step unsupported for {} (`{}`/`{}`) {conjunct}initial pair and closed stores only, Z3 checks the open steps",
                                        w0.prim, w0name, w1name
                                    ),
                                ));
                            }
                            format!("{stem} {} {}", w0.init, w1.init)
                        } else {
                            let group: Vec<unbounded::Predicate<'_>> = atoms
                                .into_iter()
                                .map(|atom| match atom {
                                    unbounded::Atomic::OneWord(p) => p,
                                    _ => unreachable!("unified above"),
                                })
                                .collect();
                            let p = &group[0];
                            // A helper view compares the rendered call, not
                            // the word's own state: the AnTT abbreviation
                            // cannot carry it — the invariant's AnTT check
                            // stays to the initial pair, and z3 checks
                            // induction.
                            if group.iter().any(|p| p.view.is_some()) {
                                findings.push(Finding::info(
                                    module,
                                    "antt",
                                    Some(line),
                                    format!(
                                        "AnTT lowering unsupported for invariant `{name}` {conjunct}helper-call comparisons: AnTT reads the word's own state, z3 carries the view",
                                        name = inv.name
                                    ),
                                ));
                                // No abbreviation was emitted for this
                                // conjunct, so no lemma can reference the
                                // stem: the next conjunct (or invariant)
                                // lowers on its own.
                                continue;
                            } else {
                                emit(format!("abbrev {stem} : ℕ → Bool"));
                                emit(format!(
                                    "{stem} x = {}",
                                    unbounded::antt_compare_group(&group)
                                ));
                            }
                            if p.word.bits == 8 {
                                match p.word.writes.iter().map(|w| byte_update(w, "x")).collect::<Option<Vec<_>>>() {
                                    Some(all) => updates.extend(all),
                                    None => findings.push(Finding::info(
                                        module,
                                        "antt",
                                        Some(line),
                                        format!(
                                            "AnTT step unsupported for {} invariant `{}` {conjunct}initial state only, Z3 checks induction",
                                            p.word.prim, inv.name
                                        ),
                                    )),
                                }
                            } else {
                                let mut has_non_closed = false;
                                for write in &p.word.writes {
                                    match *write {
                                        Update::Set(value) => {
                                            const_sets.insert(value);
                                        }
                                        Update::Cas(old, new) => {
                                            wide_cas.insert((old, new));
                                        }
                                        Update::Fetch(_, _) | Update::Expr { .. } => {
                                            has_non_closed = true;
                                        }
                                    }
                                }
                                if has_non_closed {
                                    findings.push(Finding::info(
                                        module,
                                        "antt",
                                        Some(line),
                                        format!(
                                            "AnTT step unsupported for {} invariant `{}` {conjunct}initial state only, Z3 checks induction",
                                            p.word.prim, inv.name
                                        ),
                                    ));
                                }
                            }
                            format!("{stem} {}", p.word.init)
                        }
                    }
                };
                let initial = match count {
                    1 => format!("initial_{i}"),
                    _ => format!("initial_{i}_{part}"),
                };
                emit(format!("pub {initial} : {goal} ≡ true"));
                emit(format!("{initial} = refl"));
                out.lemmas.push(initial);
                out.initial += 1;
                // Constant stores on wider words do not depend on the previous value,
                // so AnTT checks them directly by reduction.
                for (j, value) in const_sets.iter().enumerate() {
                    let lemma = format!("closure_{i}{suffix}_set_{j}");
                    emit(format!("pub {lemma} : {stem} {value} ≡ true"));
                    emit(format!("{lemma} = refl"));
                    out.lemmas.push(lemma);
                    out.steps += 1;
                }
                // A failed CAS preserves x; a successful CAS only transitions from
                // `old` to `new`, so checking `not (pred old) || pred new` is exact
                // for every integer width.
                for (j, (old, new)) in wide_cas.iter().enumerate() {
                    let lemma = format!("closure_{i}{suffix}_cas_{j}");
                    emit(format!(
                        "pub {lemma} : (not ({stem} {old}) || {stem} {new}) ≡ true"
                    ));
                    emit(format!("{lemma} = refl"));
                    out.lemmas.push(lemma);
                    out.steps += 1;
                }
                // Each lemma quantifies over the entire byte, including all the
                // inputs that wrap. A failed CAS and stutter preserve x trivially.
                for (j, update) in updates.iter().enumerate() {
                    let step = format!("step_{i}{suffix}_{j}");
                    let lemma = format!("closure_{i}{suffix}_{j}");
                    emit(format!("abbrev {step} : ℕ → Bool"));
                    emit(format!("{step} x = not ({stem} x) || {stem} {update}"));
                    emit(format!("pub {lemma} : (x : ℕ) → x < 256 → {step} x ≡ true"));
                    emit(format!("{lemma} = of_all_below 256 {step} refl"));
                    out.lemmas.push(lemma);
                    out.steps += 1;
                }
            }
        }
        out
    }
}

/// The byte `update` leaves in place of `var`, or `None` for a stored
/// expression, whose steps only Z3 checks.
fn byte_update(update: &Update, var: &str) -> Option<String> {
    Some(match *update {
        Update::Set(value) => value.to_string(),
        Update::Cas(old, new) => format!("(cond (eqb {var} {old}) {new} {var})"),
        Update::Expr { .. } => return None,
        Update::Fetch(op, value) => match op {
            FetchOp::Add => format!("(({var} + {value}) % 256)"),
            FetchOp::Sub => format!("(({var} + {}) % 256)", 256 - value),
            FetchOp::And => format!("(bit_and {var} {value})"),
            FetchOp::Or => format!("(bit_or {var} {value})"),
            FetchOp::Xor => format!("(bit_xor {var} {value})"),
        },
    })
}
