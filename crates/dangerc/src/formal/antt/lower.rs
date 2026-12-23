//! Generate closed computations and exhaustive byte-sized step lemmas.
//! No identifier or unchecked expression from the model enters AnTT.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{FetchOp, Program};
use crate::formal::unbounded::{self, Comparison, Predicate, Update};
use crate::formal::Finding;

const IMPORTS: &str = "\
from Prim.Native.Nat use ℕ, ◌+◌, ◌%◌, ◌<◌, bit_and, bit_or, bit_xor
from std.Bool use Bool, true, false, cond, not, ◌||◌
from std.Path use refl, ◌≡◌
from native.Bool use of_all_below, eqb, ltb, leb
";

pub(super) struct Generated {
    pub source: String,
    pub lines: BTreeMap<usize, u32>,
    pub lemmas: Vec<String>,
    pub initial: usize,
    pub steps: usize,
}

impl Generated {
    pub fn new(module: &str, program: &Program, lowered: &unbounded::Lowered<'_>, findings: &mut Vec<Finding>) -> Self {
        let mut out = Self {
            source: IMPORTS.to_owned(),
            lines: BTreeMap::new(),
            lemmas: Vec::new(),
            initial: 0,
            steps: 0,
        };
        let mut next = IMPORTS.lines().count() + 1;
        let words = match lowered {
            Ok(words) => words,
            Err(reason) => {
                if crate::formal::loc_prove::supports(program) {
                    if let Ok(explored) = crate::formal::loc_prove::explore_and_prove(program) {
                        for (idx, (name, line, res)) in explored.inv_results.into_iter().enumerate() {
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
                            emit(format!("pub {lemma} : (x : ℕ) → x < {} → {step} x ≡ true", explored.state_count));
                            emit(format!("{lemma} = of_all_below {} {step} refl", explored.state_count));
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
                        let p = match unbounded::predicate(words, tokens) {
                            Ok(p) => p,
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
                        emit(format!("abbrev {stem} : ℕ → Bool"));
                        emit(format!("{stem} x = {}", compare(&p)));
                        if p.word.bits == 8 {
                            updates.extend(p.word.writes.iter().copied().map(byte_update));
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
                                    Update::Fetch(_, _) => {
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
                    emit(format!("pub {lemma} : (not ({stem} {old}) || {stem} {new}) ≡ true"));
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

fn compare(p: &Predicate<'_>) -> String {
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

fn byte_update(update: Update) -> String {
    match update {
        Update::Set(value) => value.to_string(),
        Update::Cas(old, new) => format!("(cond (eqb x {old}) {new} x)"),
        Update::Fetch(op, value) => match op {
            FetchOp::Add => format!("((x + {value}) % 256)"),
            FetchOp::Sub => format!("((x + {}) % 256)", 256 - value),
            FetchOp::And => format!("(bit_and x {value})"),
            FetchOp::Or => format!("(bit_or x {value})"),
            FetchOp::Xor => format!("(bit_xor x {value})"),
        },
    }
}
