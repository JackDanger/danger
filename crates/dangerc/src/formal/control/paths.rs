//! The paths through a function, read off its own decisions: one input for each path the solver
//! finds a way down, so a test of the function in the host covers every branch it takes
//! (`danger emit --functions --tests`, src/cabi/decisions.rs).
//!
//! The body is evaluated once over fresh inputs, under its `#[requires]`, recording each decision
//! that the evaluation cannot settle ([`Eval::branches`]): where it is taken and its condition. A
//! path is the side each decision takes, or that it is not reached. The solver first finds an input
//! for each side of each decision that no input found so far takes, then further paths, each
//! excluded once found, until there are no more or [`MOST`] inputs are found.

use std::collections::BTreeSet;
use std::time::Instant;

use super::eval::{Eval, State, Ty, Val};
use super::solver::{self, number, Ask, Meter, Solver, Verdict};
use super::steps::populate_world;
use super::term::{Set, Terms, T};
use crate::ast::Program;

/// The most inputs found for one function.
pub const MOST: usize = 64;
/// The most questions asked about one function.
const MOST_ASKED: usize = 4 * MOST;
/// The longest question asked about one function, in bytes.
const MOST_SCRIPT: usize = 16 << 20;
/// What the questions about one function may cost, in the units of [`Meter`].
const WORK: u64 = 40_000_000;

/// A function's inputs, one for each path found, with what the paths and the branches come to.
#[derive(Debug, Default)]
pub struct Paths {
    /// Each input: the words of the parameters in order, an array's items one by one, a `bool` as 0 or
    /// 1 and an enum as the number of its variant.
    pub rows: Vec<Vec<u64>>,
    /// The sides of the decisions, two for each, and how many of them an input takes.
    pub sides: usize,
    pub taken: usize,
    /// Sides no input can take: the solver shows that none reaches them.
    pub infeasible: usize,
    /// How many paths the inputs are found for, each not found before.
    pub paths: usize,
    /// Whether every path was found: the last question had no answer.
    pub all: bool,
    /// The edges of the comparisons the decisions make (`a == b`, `a == b + 1`, `a + 1 == b`), and
    /// how many of them an input stands at.
    pub edges: usize,
    pub at_edges: usize,
}

/// One word of the inputs, and what it is.
struct Leaf {
    term: T,
    bool: bool,
}

fn leaves(terms: &mut Terms, val: &Val, out: &mut Vec<Leaf>) -> Result<(), String> {
    match val {
        // A long array is one term of the solver's arrays: its items are what it holds at each index.
        Val::Words { elem, len, words } if matches!(elem, Ty::Bool | Ty::Int(_, false)) => {
            let count = terms.as_bv(*len).ok_or("an array whose length is not a number")?;
            for k in 0..count {
                let at = terms.bv(64, k);
                out.push(Leaf { term: terms.select(*words, at), bool: matches!(elem, Ty::Bool) });
            }
        }
        Val::Bool(t) => out.push(Leaf { term: *t, bool: true }),
        Val::Int { signed: false, t } => out.push(Leaf { term: *t, bool: false }),
        Val::Enum { cases, tag, .. } if cases.iter().all(|c| matches!(c, Val::Tuple(parts) if parts.is_empty())) => out.push(Leaf { term: *tag, bool: false }),
        Val::Array(parts) => {
            for p in parts {
                leaves(terms, p, out)?;
            }
        }
        _ => return Err("a parameter that is not an unsigned integer, a bool, a fieldless enum or an array of them".into()),
    }
    Ok(())
}

/// The paths through `name`, a `fn` of `program`, or why they cannot be found.
pub fn of(program: &Program, name: &str) -> Result<Paths, String> {
    let mut terms = Terms::default();
    let world = populate_world(program, &[], &BTreeSet::new(), &mut terms);
    let f = world.functions.get(name).cloned().ok_or("its signature is one the prover does not read")?;
    if f.params.iter().any(|(_, by_ref, ty)| *by_ref || matches!(ty, Ty::Unknown(_))) {
        return Err("a parameter by reference, or of a type the prover does not read".into());
    }
    let mut eval = Eval::new(&world, &mut terms, State::default());
    let mut scope = super::vals::Vals::new();
    let mut inputs = Vec::new();
    for (param, _, ty) in &f.params {
        let val = eval.fresh(ty, param);
        leaves(eval.terms, &val, &mut inputs).map_err(|why| format!("`{param}` is {why}"))?;
        scope.insert(param.clone(), val);
    }
    let mut requires = Vec::new();
    for clause in &f.contract.requires {
        requires.push(eval.eval_clause_bool(&clause.expr, scope.clone(), clause.line).map_err(|why| format!("line {}: {}", why.line, why.what))?);
    }
    let pre = eval.terms.and(&requires);
    eval.path.push(pre);
    eval.branches = Some(Vec::new());
    let line = f.contract.requires.first().map_or(0, |c| c.line);
    let (result, _, _) = eval.eval_fn_body(&f, scope, line).map_err(|why| format!("line {}: {}", why.line, why.what))?;
    let mut branches = eval.branches.take().unwrap_or_default();
    // A `bool` the function returns is a decision too, as `a < b && c` is without an `if`.
    let mut told = Vec::new();
    if leaves(eval.terms, &result, &mut told).is_ok() {
        for leaf in told.iter().filter(|l| l.bool && eval.terms.as_bool(l.term).is_none()) {
            branches.push((pre, leaf.term, line));
        }
    }
    let mut given = vec![pre];
    given.extend(eval.facts.iter().copied());
    // An input at which the function panics or overflows has no value to test in the host: the C
    // form aborts there.
    let ends: Vec<T> = eval.sites.iter().filter(|s| s.kind.ends()).map(|s| s.when).collect();
    for when in ends {
        let not = eval.terms.not(when);
        given.push(not);
    }
    let terms = &mut *eval.terms;

    let guard = Instant::now() + solver::hang_guard();
    let meter = Meter::new(solver::scale(WORK), guard);
    let mut z3 = Solver::start(guard).map_err(|halt| halt.to_string())?;
    // Each side: where the decision is taken and its condition holds, or it does not.
    let sides: Vec<T> = branches
        .iter()
        .flat_map(|&(when, cond, _)| {
            let not = terms.not(cond);
            [terms.and(&[when, cond]), terms.and(&[when, not])]
        })
        .collect();
    let mut found = Paths { sides: sides.len(), ..Paths::default() };
    let mut taken = vec![false; sides.len()];
    // The paths found so far, each as the conjunction of what it takes.
    let mut seen: Vec<T> = Vec::new();
    // An input that meets `goal`, on a path not found before unless `again`.
    let mut ask = |terms: &mut Terms, goal: Option<T>, again: bool, seen: &mut Vec<T>, found: &mut Paths, taken: &mut [bool]| -> Result<Option<bool>, String> {
        let mut all = given.clone();
        if !again {
            all.extend(seen.iter().map(|&p| terms.not(p)));
        }
        all.extend(goal);
        let asked: Vec<String> = inputs.iter().map(|l| terms.text(l.term)).chain(sides.iter().map(|&s| terms.text(s))).collect();
        let mut values = Vec::new();
        // A model may leave a word it does not need unsaid: then the input is asked for again with
        // each word at the value it was given, or 0, so that every side has a value too.
        for pinned in [false, true] {
            // A question the solver gives up on, or the end of the work, leaves the inputs found so far.
            match sat(terms, &mut z3, &all, &inputs, &sides, &meter) {
                Ok(Verdict::Sat) => {}
                Ok(Verdict::Unsat) if !pinned => return Ok(Some(false)),
                Ok(_) | Err(solver::Halt::Work) => return Ok(None),
                Err(halt) => return Err(halt.to_string()),
            }
            let Ok(told) = z3.values(&asked) else { return Ok(None) };
            values = told;
            let told = |raw: &String| is_true(raw) || raw.trim() == "false" || number(raw).is_some();
            if values.iter().all(told) {
                break;
            }
            if pinned {
                return Ok(None);
            }
            for (leaf, raw) in inputs.iter().zip(&values) {
                let pinned = if leaf.bool {
                    let yes = terms.bool(is_true(raw));
                    terms.eq(leaf.term, yes)
                } else {
                    let width = terms.width(leaf.term);
                    let v = terms.bv(width, number(raw).unwrap_or(0));
                    terms.eq(leaf.term, v)
                };
                all.push(pinned);
            }
        }
        let (words, on) = values.split_at(inputs.len());
        let row = words
            .iter()
            .zip(&inputs)
            .map(|(raw, leaf)| if leaf.bool { Some(u64::from(is_true(raw))) } else { number(raw) })
            .collect::<Option<Vec<u64>>>()
            .ok_or("the solver gave an input that is not a number")?;
        // The path the input takes: the side of each decision it reaches, and the others unreached.
        let mut path = Vec::new();
        for k in (0..on.len()).step_by(2) {
            let (yes, no) = (is_true(&on[k]), is_true(&on[k + 1]));
            taken[k] |= yes;
            taken[k + 1] |= no;
            path.push(match (yes, no) {
                (true, _) => sides[k],
                (_, true) => sides[k + 1],
                _ => {
                    let either = terms.or(&[sides[k], sides[k + 1]]);
                    terms.not(either)
                }
            });
        }
        seen.push(terms.and(&path));
        if !again {
            found.paths += 1;
        }
        if !found.rows.contains(&row) {
            found.rows.push(row);
        }
        found.taken = taken.iter().filter(|&&t| t).count();
        Ok(Some(true))
    };
    // Every side first, then the paths that are left.
    let mut asked = 0;
    for k in 0..sides.len() {
        if found.rows.len() >= MOST || asked >= MOST_ASKED || meter.left() == 0 {
            break;
        }
        asked += 1;
        if taken[k] {
            continue;
        }
        // A side that no new path takes is taken by none: the paths found so far do not take it.
        if ask(terms, Some(sides[k]), false, &mut seen, &mut found, &mut taken)? == Some(false) {
            found.infeasible += 1;
        }
    }
    // Then each comparison a decision makes, at its edge: one side of it and the other one off.
    let mut edges = Vec::new();
    for &(when, cond, _) in &branches {
        for (a, b) in compared(terms, cond) {
            let one = terms.bv(terms.width(a), 1);
            let (above, below) = (terms.bin("bvadd", b, one), terms.bin("bvadd", a, one));
            for edge in [terms.eq(a, b), terms.eq(a, above), terms.eq(below, b)] {
                edges.push(terms.and(&[when, edge]));
            }
        }
    }
    found.edges = edges.len();
    for edge in edges {
        if found.rows.len() >= MOST || asked >= MOST_ASKED || meter.left() == 0 {
            break;
        }
        asked += 1;
        if ask(terms, Some(edge), true, &mut seen, &mut found, &mut taken)? == Some(true) {
            found.at_edges += 1;
        }
    }
    while found.rows.len() < MOST && asked < MOST_ASKED {
        asked += 1;
        match ask(terms, None, false, &mut seen, &mut found, &mut taken)? {
            Some(true) => {}
            Some(false) => {
                found.all = true;
                break;
            }
            None => break,
        }
    }
    Ok(found)
}

/// The words that `cond` compares, where it decides by `==`, `<` or `<=` of them.
fn compared(terms: &Terms, cond: T) -> Vec<(T, T)> {
    let mut out = Vec::new();
    let mut todo = vec![cond];
    let mut seen = BTreeSet::new();
    while let Some(t) = todo.pop() {
        if !seen.insert(t) || out.len() >= 8 {
            continue;
        }
        match terms.applied(t) {
            Some(("not" | "and" | "or", args)) => todo.extend(args.iter().copied()),
            Some(("=" | "bvult" | "bvule", &[a, b])) if terms.is_word(a) && terms.width(a) == terms.width(b) => out.push((a, b)),
            _ => {}
        }
    }
    out
}

fn is_true(raw: &str) -> bool {
    raw.trim() == "true"
}

fn sat(terms: &Terms, z3: &mut Solver, all: &[T], inputs: &[Leaf], sides: &[T], meter: &Meter) -> Result<Verdict, solver::Halt> {
    z3.reset()?;
    let mut declared = Set::default();
    let mut script = String::new();
    for t in inputs.iter().map(|l| l.term).chain(sides.iter().copied()).chain(all.iter().copied()) {
        terms.declare(t, &mut declared, &mut script);
    }
    for &a in all {
        script.push_str(&format!("(assert {})\n", terms.text(a)));
        if script.len() > MOST_SCRIPT {
            return Err(solver::Halt::Failed(format!("its questions are more than {} MB long", MOST_SCRIPT >> 20)));
        }
    }
    z3.send(&script)?;
    z3.check_alone(Ask::Glance, meter)
}
