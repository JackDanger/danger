//! Accesses weaker than `seqcst` that no two processes make at once.
//!
//! The steps read such a word as any value at all, unless no reachable state of the interleaving
//! semantics has two processes about to access it where one of them writes. Then every execution is an
//! interleaving (the DRF-SC theorem of RC11, in the form that Boehm and Adve give for adjacent
//! accesses), so the words have the values that the last write gave them. This states that absence of a
//! race as a claim of a copy of the program, [`Program::in_order`], and the prover proves it beside
//! the others. What it proves of that copy holds of the program in the runs that both proofs cover.

use std::collections::BTreeSet;

use super::saved::written::{local, standing};
use super::steps::{self, Setup};
use super::term::Terms;
use super::super::Severity;
use super::saved::Seeds;
use super::solver::scale;
use super::{Arithmetic, Certificate, Effort, Finding, Job, MemoryOrder, ParamScope};
use crate::ast::{Invariant, Place, Program};
use crate::lexer::{render, Token};

/// The name of the first claim, which a saved proof lists like any other. The next ones are `no_race_2`
/// and so on: one for each two kinds of processes that share a word, since a claim of a set of any size
/// can relate two processes at most.
const CLAIM: &str = "no_race";
/// What a proof of the claim by itself may cost.
const ALONE: u64 = 40_000_000;
/// Pairs of accesses that one claim lists.
const PAIRS: usize = 400;

/// An access that a process makes as it steps from a place.
struct Access {
    set: usize,
    at: u64,
    writes: bool,
    weak: bool,
    place: Place,
}

/// `program` with its weak words read in one order, and the claim that this rests on. Nothing if no
/// word is weak, or if some access has no form that a claim can give it.
pub(super) fn in_order(program: &Program, selected: &[String]) -> Option<Program> {
    let live = steps::selected(program, selected);
    let (symbols, _) = crate::sema::analyze(&live).ok()?;
    let taken = |name: &str| program.invariants.iter().chain(&program.lemmas).chain(&program.transitions).any(|c| c.name.starts_with(name)) || program.properties.iter().any(|p| p.name.starts_with(name));
    if program.in_order || symbols.weak.is_empty() || !symbols.havoc.is_empty() || !program.recoveries.is_empty() || taken(CLAIM) {
        return None;
    }
    let mut copy = Program { in_order: true, ..program.clone() };
    let texts = claims(&copy, selected)?;
    let line = program.invariants.iter().find_map(|c| c.expr.first()).map_or(1, |t| t.line);
    for (k, text) in texts.iter().enumerate() {
        let name = if k == 0 { CLAIM.to_owned() } else { format!("{CLAIM}_{}", k + 1) };
        copy.invariants.insert(k, Invariant { name, expr: crate::sugar::quantify(&crate::sugar::toks(text, line)).ok()?, when: Vec::new(), by: None, pre: crate::ast::PreScope::Declared });
    }
    Some(copy)
}

/// That no two processes are about to access one word, unless both read it or both do so as `seqcst`.
fn claims(program: &Program, selected: &[String]) -> Option<Vec<String>> {
    let setup = Setup { program, selected, unlimited: false, pinned: &[], offsets: &[], witnesses: false, promise: None, asked: &[], facts: Vec::new(), most: None, ordered: false };
    let system = steps::build(&setup, &mut Terms::default()).ok()?;
    let mut all = Vec::new();
    for (set, locations) in system.locations.iter().enumerate() {
        for (at, l) in locations.iter().enumerate().filter(|(_, l)| !l.cut) {
            let Some(op) = l.accesses() else { continue };
            let Some(place) = op.place().cloned() else { continue };
            // An access in the middle of a step could race where no state shows it.
            if !l.boundary && op.is_weak() {
                return None;
            }
            all.push(Access { set, at: at as u64, writes: !matches!(op, crate::ast::Op::Load { .. }), weak: op.is_weak(), place });
        }
    }
    let mut out = Vec::new();
    let mut listed = 0;
    for (a, shape) in system.world.procs.iter().enumerate() {
        for (b, other) in system.world.procs.iter().enumerate().skip(a) {
            if a == b && shape.domain.is_none() {
                continue;
            }
            let who = |shape: &super::eval::ProcShape, name: &str| if shape.domain.is_some() { format!("{}[{name}]", shape.name) } else { shape.name.clone() };
            let (one, two) = (who(shape, "a"), who(other, "b"));
            let mut pairs = Vec::new();
            for x in all.iter().filter(|x| x.set == a) {
                for y in all.iter().filter(|y| y.set == b && y.place.name == x.place.name && (y.writes || x.writes) && (y.weak || x.weak) && (a != b || x.at <= y.at)) {
                    let mut both = vec![standing(shape, &one, x.at), standing(other, &two, y.at)];
                    if let (Some(i), Some(j)) = (&x.place.index, &y.place.index) {
                        both.push(format!("({}) == ({})", index(program, &system, x.set, &one, i)?, index(program, &system, y.set, &two, j)?));
                    }
                    pairs.push(format!("!({})", both.join(" && ")));
                }
            }
            listed += pairs.len();
            if pairs.is_empty() {
                continue;
            }
            let mut text = pairs.join(" && ");
            if a == b {
                text = format!("a == b || ({text})");
            }
            for (name, domain) in [("b", &other.domain), ("a", &shape.domain)] {
                if let Some(domain) = domain {
                    text = format!("forall {name} in {domain} {{ {text} }}");
                }
            }
            out.push(text);
        }
    }
    if out.is_empty() {
        out.push("true".to_owned());
    }
    (listed <= PAIRS).then_some(out)
}

/// The index of an access as a claim writes it, or nothing if it binds names of its own.
fn index(program: &Program, system: &steps::System<'_>, set: usize, who: &str, tokens: &[Token]) -> Option<String> {
    if tokens.iter().any(|t| ["|", "||", "{", "let", "match"].iter().any(|w| t.is(w))) {
        return None;
    }
    let slot = system.state.slots.iter().find(|s| s.set == set)?;
    let own = program.procs[set].index.as_ref().map(|(name, ..)| name.as_str());
    let member = who.split_once('[').map(|(_, rest)| rest.trim_end_matches(']'));
    let mut out = Vec::new();
    for (k, t) in tokens.iter().enumerate() {
        let free = k == 0 || !(tokens[k - 1].is(".") || tokens[k - 1].is("::"));
        let named = free && t.is_ident() && !tokens.get(k + 1).is_some_and(|n| n.is("(") || n.is("::"));
        let whole = |name: &String| name.split('.').next() == Some(t.text.as_str());
        let mut t = t.clone();
        if named && own == Some(t.text.as_str()) {
            member?.clone_into(&mut t.text);
        } else if named && slot.locals.keys().any(whole) {
            t.text = local(who, &t.text);
        } else if named && ["a", "b"].iter().any(|bound| t.is(bound)) {
            // The claim binds these names itself.
            return None;
        }
        out.push(t);
    }
    Some(render(&out))
}

/// Whether a claim of `program` reads a word that some access reaches with a weaker ordering. The program as
/// it stands has no proof of that claim, so its copy goes first.
pub(super) fn read(program: &Program, selected: &[String]) -> bool {
    let Ok((symbols, _)) = crate::sema::analyze(&steps::selected(program, selected)) else { return false };
    let claims = program.invariants.iter().chain(&program.lemmas).chain(&program.transitions);
    claims.flat_map(|c| &c.expr).any(|t| t.is_ident() && symbols.weak.contains(&t.text))
}

/// Whether a saved proof of `program` is one of its copy.
pub(super) fn saved(seeds: Option<&Seeds>) -> bool {
    seeds.is_some_and(|s| s.claims.contains_key(CLAIM))
}

/// The copy that [`in_order`] makes, or why it is not worth a proof: a short run shows a race. Whether
/// nothing races is left to the proof of the copy, which has all its claims to go by.
pub(super) fn calm(program: &Program, selected: &[String]) -> Result<Program, Option<String>> {
    let copy = in_order(program, selected).ok_or(None)?;
    let (_, findings) = alone(&copy, selected, Effort::Quick).unwrap_or_default();
    match findings.into_iter().find(|f| f.subject.as_ref().is_some_and(|about| about.run.is_some())) {
        Some(raced) => Err(Some(raced.message)),
        None => Ok(copy),
    }
}

/// Whether the claim of `copy` is proved with only the lemmas beside it, and what is found of it.
pub(super) fn alone(copy: &Program, selected: &[String], search: Effort) -> Option<(bool, Vec<Finding>)> {
    let mut alone = copy.clone();
    alone.invariants.retain(|c| ours(&c.name));
    alone.transitions.clear();
    alone.properties.clear();
    let job = Job { search, ..Job::new("", &alone, selected, scale(ALONE)) };
    let report = super::search(&mut super::Attempts::new(&job).ok()?).ok()?;
    Some((report.proved, report.findings))
}

/// Whether `findings` prove that nothing races.
pub(super) fn ruled_out(copy: &Program, findings: &[Finding]) -> bool {
    let proved = |name: &str| findings.iter().filter_map(|f| f.certificate.as_ref()).any(|c| c.invariant == name);
    copy.invariants.iter().filter(|c| ours(&c.name)).all(|c| proved(&c.name))
}

/// Whether the claim `name` is one that this file adds to a copy.
fn ours(name: &str) -> bool {
    name.strip_prefix(CLAIM).is_some_and(|rest| rest.is_empty() || rest.starts_with('_'))
}

/// The claims that `findings` prove, without the one that this file adds.
pub(super) fn proved(findings: &[Finding]) -> BTreeSet<(danger_rt::claims::Kind, &str)> {
    findings.iter().filter_map(|f| f.certificate.as_ref()).filter(|c| !ours(&c.invariant)).map(|c| (c.kind, c.invariant.as_str())).collect()
}

/// Says in a report of the program itself what the claim of its copy is.
pub(super) fn explained(findings: &mut [Finding]) {
    for f in findings.iter_mut() {
        let Some(proof) = f.certificate.take_if(|c| ours(&c.invariant)) else { continue };
        f.message = f.message.replacen(&format!("`{}`: ", proof.invariant), "no two processes make accesses weaker than `seqcst` that race, so each run is an interleaving: ", 1);
    }
}

/// Cuts what is proved of a copy that [`in_order`] made to the runs in which no race is proved too, and
/// says which claims that leaves without a proof.
pub(super) fn within(program: &Program, findings: &mut [Finding]) {
    if !program.in_order {
        return;
    }
    let of = |name: &str| -> Vec<Certificate> { findings.iter().filter_map(|f| f.certificate.as_ref()).filter(|c| c.invariant == name).cloned().collect() };
    let calm: Vec<Vec<Certificate>> = program.invariants.iter().filter(|c| ours(&c.name)).map(|c| of(&c.name)).collect();
    // The proof of the order says that the reads have their values, so the words about any value go.
    let reads = ", whatever value a read weaker than `seqcst` returns";
    for f in findings.iter_mut() {
        let Some(proof) = &mut f.certificate else { continue };
        let each = calm.iter().try_fold(proof.clone(), |proof, calm| calm.iter().map(|c| meet(&proof, c)).max_by_key(|m| same(m, &proof)));
        let Some(both) = each else {
            f.severity = Severity::Info;
            f.message = format!("`{}` holds in every interleaving, but accesses weaker than `seqcst` may race, so not every run is one", proof.invariant);
            f.certificate = None;
            continue;
        };
        *proof = both;
        f.message = format!("`{}`: {}", proof.invariant, super::super::claims::covers(proof, program).replace(reads, ""));
    }
}

fn same(a: &Certificate, b: &Certificate) -> bool {
    (&a.params, &a.assumptions, &a.bounds, a.arithmetic, a.outlives_panics) == (&b.params, &b.assumptions, &b.bounds, b.arithmetic, b.outlives_panics)
}

/// `proof` in the runs that `calm` covers as well.
fn meet(proof: &Certificate, calm: &Certificate) -> Certificate {
    let both = |a: &[String], b: &[String]| -> Vec<String> {
        let mut seen = BTreeSet::new();
        a.iter().chain(b).filter(|t| seen.insert(t.as_str())).cloned().collect()
    };
    let held = |name: &str| calm.params.iter().find(|(n, _)| n == name).map(|(_, s)| s.clone());
    let params = proof.params.iter().map(|(n, s)| (n.clone(), if *s == ParamScope::Every { held(n).unwrap_or(ParamScope::Every) } else { s.clone() }));
    Certificate {
        params: params.collect(),
        assumptions: both(&proof.assumptions, &calm.assumptions),
        bounds: both(&proof.bounds, &calm.bounds),
        order: MemoryOrder::Weaker,
        arithmetic: if calm.arithmetic == Arithmetic::Wraps { proof.arithmetic } else { calm.arithmetic },
        outlives_panics: proof.outlives_panics && calm.outlives_panics,
        given: both(&proof.given, &calm.given),
        ..proof.clone()
    }
}
