//! Absence of a counterexample means a total, single-valued, defined
//! execution with the same result and byte memory on the specified domain.
//! Check coverage separately from equality: a missing or overlapping path
//! is an error, even if the remaining paths agree.
use super::abi::Abi;
use super::contract::{Contracts, Spec};
use super::smt::{Checker, Link, Part, Stage};
use super::sym::{Bv, Exit, Mem, State};
use super::{asm_tv, ir_tv, mir_tv};
use crate::program::Program;
mod induction;

pub(super) struct Code<'a> {
    pub abi: Abi,
    pub raw: &'a str,
    pub optimized: &'a str,
    pub assembly: &'a str,
}

// For every valuation the number of active paths is unchanged by
// replacing p∧q and p∧¬q by p (merged_paths in TranslationValidation).
// Only match identical shared subterms. Each occurrence can be paired
// once. Repeated paths must survive to the overlap check, even if one of
// them was buried in a larger decision tree. Order comes from the input,
// never from the pointer identities used as local lookup keys.
fn fold_paths<'a>(paths: impl Iterator<Item = &'a Bv>) -> Vec<&'a Bv> {
    use super::sym::Term;
    use std::collections::HashMap;
    use std::rc::Rc;

    let mut unmatched = HashMap::<_, Vec<usize>>::new();
    let mut kept = Vec::new();
    for mut path in paths {
        while let Term::Op("bvand", args) = &path.0.term {
            let [prefix, test] = args.as_slice() else {
                break;
            };
            // LLVM uses an explicit true guard for an unconditional
            // jump. Remove it before matching siblings (jump_path).
            if test.bits() == 1 && test.constant() == Some(1) {
                path = prefix;
                continue;
            }
            let mut positive = true;
            let mut condition = test;
            while let Term::Op("bvnot", xs) = &condition.0.term {
                positive = !positive;
                condition = &xs[0];
            }
            let key = (Rc::as_ptr(&prefix.0), Rc::as_ptr(&condition.0));
            if let Some(i) = unmatched.get_mut(&(key, !positive)).and_then(Vec::pop) {
                kept[i] = None;
                path = prefix;
            } else {
                unmatched
                    .entry((key, positive))
                    .or_default()
                    .push(kept.len());
                break;
            }
        }
        kept.push(Some(path));
    }
    kept.into_iter().flatten().collect()
}

fn wrong_coverage<'a>(paths: impl Iterator<Item = &'a Bv>) -> Bv {
    let mut covered = Bv::bool(false);
    let mut overlap = Bv::bool(false);
    for path in fold_paths(paths) {
        overlap = overlap.or(&path.and(&covered));
        covered = covered.or(path);
    }
    covered.not().or(&overlap)
}

fn wrong_partition<'a>(states: impl Iterator<Item = &'a State> + Clone) -> Bv {
    let mut bad = wrong_coverage(states.clone().map(|s| &s.path));
    // The reduction is for coverage alone. Check effects and faults of
    // *each* original execution, including both sides of every pair.
    for s in states {
        bad = bad.or(&s.path.and(&s.bad));
    }
    bad
}

// Interleave each vector edge's overlap check with that edge's faults.
// This keeps the branch guards next to their alignment and bounds
// obligations in the arithmetic proof (guard_fault in the AnTT library).
// The final disjunct rejects a missing path, including an empty edge set.
fn wrong_vector_partition<'a>(states: impl Iterator<Item = &'a State>) -> Bv {
    let mut covered = Bv::bool(false);
    let mut bad = Bv::bool(false);
    for s in states {
        bad = bad.or(&s.path.and(&covered.or(&s.bad)));
        covered = covered.or(&s.path);
    }
    bad.or(&covered.not())
}

// Track incomplete paths separately, before the value comparisons. A
// solver witness for one means the lifter cannot validate the function.
// The original safety obligation also retains every one of those paths.
fn modeled<'a>(
    label: &str,
    domain: &Bv,
    states: impl Iterator<Item = &'a State>,
    checker: &mut Checker,
) -> Result<(), String> {
    let mut reasons = std::collections::BTreeMap::<&str, Bv>::new();
    for s in states {
        if let Some(reason) = &s.incomplete {
            reasons
                .entry(reason)
                .and_modify(|p| *p = p.or(&s.path))
                .or_insert_with(|| s.path.clone());
        }
    }
    for (index, (reason, path)) in reasons.into_iter().enumerate() {
        checker.exclude_incomplete(
            &format!("{label}-coverage-{index}"),
            &domain.and(&path),
            reason,
        )?;
    }
    Ok(())
}

fn same_memory(x: &Mem, y: &Mem) -> Bv {
    // For one byte on either side check the actual array equality.
    // AnTT compares the two updated bytes, including the case of writes
    // to different locations that both leave the initial heap intact.
    if x.writes.len().max(y.writes.len()) == 1 {
        return x.array.eqv(&y.array);
    }
    // Equal ordered updates suffice for a packed vector, even with
    // aliasing. Use an arbitrary observation for different lengths.
    if x.writes.len() != y.writes.len() {
        let addr = Bv::var(64, "final-addr");
        return x.load(&addr, 8).eqv(&y.load(&addr, 8));
    }
    x.writes
        .iter()
        .zip(&y.writes)
        .fold(Bv::bool(true), |ok, ((a, b), (c, d))| {
            ok.and(&a.eqv(c)).and(&b.eqv(d))
        })
}

fn scalar(
    spec: &Spec,
    domain: &Bv,
    source: &[Exit],
    target: &[Exit],
    label: &str,
    checker: &mut Checker,
) -> Result<(), String> {
    modeled(
        label,
        domain,
        source.iter().chain(target).map(|e| &e.state),
        checker,
    )?;
    let bad = |rows: &[Exit]| -> Result<Bv, String> {
        let mut b = wrong_partition(rows.iter().map(|e| &e.state));
        for e in rows {
            b = b.or(&e.state.path.and(&spec.post(&e.value)?.not()));
        }
        Ok(b)
    };
    // Under a proved total partition the selected observation is unique.
    // A linear decision list avoids a Cartesian product of branch exits.
    // The free observation address is universally quantified along with
    // the inputs. Equality here compares every byte, including untouched
    // cells, even if the compiler combined, reordered or eliminated stores.
    let address = Bv::var(64, "final-addr");
    let select = |rows: &[Exit]| {
        let mut value = Bv::lit(spec.sig.observation_bits(), 0);
        let mut heap = Mem::input().load(&address, 8);
        for e in rows {
            value = e.state.path.ite(&e.value, &value);
            if !e.state.mem.writes.is_empty() {
                heap = e.state.path.ite(&e.state.mem.load(&address, 8), &heap);
            }
        }
        (value, heap)
    };
    let (a, b) = (select(source), select(target));
    if source.len().max(target.len()) > 12 {
        // Keep proof terms small for a tree of helper calls. Disjointness
        // and totality must hold independently on each side. Each remaining
        // question then only needs the safety facts from its own paths.
        for (side, rows) in [("source", source), ("target", target)] {
            let coverage = wrong_coverage(rows.iter().map(|e| &e.state.path));
            checker.exclude(&format!("{label}-{side}-cover"), &domain.and(&coverage))?;
            for (i, chunk) in rows.chunks(4).enumerate() {
                let mut invalid = Bv::bool(false);
                for e in chunk {
                    let unsafe_path = e.state.bad.or(&spec.post(&e.value)?.not());
                    invalid = invalid.or(&e.state.path.and(&unsafe_path));
                }
                checker.exclude(&format!("{label}-{side}-safety-{i}"), &domain.and(&invalid))?;
            }
        }
        for (i, chunk) in source
            .chunks(if source.len() == target.len() { 2 } else { 4 })
            .enumerate()
        {
            let mut wrong = Bv::bool(false);
            for e in chunk {
                let mut changed = e.value.ne(&b.0);
                let byte = e.state.mem.load(&address, 8);
                if byte != b.1 {
                    changed = changed.or(&byte.ne(&b.1));
                }
                wrong = wrong.or(&e.state.path.and(&changed));
            }
            checker.result(&format!("{label}-result-{i}"), &domain.and(&wrong))?;
        }
        return Ok(());
    }
    let mut mismatch = bad(source)?.or(&bad(target)?).or(&a.0.ne(&b.0));
    if let ([x], [y]) = (source, target)
        && x.state.mem.writes.len().max(y.state.mem.writes.len()) == 1
    {
        // The coverage obligations above force both single paths to run.
        mismatch = mismatch.or(&same_memory(&x.state.mem, &y.state.mem).not());
    } else if a.1 != b.1 {
        mismatch = mismatch.or(&a.1.ne(&b.1));
    }
    checker.result(label, &domain.and(&mismatch))
}

fn trip_hint(spec: &Spec) -> Option<u32> {
    let scalars = spec.facts.param_facts.iter().filter_map(|(_, fact)| {
        if let crate::proofs::ParamFact::Range(range) = fact
            && range.lo >= 0
            && range.hi_incl < i128::from(super::MAX_BACKEDGES)
        {
            u32::try_from(range.hi_incl).ok()
        } else {
            None
        }
    });
    let lengths = spec.comparisons.iter().filter_map(|clause| {
        // One alternative need not bound the length on the entire domain.
        let [[left, op, right]] = clause.as_slice() else {
            return None;
        };
        if !left.starts_with("len") {
            return None;
        }
        let n = right.strip_prefix("const")?.parse::<u32>().ok()?;
        let limit = match op.as_str() {
            "==" | "<=" => n,
            "<" => n.checked_sub(1)?,
            _ => return None,
        };
        (limit < super::MAX_BACKEDGES).then_some(limit)
    });
    scalars.chain(lengths).max()
}

fn needs_more(rows: &[Exit], domain: &Bv) -> Result<bool, String> {
    match rows
        .iter()
        .filter(|e| e.state.incomplete.is_some())
        .map(|e| e.state.path.clone())
        .reduce(|a, b| a.or(&b))
    {
        Some(path) => super::smt::might_reach(&domain.and(&path)),
        None => Ok(false),
    }
}

// A contract bound can hint at a trip count. The loop may be unrelated
// to that input or may take additional iterations. In that case retry
// with the full expansion budget. Always retain the residual paths so
// modeled(), wrong_partition() and the independent checker exclude them.
fn expand(
    spec: &Spec,
    domain: &Bv,
    lift: impl Fn(u32) -> Result<Vec<Exit>, String>,
) -> Result<Vec<Exit>, String> {
    if let Some(limit) = trip_hint(spec) {
        let rows = lift(limit)?;
        if needs_more(&rows, domain)? {
            return lift(super::MAX_BACKEDGES);
        }
        return Ok(rows);
    }
    lift(super::MAX_BACKEDGES)
}

pub(super) fn obligations(
    program: &Program,
    contracts: &Contracts,
    spec: &Spec,
    code: &Code<'_>,
    recorded: Option<Vec<u128>>,
) -> Result<Checker, String> {
    let mut checker = Checker::pending();
    let sig = &spec.sig;
    let args = sig.args();
    let domain = spec.domain(&args)?;
    let sample = if let Some(sample) = recorded {
        sample
    } else if spec.comparisons.is_empty() {
        spec.sample()
    } else {
        super::smt::propose_sample(&domain, &args)?
    };
    checker.domain(&domain, &sample)?;
    let Abi { target, darwin } = code.abi;
    // A bounded memory loop can carry arbitrary state. Prefer ordinary
    // symbolic execution if the MIR residual really is unreachable.
    // A small unrelated argument must not disable slice induction.
    let mut bounded_mir = None;
    if spec
        .sig
        .params
        .iter()
        .any(|p| matches!(p, super::sym::Param::Ptr { .. }))
        && let Some(limit) = trip_hint(spec)
        && let Ok(rows) = mir_tv::lift(program, contracts, spec, &args, limit)
        && !needs_more(&rows, &domain)?
    {
        bounded_mir = Some(rows);
    }
    let segments = if bounded_mir.is_some() {
        None
    } else {
        mir_tv::segments(program, contracts, spec, &args)?
    };
    if let Some((plan, mir)) = segments {
        let raw = ir_tv::segments(code.raw, sig, &args, target, darwin, &plan)?;
        let opt = ir_tv::segments(code.optimized, sig, &args, target, darwin, &plan)?;
        let machine = asm_tv::segments(code.assembly, sig, &args, target, darwin, &plan)?;
        let proof = induction::Simulation::new(spec, &plan, &mir, &domain, &args)?;
        let stages = [&mir, &raw, &opt, &machine];
        checker.induction(stages.map(|s| s.bodies.iter().map(|b| b.width).collect()));
        for (stage, segments) in Stage::ALL.into_iter().zip(stages) {
            proof.verify(stage, segments, &mut checker)?;
        }
    } else {
        let mir = match bounded_mir {
            Some(rows) => rows,
            None => expand(spec, &domain, |k| {
                mir_tv::lift(program, contracts, spec, &args, k)
            })?,
        };
        let raw = expand(spec, &domain, |k| {
            ir_tv::lift_bounded(code.raw, sig, &args, target, darwin, k)
        })?;
        checker.at(Part::Compare(Link::Lower), |c| {
            scalar(spec, &domain, &mir, &raw, Link::Lower.name(), c)
        })?;
        backend(spec, code, &raw, &domain, &args, &mut checker)?;
    }
    Ok(checker)
}

pub(super) fn standalone(spec: &Spec, code: &Code<'_>) -> Result<Checker, String> {
    let mut checker = Checker::standalone();
    let args = spec.sig.args();
    let domain = spec.domain(&args)?;
    checker.domain(&domain, &spec.sample())?;
    let raw = expand(spec, &domain, |k| {
        ir_tv::lift_bounded(
            code.raw,
            &spec.sig,
            &args,
            code.abi.target,
            code.abi.darwin,
            k,
        )
    })?;
    backend(spec, code, &raw, &domain, &args, &mut checker)?;
    checker.ir_links()?;
    Ok(checker)
}

fn backend(
    spec: &Spec,
    code: &Code<'_>,
    raw: &[Exit],
    domain: &Bv,
    args: &[Bv],
    checker: &mut Checker,
) -> Result<(), String> {
    let sig = &spec.sig;
    let Abi { target, darwin } = code.abi;
    let opt = expand(spec, domain, |k| {
        ir_tv::lift_bounded(code.optimized, sig, args, target, darwin, k)
    })?;
    checker.at(Part::Compare(Link::Optimize), |c| {
        scalar(spec, domain, raw, &opt, Link::Optimize.name(), c)
    })?;
    let mut machine = expand(spec, domain, |k| {
        asm_tv::lift_bounded(code.assembly, sig, args, target, darwin, k)
    })?;
    checker.at(Part::Compare(Link::Emit), |c| {
        asm_tv::normalize(&mut machine, c)?;
        scalar(spec, domain, &opt, &machine, Link::Emit.name(), c)
    })?;
    Ok(())
}

#[cfg(test)]
mod tests;
