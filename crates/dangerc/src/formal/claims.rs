//! What the prover's findings say of each claim.
//!
//! A [`Certificate`] becomes a `proved` answer no wider than its fields allow. A field that no
//! scope can express turns the proof down, so nothing a proof rests on is lost on the way.

use std::collections::{BTreeMap, BTreeSet};

use danger_rt::claims::{Cause, Claim, Kind, Scope, Status};

use super::{Arithmetic, Certificate, Engine, Finding, MemoryOrder, ParamScope, Severity};
use crate::ast::{Program, SharedKind};

/// Which claim a finding answers, for a finding without a certificate.
#[derive(Debug, Clone)]
pub struct Subject {
    pub kind: Kind,
    pub id: String,
    pub reason: String,
    /// The step the proof could not get past, which the program may never take.
    pub stuck: Option<String>,
    /// The prover came to `stuck` by a run, at values of the params other than the model's.
    pub elsewhere: bool,
    /// The values of the params in the run that the prover found, if it found one.
    pub run: Option<Vec<(String, u64)>>,
    /// The processes that take the steps of that run, in order, if they are known.
    pub movers: Vec<String>,
    /// The program's own steps took that run, one by one.
    pub taken: bool,
    /// The prover does not read the program, or ran out of work: it says nothing of the claim.
    pub declined: bool,
    /// Typed cause when Z3 gave up or spent its work limit.
    pub cause: Option<Cause>,
    /// Optional concrete counterexample trace (e.g. from an SMT contract refutation).
    pub trace: Option<String>,
    pub next: String,
}

/// Whether the model states each of `bounds`, rather than the prover.
pub(crate) fn are_stated(program: &Program, bounds: &[String]) -> bool {
    let stated: BTreeSet<String> = program.models.iter().filter(|m| m.name.is_none()).flat_map(|m| &m.constraints).map(|c| crate::lexer::render(c)).collect();
    bounds.iter().all(|b| stated.contains(b))
}

/// The `proved` status that `proof` supports for the selected variants of `program`, or why it
/// supports none.
pub(crate) fn status(proof: &Certificate, program: &Program, variants: &[String]) -> Result<Status, String> {
    let set = |all: &[String]| all.iter().cloned().collect::<BTreeSet<_>>();
    if set(&proof.variants) != set(variants) {
        return Err("the proof is of other variants than this run selects".into());
    }
    if proof.order == MemoryOrder::Weaker && proof.engine == Engine::Locations {
        return Err("the proof follows sequentially consistent runs, and an access here is weaker than `seqcst`".into());
    }
    if let Some(limit) = program.discipline.unheard.iter().find(|u| u.claim == proof.invariant) {
        return Err(format!("{}. To settle it, {}", limit.why, limit.next));
    }
    let mut given = BTreeSet::new();
    match proof.arithmetic {
        Arithmetic::Wraps => {}
        Arithmetic::UntilOverflow | Arithmetic::Unbounded => {
            given.insert(Kind::Overflow.slug().to_owned());
        }
    }
    if !proof.outlives_panics {
        given.insert(Kind::Panic.slug().to_owned());
    }
    given.extend(proof.given.iter().cloned());
    let free = |name: &str| proof.params.iter().any(|(n, scope)| n == name && *scope == ParamScope::Every);
    let scope = if !proof.assumptions.is_empty() {
        Scope::Constrained
    } else if !program.params.iter().all(|p| free(&p.name)) {
        Scope::Model
    } else if proof.bounds.is_empty() {
        Scope::Every
    } else if are_stated(program, &proof.bounds) {
        Scope::Limited
    } else {
        Scope::Capped
    };
    Ok(Status::Proved { scope, given })
}

/// Says of each proof of a claim in `Discipline::unheard` that it does not settle the claim.
pub(crate) fn left_open(findings: &mut [Finding], program: &Program) {
    for finding in findings {
        let proved = finding.certificate.as_ref().map(|c| c.invariant.as_str());
        if let Some(limit) = program.discipline.unheard.iter().find(|u| proved == Some(u.claim.as_str())) {
            finding.severity = Severity::Info;
            finding.message = format!("invariant `{}` is undecided: {}", limit.claim, limit.why);
        }
    }
}

/// What comes before the params in the reason of a claim that a search settled for every value of them.
pub(crate) const FOR: &str = ", for every value of ";

/// What comes before the limits on the params in the reason of a claim.
pub(crate) const WHERE: &str = ", for every value of the params where ";

pub(super) fn covers(proof: &Certificate, program: &Program) -> String {
    let mut out = "proved for runs of every length".to_owned();
    let held: Vec<String> = program
        .params
        .iter()
        .filter_map(|p| match proof.params.iter().find(|(n, _)| *n == p.name) {
            Some((_, ParamScope::Every)) => None,
            Some((_, ParamScope::Only(value))) => Some(format!("{} = {value}", p.name)),
            None => Some(format!("the model's {}", p.name)),
        })
        .collect();
    if !held.is_empty() {
        out.push_str(&format!(", only with {}", held.join(" and ")));
    }
    if !proof.assumptions.is_empty() {
        out.push_str(&format!(", only where {}", proof.assumptions.join(" and ")));
    }
    if !proof.bounds.is_empty() {
        if held.is_empty() {
            out.push_str(&format!("{WHERE}{}", proof.bounds.join(" and ")));
        } else {
            out.push_str(&format!(", where {}", proof.bounds.join(" and ")));
        }
    }
    if proof.order == MemoryOrder::Weaker {
        out.push_str(", whatever value a read weaker than `seqcst` returns");
    }
    if proof.arithmetic == Arithmetic::UntilOverflow {
        out.push_str(", up to the first integer overflow");
    }
    if !proof.outlives_panics {
        out.push_str(", up to the first panic");
    }
    out
}

/// Whether the scalar engines follow the steps of `program`: they join a release of a lock and a message
/// to the step before it, which is what `--fine` is there to test.
pub(crate) fn follows_steps(program: &Program) -> bool {
    !program.fine || !program.shared.iter().any(|s| matches!(s.kind, SharedKind::Mutex { .. })) && program.procs.iter().all(|p| p.mailbox.is_none())
}

/// Runs what the prover calls a run, with the explorer, which shares none of the prover's code for a
/// step. What it does not reach is no run. A check searches the model's own values anyway, and a run
/// found there outranks what this says.
pub(crate) fn confirm(findings: &mut [Finding], source: &crate::Source, inv: &crate::Invocation) {
    let mut known = BTreeMap::new();
    let mut runs = 0;
    for finding in findings {
        let Some(about) = finding.subject.as_mut() else { continue };
        let Some(values) = about.run.clone() else { continue };
        // The run's own steps are the shortest way to it, however deep it lies.
        if !about.movers.is_empty() && crate::search::replays(source, inv, &values, &about.movers, &about.id) {
            about.taken = true;
            if about.elsewhere {
                about.reason.push_str(", with other values of the params than the model's");
            }
            continue;
        }
        let alone = values.iter().any(|(_, v)| *v > crate::search::LARGE).then(|| about.id.clone());
        let broken = known.entry((values.clone(), alone)).or_insert_with(|| {
            if inv.command == "check" && !about.elsewhere {
                return Ok(Vec::new());
            }
            runs += 1;
            if runs > RUNS {
                return Err(format!("only {RUNS} such runs are tried at a time. Fix those first"));
            }
            crate::search::broken_at(source, inv, &values, None, Some(&about.id))
        });
        let why = match broken {
            Ok(broken) if broken.contains(&about.id) => {
                if about.elsewhere {
                    about.reason.push_str(", with other values of the params than the model's");
                }
                continue;
            }
            Ok(_) if inv.command == "check" && !about.elsewhere => "the search did not reach it".to_owned(),
            Ok(_) => unreached(),
            Err(why) => why.clone(),
        };
        let with: Vec<String> = values.iter().map(|(name, v)| format!("{name} = {v}")).collect();
        let with = if with.is_empty() { String::new() } else { format!(" with {}", with.join(", ")) };
        let reason = format!("the prover names a run that breaks it{with}, but {why}, so it is not known to be one");
        let next = if about.elsewhere { about.next.clone() } else { format!("check again with --max-states {}", 100 * crate::search::AGAIN) };
        finding.message = finding.message.replacen(&about.reason, &reason, 1).replacen(&about.next, &next, 1);
        (about.reason, about.next, about.run) = (reason, next, None);
    }
}

/// How many runs the explorer repeats, each of which compiles a checker.
const RUNS: usize = 8;

fn unreached() -> String {
    format!("a search of up to {} states there did not reach it", crate::search::AGAIN)
}

/// Whether the explorer finds a run with `values` that contradicts `fact`, or why it found none.
pub(crate) fn contradicts(source: &crate::Source, inv: &crate::Invocation, values: &[(String, u64)], fact: Option<&crate::ast::Tokens>) -> Result<(), String> {
    let fact = fact.ok_or("it names a fact that was not suggested")?;
    let broken = crate::search::broken_at(source, inv, values, Some(fact), None)?;
    if broken.iter().any(|id| id == crate::search::SUGGESTED) { Ok(()) } else { Err(unreached()) }
}

/// The prover's answers. Findings that name no claim say nothing about any.
pub(crate) fn answers(findings: &[Finding], program: &Program, variants: &[String]) -> Vec<Claim> {
    let mut out = Vec::new();
    for finding in findings {
        if let Some(proof) = &finding.certificate {
            let (status, reason) = match status(proof, program, variants) {
                Ok(status) => (status, covers(proof, program)),
                Err(why) => (Status::Unchecked, why),
            };
            out.push(Claim {
                kind: proof.kind,
                id: proof.invariant.clone(),
                line: finding.line,
                status,
                reason,
                cause: None,
                next: String::new(),
                accepted: None,
            });
        } else if let (Some(about), Severity::Error | Severity::Warning) = (&finding.subject, finding.severity) {
            let (status, reason) = if about.declined {
                (Status::Unchecked, format!("the prover declined: {}", about.reason))
            } else if about.taken && !about.elsewhere {
                (Status::Broken { trace: about.trace.clone() }, about.reason.clone())
            } else {
                (Status::Unproved { stuck: about.stuck.clone(), elsewhere: about.elsewhere }, about.reason.clone())
            };
            out.push(Claim {
                kind: about.kind,
                id: about.id.clone(),
                line: finding.line,
                status,
                reason,
                cause: about.cause,
                next: about.next.clone(),
                accepted: None,
            });
        }
    }
    // A refusal of the whole program is an answer of a kind for each claim the prover is for.
    let refusals: Vec<&str> = findings
        .iter()
        .filter(|f| f.severity == Severity::Error && f.analysis == "unbounded" && f.subject.is_none())
        .map(|f| f.message.as_str())
        .collect();
    let declared = [(Kind::Invariant, &program.invariants), (Kind::Transition, &program.transitions)];
    for (kind, claim) in declared.into_iter().flat_map(|(kind, list)| list.iter().map(move |c| (kind, c))) {
        if !refusals.is_empty() && !out.iter().any(|c| c.id == claim.name) {
            out.push(Claim {
                kind,
                id: claim.name.clone(),
                line: claim.expr.first().map(|t| t.line),
                status: Status::Unchecked,
                reason: format!("the prover declined: {}", refusals.join("; ")),
                cause: None,
                next: String::new(),
                accepted: None,
            });
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn program(source: &str) -> Program {
        crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap()
    }

    fn whole() -> Certificate {
        Certificate {
            kind: Kind::Invariant,
            invariant: "i".into(),
            engine: Engine::Control,
            variants: Vec::new(),
            params: vec![("N".into(), ParamScope::Every)],
            assumptions: Vec::new(),
            bounds: Vec::new(),
            order: MemoryOrder::SequentiallyConsistent,
            arithmetic: Arithmetic::Wraps,
            outlives_panics: true,
            given: Vec::new(),
        }
    }

    fn proved(proof: &Certificate) -> (Scope, Vec<String>) {
        match status(proof, &program("param N: u8 = 4;"), &[]) {
            Ok(Status::Proved { scope, given }) => (scope, given.into_iter().collect()),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn every_field_of_a_certificate_narrows_the_claim_or_turns_it_down() {
        let given = |c: &Certificate| proved(c).1;
        assert_eq!(proved(&whole()), (Scope::Every, Vec::new()));
        assert_eq!(given(&Certificate { arithmetic: Arithmetic::UntilOverflow, ..whole() }), ["overflow"]);
        assert_eq!(given(&Certificate { arithmetic: Arithmetic::Unbounded, ..whole() }), ["overflow"]);
        assert_eq!(given(&Certificate { outlives_panics: false, ..whole() }), ["panic"]);
        assert_eq!(given(&Certificate { given: vec!["other".into()], ..whole() }), ["other"]);
        let held = Certificate { params: vec![("N".into(), ParamScope::Only("2".into()))], ..whole() };
        assert_eq!(proved(&held).0, Scope::Model);
        assert_eq!(proved(&Certificate { params: Vec::new(), ..whole() }).0, Scope::Model, "a param the proof does not mention");
        assert_eq!(proved(&Certificate { assumptions: vec!["N <= 5".into()], ..whole() }).0, Scope::Constrained);
        let bounded = Certificate { bounds: vec!["N <= 9".into()], ..whole() };
        assert_eq!(proved(&bounded).0, Scope::Capped, "a limit that the prover chose");
        let stated = program("param N: u64 = 2;\nmodel { constraint N <= 9; }\nshared x: u64 = 0;\nproc p { store x = N; }\n");
        assert!(matches!(status(&bounded, &stated, &[]), Ok(Status::Proved { scope: Scope::Limited, .. })));
        assert_eq!(proved(&Certificate { bounds: vec!["N <= 9".into()], ..held }).0, Scope::Model);
        let other = Certificate { variants: vec!["bug".into()], ..whole() };
        assert!(status(&other, &program(""), &[]).is_err());
        let weak = Certificate { order: MemoryOrder::Weaker, ..whole() };
        assert!(covers(&weak, &program("")).contains("weaker than `seqcst`"));
        assert!(status(&Certificate { engine: Engine::Locations, ..weak }, &program(""), &[]).is_err());
    }

    #[test]
    fn a_failed_proof_carries_its_stuck_step_and_an_unnamed_finding_answers_nothing() {
        let subject = Subject { kind: Kind::Invariant, id: "i".into(), reason: "r".into(), stuck: Some("s".into()), elsewhere: false, run: None, movers: Vec::new(), taken: false, declined: false, cause: None, trace: None, next: "n".into() };
        let declined = Finding::warn("m", "induction", None, "long").about(Subject { declined: true, ..subject.clone() });
        let failed = Finding::error("m", "unbounded", Some(3), "long").about(subject);
        let all = answers(&[failed, Finding::pass("m", "scope", None, "x")], &program(""), &[]);
        assert_eq!(all.len(), 1);
        assert_eq!((all[0].line, all[0].status.clone()), (Some(3), Status::Unproved { stuck: Some("s".into()), elsewhere: false }));
        let all = answers(&[declined], &program(""), &[]);
        assert_eq!((all[0].status.clone(), all[0].reason.as_str()), (Status::Unchecked, "the prover declined: r"));
    }
}
