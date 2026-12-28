//! The claims that every program makes, without a declaration: no panic, no overflow, no deadlock
//! and no leak. One induction proves them together with the declared claims, and starts from the
//! facts that proved those.

use std::collections::BTreeMap;

use danger_rt::claims;

use super::super::claims::Subject;
use super::super::{Arithmetic, Certificate, Engine, Finding, MemoryOrder, ParamScope};
use super::eval::Kind;
use super::infer::{self, Gap, Id, Overflow, Plan, Say, Source};
use super::saved::Seeds;
use super::solver::{Halt, Meter, SPENT};
use super::steps::{self, Setup};
use super::term::Terms;
use super::{elsewhere, other_model, stated, Attempts, Job};
use crate::ast::Program;

/// The share of the budget for these claims.
const SHARE: u64 = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum About {
    /// A declared claim, by its number.
    Goal(usize),
    Every(Id),
}

const EVERY: [Id; 3] = [Id::Panic, Id::Overflow, Id::Deadlock];

/// What an attempt found of a claim.
#[derive(Clone, Debug)]
pub(super) struct Answer {
    about: About,
    proof: Result<Covers, Gap>,
    /// A run at other params than the model's shows the gap.
    elsewhere: bool,
}

/// The runs that a proof covers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Covers {
    /// The params held at the model's value.
    held: Vec<String>,
    /// Constraints on the params.
    assumed: Vec<String>,
    /// Limits on the params that the model's values meet.
    bounds: Vec<String>,
    /// The built-in claims it takes for granted.
    given: Vec<Id>,
}

impl Covers {
    fn whole(&self) -> bool {
        self.held.is_empty()
            && self.assumed.is_empty()
            && self.bounds.is_empty()
            && self.given.is_empty()
    }

    fn within(&self, other: &Covers) -> bool {
        let less = |a: &[String], b: &[String]| a.iter().all(|x| b.contains(x));
        less(&other.held, &self.held)
            && less(&other.assumed, &self.assumed)
            && less(&other.bounds, &self.bounds)
            && other.given.iter().all(|g| self.given.contains(g))
    }
}

/// Every answer worth reporting: each proof that covers a run no other does, or else why there is
/// none.
#[derive(Clone, Default)]
pub(super) struct Answers(BTreeMap<About, Vec<Answer>>);

impl Answers {
    pub(super) fn add(&mut self, new: Vec<Answer>) {
        for answer in new {
            let known = self.0.entry(answer.about).or_default();
            match &answer.proof {
                Ok(covers) => {
                    if known
                        .iter()
                        .any(|k| k.proof.as_ref().is_ok_and(|k| covers.within(k)))
                    {
                        continue;
                    }
                    known.retain(|k| k.proof.as_ref().is_ok_and(|k| !k.within(covers)));
                    known.push(answer);
                }
                Err(gap) => {
                    let open = known
                        .iter()
                        .all(|k| k.proof.as_ref().is_err_and(|k| !k.real));
                    if known.is_empty() || (gap.real && open) {
                        *known = vec![answer];
                    }
                }
            }
        }
    }

    fn of(&self, id: Id) -> &[Answer] {
        self.0.get(&About::Every(id)).map_or(&[], Vec::as_slice)
    }

    /// Whether another attempt could add nothing worth its work. With `limited` counters no proof
    /// covers every number of processes.
    fn finished(&self, limited: bool) -> bool {
        EVERY.iter().all(|id| {
            self.of(*id).iter().any(|a| match &a.proof {
                Ok(covers) => {
                    covers.whole() || (limited && covers.given.is_empty() && covers.held.is_empty())
                }
                Err(gap) => gap.real,
            })
        })
    }

    fn overflows(&self) -> bool {
        self.of(Id::Overflow)
            .iter()
            .any(|a| a.proof.as_ref().is_err_and(|gap| gap.real))
    }
}

/// The claims that an attempt proved, and the built-in ones that it did not. Facts, claims and the
/// absence of a panic or overflow hold at a step together, so one proof carries them all. What it
/// leaves open is `given` to the rest.
pub(super) fn answers(
    program: &Program,
    goals: usize,
    system: &steps::System<'_>,
    outcome: &infer::Outcome,
    overflow: Overflow,
) -> Vec<Answer> {
    if outcome.builtins.is_empty() {
        return Vec::new();
    }
    let free = |name: &str| system.params.iter().any(|(n, _, _)| n == name);
    let covers = |id: Option<Id>| {
        let used = [
            (Id::Overflow, Kind::Overflow, overflow == Overflow::Excluded),
            (Id::Panic, Kind::Panic, true),
        ];
        let open = |kind: Kind| outcome.open.iter().any(|(_, k)| *k == kind);
        Covers {
            held: program
                .params
                .iter()
                .map(|p| p.name.clone())
                .filter(|n| !free(n))
                .collect(),
            assumed: system.assumed.clone(),
            bounds: system.bounds.clone(),
            given: used
                .into_iter()
                .filter(|(other, kind, used)| *used && Some(*other) != id && open(*kind))
                .map(|(other, ..)| other)
                .collect(),
        }
    };
    let goals = (0..goals).filter(|g| !outcome.failures.contains_key(g));
    let goals = goals.map(|g| Answer {
        about: About::Goal(g),
        proof: Ok(covers(None)),
        elsewhere: false,
    });
    let every = outcome.builtins.iter().map(|b| Answer {
        about: About::Every(b.id),
        proof: match b.gaps.first() {
            Some(gap) => Err(gap.clone()),
            None if b.trivial => Ok(Covers {
                given: Vec::new(),
                bounds: Vec::new(),
                ..covers(None)
            }),
            None => Ok(covers(Some(b.id))),
        },
        elsewhere: b
            .gaps
            .first()
            .is_some_and(|gap| gap.real && elsewhere(system, &gap.values)),
    });
    goals.chain(every).collect()
}

/// Proves the built-in claims, with witnesses that say which process another waits for.
///
/// Wrapping comes first: such a proof rests on nothing. With narrow counters it covers only so many
/// processes, so there a proof that nothing overflows comes before it. Where an overflow is
/// reachable, a proof up to it could never be settled, so none is tried.
fn beside(all: &mut Attempts<'_, '_>, seeds: Option<&Seeds>) -> Result<Answers, Halt> {
    let mut found = Answers::default();
    let Job {
        program,
        selected,
        budget,
        ..
    } = *all.job;
    all.left = budget / SHARE;
    let partial = || {
        Halt::Failed("the prover reads mailboxes and sets only in part, which can hide a panic, an overflow or a deadlock".into())
    };
    if program.procs.iter().any(|p| p.mailbox.is_some()) {
        return Err(partial());
    }
    let build = |witnesses: bool, terms: &mut Terms| {
        steps::build(
            &Setup {
                program,
                selected,
                pinned: &[],
                offsets: &all.offsets,
                witnesses,
                asked: &[],
                most: None,
                facts: Vec::new(),
            },
            terms,
        )
    };
    let meter = Meter::new(all.left / 4, all.guard);
    let mut terms = Terms::default();
    let system = build(false, &mut terms)?;
    if system.partial() {
        return Err(partial());
    }
    match infer::pumped(&system, terms, &meter) {
        Ok(Some(gap)) => found.add(vec![Answer {
            about: About::Every(Id::Overflow),
            proof: Err(gap),
            elsewhere: false,
        }]),
        Ok(None) | Err(Halt::Work) => {}
        Err(halt) => return Err(halt),
    }
    let narrow = {
        let mut terms = Terms::default();
        let system = build(true, &mut terms)?;
        system
            .witnesses
            .narrow(&system.world, &terms, &system.state)
    };
    all.left -= meter.spent();
    let most = narrow.map(|w| {
        if found.overflows() {
            1 << w
        } else {
            (1 << w) - 1
        }
    });
    let pins = all.pins.params.clone();
    let none: &[String] = &[];
    let mut plan = vec![(none, Overflow::Wraps), (none, Overflow::Excluded)];
    if narrow.is_some() {
        plan.reverse();
    }
    if !pins.is_empty() {
        plan.extend([
            (pins.as_slice(), Overflow::Wraps),
            (&pins, Overflow::Excluded),
        ]);
    }
    let mut last = Err(Halt::Failed(SPENT.into()));
    for (turn, (pinned, overflow)) in plan.into_iter().enumerate() {
        if found.finished(narrow.is_some() && turn > 1)
            || (overflow == Overflow::Excluded && found.overflows())
        {
            continue;
        }
        let meter = Meter::new(all.left / 2, all.guard);
        let source = Source::Witnessed(
            all.helpers.clone(),
            most.filter(|_| overflow == Overflow::Wraps),
        );
        let tried = all.once(
            pinned,
            &Plan {
                source,
                reduce: None,
                say: Say::Steps,
            },
            overflow,
            seeds,
            &meter,
        );
        all.left -= meter.spent();
        match tried {
            Ok(tried) => found.add(tried.answers),
            Err(Halt::Clock) => return Err(Halt::Clock),
            Err(Halt::Work) => {}
            Err(halt) => last = Err(halt),
        }
    }
    if found.0.is_empty() {
        last
    } else {
        Ok(found)
    }
}

/// What to say of the built-in claims once the declared ones are decided, and each proof of a
/// declared one that came with them.
pub(super) fn settle(all: &mut Attempts<'_, '_>, seeds: Option<&Seeds>) -> Vec<Finding> {
    let Job {
        module,
        program,
        selected,
        ..
    } = *all.job;
    all.goals = stated(program);
    all.refuted.clear();
    let (found, halt) = match beside(all, seeds) {
        Ok(found) => (found, Halt::Failed(SPENT.into())),
        Err(halt) => (Answers::default(), halt),
    };
    let mut findings = every(module, program, selected, &found, &halt);
    for (about, answers) in &found.0 {
        let About::Goal(g) = about else { continue };
        let goal = &all.goals[*g];
        if *g >= program.lemmas.len() {
            let kind = if goal.step {
                claims::Kind::Transition
            } else {
                claims::Kind::Invariant
            };
            let proofs = answers.iter().filter_map(|a| a.proof.as_ref().ok());
            findings.extend(proofs.map(|covers| {
                proof(
                    module,
                    program,
                    selected,
                    kind,
                    goal.name,
                    Some(goal.line),
                    covers,
                )
            }));
        }
    }
    findings
}

fn kind(id: Id) -> claims::Kind {
    match id {
        Id::Panic => claims::Kind::Panic,
        Id::Overflow => claims::Kind::Overflow,
        Id::Deadlock => claims::Kind::Deadlock,
    }
}

fn proof(
    module: &str,
    program: &Program,
    variants: &[String],
    kind: claims::Kind,
    id: &str,
    line: Option<u32>,
    covers: &Covers,
) -> Finding {
    let scope = |p: &crate::ast::Param| {
        if covers.held.contains(&p.name) {
            ParamScope::Only(crate::lexer::render(&p.value))
        } else {
            ParamScope::Every
        }
    };
    let ordered = !any_weak(program);
    let certificate = Certificate {
        kind,
        invariant: id.to_owned(),
        engine: Engine::Control,
        variants: variants.to_vec(),
        params: program
            .params
            .iter()
            .map(|p| (p.name.clone(), scope(p)))
            .collect(),
        assumptions: covers.assumed.clone(),
        bounds: covers.bounds.clone(),
        order: if ordered {
            MemoryOrder::SequentiallyConsistent
        } else {
            MemoryOrder::Weaker
        },
        arithmetic: if covers.given.contains(&Id::Overflow) {
            Arithmetic::UntilOverflow
        } else {
            Arithmetic::Wraps
        },
        outlives_panics: !covers.given.contains(&Id::Panic),
        given: Vec::new(),
    };
    let mut text = format!(
        "`{id}`: {}",
        super::super::claims::covers(&certificate, program)
    );
    let given: Vec<String> = covers
        .given
        .iter()
        .map(|g| format!("`{}`", self::kind(*g).slug()))
        .collect();
    if !given.is_empty() {
        text.push_str(&format!(", provided {} holds", given.join(" and ")));
    }
    Finding::pass(module, "induction", line, text).certified(certificate)
}

fn any_weak(program: &Program) -> bool {
    crate::sema::analyze(program).map_or(true, |(symbols, _)| {
        !symbols.weak.is_empty() || !symbols.havoc.is_empty()
    })
}

/// What to say of each built-in claim. `halt` says why one that no attempt answered is open.
pub(super) fn every(
    module: &str,
    program: &Program,
    variants: &[String],
    found: &Answers,
    halt: &Halt,
) -> Vec<Finding> {
    let mut out = Vec::new();
    for id in EVERY {
        let slug = kind(id).slug();
        let open = |gap: &Gap, elsewhere: bool, next: String| {
            let Gap {
                line,
                reason,
                example: stuck,
                ..
            } = gap.clone();
            let run = (gap.real && !gap.pumped).then(|| gap.values.clone());
            Finding::warn(
                module,
                "induction",
                line,
                format!("`{slug}` is not proved: {reason}"),
            )
            .about(Subject {
                kind: kind(id),
                id: slug.into(),
                reason,
                stuck,
                elsewhere,
                run,
                declined: false,
                next,
            })
        };
        if found.of(id).is_empty() {
            let about = Subject {
                kind: kind(id),
                id: slug.into(),
                reason: halt.to_string(),
                stuck: None,
                elsewhere: false,
                run: None,
                declined: true,
                next: String::new(),
            };
            out.push(
                Finding::warn(
                    module,
                    "induction",
                    None,
                    format!("`{slug}` is not proved: {halt}"),
                )
                .about(about),
            );
        }
        for answer in found.of(id) {
            out.push(match &answer.proof {
                Ok(covers) => proof(module, program, variants, kind(id), slug, None, covers),
                Err(gap) => open(
                    gap,
                    answer.elsewhere,
                    if answer.elsewhere {
                        other_model(&gap.values)
                    } else {
                        next(id, gap)
                    },
                ),
            });
        }
    }
    if program.procs.iter().all(|p| p.mailbox.is_none()) && !found.0.is_empty() {
        let covers = Covers {
            held: Vec::new(),
            assumed: Vec::new(),
            bounds: Vec::new(),
            given: Vec::new(),
        };
        out.push(proof(
            module,
            program,
            variants,
            claims::Kind::Leak,
            claims::Kind::Leak.slug(),
            None,
            &covers,
        ));
    }
    out
}

fn next(id: Id, gap: &Gap) -> String {
    let at = gap
        .line
        .map_or_else(|| "the program".to_owned(), |l| format!("line {l}"));
    match (id, gap.real) {
        (_, true) if gap.pumped => "if no run lasts that long, write `accept overflow: \"REASON\";` with the reason".into(),
        (_, true) => format!("fix {at}: with the values shown, the program does this"),
        (Id::Overflow, _) => format!("state what bounds the operands at {at} as a `lemma`"),
        (Id::Panic, _) => format!("state what {at} relies on as a `lemma`"),
        (Id::Deadlock, _) => "state which process can step in the state shown, or why no run reaches it, as a `lemma`".into(),
    }
}
