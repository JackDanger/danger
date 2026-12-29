//! A seeded walk of the local checker's model. Scheduling only chooses a pid and
//! oracle digits. Both shrinking and --trace run those digits through Model::step.
use std::collections::BTreeMap;
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::PathBuf;

use super::{
    ask, fine, first_broken, Invariant, Model, Oracle, Refinement, Status, Step, StepError,
    StepLimit, Successor, Unanswered, NO_SENDER, PANIC_MESSAGE,
};
use crate::oracle::{InvalidChoice, Random};

struct Fault {
    name: String,
    digits: Option<Vec<usize>>,
}

pub struct Config {
    seed: u64,
    seeds: u64,
    steps: usize,
    faults: BTreeMap<usize, Fault>,
    output: Option<PathBuf>,
}

impl Config {
    pub fn parse(mut args: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut config = Self {
            seed: 0,
            seeds: 1,
            steps: 1000,
            faults: BTreeMap::new(),
            output: None,
        };
        while let Some(flag) = args.next() {
            let arg = args.next().ok_or_else(|| format!("{flag} needs a value"))?;
            match flag.as_str() {
                "--seed" => {
                    config.seed = arg
                        .parse()
                        .map_err(|_| "--seed needs an unsigned 64-bit integer")?
                }
                "--seeds" => {
                    config.seeds = arg
                        .parse()
                        .ok()
                        .filter(|n| *n > 0)
                        .ok_or("--seeds needs a positive integer")?
                }
                "--steps" => {
                    config.steps = arg
                        .parse()
                        .ok()
                        .filter(|n| *n > 0)
                        .ok_or("--steps needs a positive integer")?
                }
                "--write-trace" => config.output = Some(arg.into()),
                "--fault" => {
                    let (at, name) = arg.split_once(':').ok_or("--fault takes STEP:PROCESS")?;
                    let (name, digits) = match name.split_once('=') {
                        Some((name, choices)) => {
                            let digits = choices
                                .split(',')
                                .map(str::parse)
                                .collect::<Result<Vec<usize>, _>>()
                                .map_err(|_| "--fault choices must be comma-separated nonnegative indices")?;
                            (name, Some(digits))
                        }
                        None => (name, None),
                    };
                    let at = at
                        .parse()
                        .ok()
                        .filter(|n| *n > 0 && !name.is_empty())
                        .ok_or("--fault takes STEP:PROCESS, counting from 1")?;
                    let fault = Fault { name: name.to_owned(), digits };
                    if config.faults.insert(at, fault).is_some() {
                        return Err(format!("two faults at step {at}"));
                    }
                }
                _ => return Err(format!("unknown simulation option {flag}")),
            }
        }
        if config.seed.checked_add(config.seeds - 1).is_none() {
            return Err("the requested seed range exceeds u64".into());
        }
        if config.faults.keys().any(|&n| n > config.steps) {
            return Err("a --fault is past --steps".into());
        }
        Ok(config)
    }
}

/// A single step, even if a choose() spans all 64-bit indices. None means the
/// recorded digits cannot be consumed exactly on this path.
pub(crate) fn take<M: Model>(
    state: &M::State,
    pid: usize,
    o: &mut Oracle,
) -> Option<Result<Step<M::State>, StepError>> {
    let mut next = state.clone();
    let ran = catch_unwind(AssertUnwindSafe(|| M::step(&mut next, pid, o)));
    crate::hb::take();
    Some(match ran {
        Ok(Status::Ran) => Ok(Step::Ran(Successor {
            state: Box::new(next),
            sender: NO_SENDER,
            spurious: o.spurious,
        })),
        Ok(other) => Ok(Step::Stopped(other)),
        Err(e) if e.is::<InvalidChoice>() => return None,
        Err(e) if e.is::<StepLimit>() => Err(StepError::StepLimit),
        Err(_) => Err(StepError::Panic {
            message: PANIC_MESSAGE
                .with(|m| m.borrow_mut().take())
                .unwrap_or_default(),
            choices: o.choices_made().to_vec(),
        }),
    })
}

pub(crate) fn recorded<M: Model>(
    state: &M::State,
    pid: usize,
    digits: &[usize],
) -> Option<Result<Step<M::State>, StepError>> {
    let mut oracle = Oracle::new(digits.to_vec());
    let result = take::<M>(state, pid, &mut oracle)?;
    (oracle.choices_made() == digits).then_some(result)
}

struct Move {
    pid: usize,
    digits: Vec<usize>,
}

pub(crate) struct Claims<S> {
    bounds: Vec<Invariant<S>>,
    invariants: Vec<Invariant<S>>,
    edges: Vec<Box<dyn Refinement<S>>>,
}

pub(crate) enum Stop {
    Failure(String),
    Outside,
    Limit,
}

impl From<Unanswered> for Stop {
    fn from(why: Unanswered) -> Self {
        Self::Failure(format!(
            "PANIC in {} `{}`: {}",
            why.kind, why.name, why.message
        ))
    }
}

impl<S> Claims<S> {
    pub(crate) fn of<M: Model<State = S>>() -> Self {
        Self {
            bounds: M::constraints(),
            invariants: M::invariants(),
            edges: M::refinements(),
        }
    }

    pub(crate) fn judge(&self, from: Option<&S>, state: &S) -> Result<(), Stop> {
        if from.is_some() && first_broken("constraint", &self.bounds, state)?.is_some() {
            return Err(Stop::Outside);
        }
        for edge in &self.edges {
            if let Err(why) = ask(edge.noun(), edge.name(), || match from {
                Some(before) => edge.check_step(before, state),
                None => edge.check_init(state),
            })? {
                return Err(Stop::Failure(format!(
                    "{} VIOLATED: `{}`: {why}",
                    edge.kind(),
                    edge.name()
                )));
            }
        }
        if let Some(i) = first_broken("invariant", &self.invariants, state)? {
            return Err(Stop::Failure(format!("INVARIANT VIOLATED: `{}`", i.name)));
        }
        Ok(())
    }
}

fn advance<M: Model>(
    claims: &Claims<M::State>,
    state: &mut M::State,
    pid: usize,
    result: Result<Step<M::State>, StepError>,
) -> Result<bool, Stop> {
    match result {
        Ok(Step::Ran(next)) => {
            claims.judge(Some(state), &next.state)?;
            *state = *next.state;
            Ok(true)
        }
        Ok(Step::Stopped(_)) => Ok(false),
        Err(StepError::StepLimit) => Err(Stop::Limit),
        Err(StepError::Panic { message, .. }) => Err(Stop::Failure(format!(
            "PANIC in {} at {}: {message}",
            M::process_name(pid),
            M::location(state, pid)
        ))),
    }
}

// Delete chunks only if the remaining choices are legal from init and the
// same failure occurs on the final move. Bound the work on deep failures.
fn shrink<M: Model>(claims: &Claims<M::State>, path: &mut Vec<Move>, failure: &str) {
    let mut width = path.len() / 2;
    let mut fuel = 100_000usize;
    while width > 0 {
        let mut start = 0;
        while start + width <= path.len() {
            let mut state = M::init();
            let kept = path[..start].iter().chain(&path[start + width..]);
            let mut shorter = false;
            for (i, m) in kept.enumerate() {
                if fuel == 0 {
                    return;
                }
                fuel -= 1;
                let Some(step) = recorded::<M>(&state, m.pid, &m.digits) else {
                    break;
                };
                match advance::<M>(claims, &mut state, m.pid, step) {
                    Ok(true) => {}
                    Err(Stop::Failure(why)) if why == failure && i + 1 == path.len() - width => {
                        shorter = true;
                        break;
                    }
                    _ => break,
                }
            }
            if shorter {
                path.drain(start..start + width);
            } else {
                start += width;
            }
        }
        width /= 2;
    }
}

fn walk<M: Model>(config: &Config, path: &mut Vec<Move>) -> Result<Option<Stop>, String> {
    let mut state = M::init();
    let count = M::processes(&state);
    let mut faults = BTreeMap::new();
    for (&at, Fault { name, digits }) in &config.faults {
        let pid = (0..count)
            .find(|&p| M::process_name(p) == *name)
            .ok_or_else(|| format!("unknown fault process or action `{name}`"))?;
        faults.insert(at, (pid, digits.as_deref()));
    }
    let mut order: Vec<_> = (0..count)
        .filter(|p| !faults.values().any(|(q, _)| q == p))
        .collect();
    let claims = Claims::of::<M>();
    if let Err(stop) = claims.judge(None, &state) {
        return Ok(Some(stop));
    }
    let mut rng = Random(config.seed);
    for n in 1..=config.steps {
        let forced = faults.get(&n);
        let mut moved = false;
        for i in 0..forced.map_or(order.len(), |_| 1) {
            let pid = match forced {
                Some(&(pid, _)) => pid,
                None => {
                    let j = i + rng.index(order.len() - i);
                    order.swap(i, j);
                    order[i]
                }
            };
            // Consume one draw even for a pinned choice. Replacing one sampled
            // fault with its recorded digits keeps the subsequent RNG stream.
            let seed = rng.next();
            let (step, digits) = if let Some((_, Some(digits))) = forced {
                let step = recorded::<M>(&state, pid, digits).ok_or_else(|| {
                    format!("seed {}, step {n}: --fault choices do not match `{}`", config.seed, M::process_name(pid))
                })?;
                (step, digits.to_vec())
            } else {
                let mut oracle = Oracle::sampled(seed);
                let step = take::<M>(&state, pid, &mut oracle).expect("a sampled choice is in range");
                (step, oracle.choices_made().to_vec())
            };
            let answer = advance::<M>(&claims, &mut state, pid, step);
            if matches!(answer, Ok(false)) {
                continue;
            }
            path.push(Move { pid, digits });
            if let Err(stop) = answer {
                if let Stop::Failure(why) = &stop {
                    shrink::<M>(&claims, path, why);
                    println!("Found at step {n}, reduced to {} steps.", path.len());
                }
                return Ok(Some(stop));
            }
            moved = true;
            break;
        }
        if !moved {
            if config.seeds == 1 {
                println!("No sampled move at step {n}.");
            }
            break;
        }
    }
    Ok(None)
}

fn save<M: Model>(config: &Config, path: &[Move]) -> std::io::Result<()> {
    let Some(output) = &config.output else {
        return Ok(());
    };
    let mut file = std::io::BufWriter::new(std::fs::File::create_new(output)?);
    let mode = if fine() { "fine" } else { "coarse" };
    writeln!(
        file,
        "{{\"description\":\"sim seed {}\",\"mode\":\"{mode}\",\"steps\":[",
        config.seed
    )?;
    let count = path.iter().map(|m| m.pid + 1).max().unwrap_or(0);
    let names = crate::trace::process_ids::<M>(count);
    for (i, m) in path.iter().enumerate() {
        let comma = if i == 0 { "" } else { "," };
        // Generated process/action names are identifiers, optionally indexed.
        // Keep the numeric fallback for arbitrary external Model names.
        let name = M::process_name(m.pid);
        let reference = if names.get(&name) == Some(&m.pid) && name.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '[' | ']')) {
            format!("\"{name}\"")
        } else {
            m.pid.to_string()
        };
        writeln!(file, "{comma}{{\"proc\":{reference},\"choices\":{:?}}}", m.digits)?;
    }
    writeln!(file, "]}}")?;
    file.flush()
}

pub(super) fn run<M: Model>(name: &str, mut config: Config) -> ! {
    let first = config.seed;
    let last = first + (config.seeds - 1);
    let range = if config.seeds == 1 { format!("seed {first}") } else { format!("seeds {first}..={last}") };
    println!("danger sim {name} · {range} · up to {} steps per seed · sampled safety only", config.steps);
    let mut path = Vec::new();
    let mut failed = false;
    let mut outside = 0u64;
    let mut limited = 0u64;
    for seed in first..=last {
        config.seed = seed;
        path.clear();
        match walk::<M>(&config, &mut path) {
            Err(why) => {
                eprintln!("error: {why}");
                std::process::exit(4)
            }
            Ok(Some(Stop::Failure(why))) => {
                println!("Failing seed: {seed}");
                for (i, m) in path.iter().enumerate() {
                    println!("  {}. {} {:?}", i + 1, M::process_name(m.pid), m.digits);
                }
                println!("{why}");
                failed = true;
                break;
            }
            Ok(Some(Stop::Outside)) => outside += 1,
            Ok(Some(Stop::Limit)) => limited += 1,
            Ok(None) => {}
        }
    }
    if !failed {
        if outside > 0 {
            println!("Walks stopped by a model constraint: {outside}");
        }
        if limited > 0 {
            println!("Walks stopped by the local step limit: {limited}");
        }
        let sampled = if config.seeds == 1 {
            format!("{} sampled steps", path.len())
        } else {
            format!("{} seeds", config.seeds)
        };
        println!("INCONCLUSIVE after {sampled}. Use danger check for exhaustive verification.");
    }
    if let Some(output) = &config.output {
        if let Err(e) = save::<M>(&config, &path) {
            eprintln!("error: cannot write {}: {e}", output.display());
            std::process::exit(4)
        }
        println!(
            "Replay with danger check and the same model options plus --trace {}",
            output.display()
        );
    }
    std::process::exit(if failed { 1 } else { 2 })
}
