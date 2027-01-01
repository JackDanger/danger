//! A seeded walk of the local checker's model. Scheduling only chooses a pid and
//! oracle digits. Both shrinking and --trace run those digits through Model::step.
use std::collections::BTreeMap;
use std::io::Write;
use std::path::PathBuf;

use super::{
    ask, faulted, fine, first_broken, take_fault, Invariant, Model, Oracle, Refinement, Status, Step, StepError,
    Successor, Unanswered, NO_SENDER,
};
use crate::oracle::Random;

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
    // As in Successors::next: a backstop for what faults do not cover.
    let stepped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| M::step(&mut next, pid, o)));
    crate::hb::take();
    let status = match stepped {
        Ok(status) => status,
        Err(_) => {
            let message = if faulted() { take_fault().unwrap_or_default() } else { super::PANIC_MESSAGE.with(|m| m.borrow_mut().take()).unwrap_or_default() };
            return Some(Err(StepError::Panic { message, choices: o.choices_made().to_vec() }));
        }
    };
    if o.invalid_choice() {
        let _ = take_fault();
        return None;
    }
    Some(if faulted() {
        Err(StepError::Panic {
            message: take_fault().unwrap_or_default(),
            choices: o.choices_made().to_vec(),
        })
    } else if o.ran_out() {
        Err(StepError::StepLimit)
    } else {
        match status {
            Status::Ran => Ok(Step::Ran(Successor {
                state: Box::new(next),
                sender: NO_SENDER,
                spurious: o.spurious,
            })),
            other => Ok(Step::Stopped(other)),
        }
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
    pinned: bool,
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
fn replays<'a, M: Model>(
    claims: &Claims<M::State>,
    kept: impl Iterator<Item = &'a Move>,
    expected_len: usize,
    failure: &str,
    fuel: &mut usize,
) -> bool {
    let mut state = M::init();
    for (i, m) in kept.enumerate() {
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        let Some(step) = recorded::<M>(&state, m.pid, &m.digits) else {
            return false;
        };
        match advance::<M>(claims, &mut state, m.pid, step) {
            Ok(true) => {}
            Err(Stop::Failure(why)) if why == failure && i + 1 == expected_len => return true,
            _ => return false,
        }
    }
    false
}

fn shrink_steps<M: Model>(claims: &Claims<M::State>, path: &mut Vec<Move>, failure: &str, fuel: &mut usize) {
    let mut width = path.len() / 2;
    while width > 0 && *fuel > 0 {
        let mut start = 0;
        while start + width <= path.len() && *fuel > 0 {
            let kept = path[..start].iter().chain(&path[start + width..]);
            if replays::<M>(claims, kept, path.len() - width, failure, fuel) {
                path.drain(start..start + width);
            } else {
                start += width;
            }
        }
        width /= 2;
    }
}

fn try_choice<M: Model>(
    claims: &Claims<M::State>,
    path: &[Move],
    step_idx: usize,
    digit_idx: usize,
    cand: usize,
    failure: &str,
    fuel: &mut usize,
) -> Option<Vec<usize>> {
    let mut state = M::init();
    for m in &path[..step_idx] {
        if *fuel == 0 {
            return None;
        }
        *fuel -= 1;
        let step = recorded::<M>(&state, m.pid, &m.digits)?;
        if !matches!(advance::<M>(claims, &mut state, m.pid, step), Ok(true)) {
            return None;
        }
    }
    if *fuel == 0 {
        return None;
    }
    *fuel -= 1;
    let mut probe = path[step_idx].digits.clone();
    probe[digit_idx] = cand;
    let mut oracle = Oracle::new(probe.clone());
    let step = take::<M>(&state, path[step_idx].pid, &mut oracle)?;
    let consumed = oracle.choices_made().to_vec();
    if consumed.len() > probe.len() {
        return None;
    }
    let res = advance::<M>(claims, &mut state, path[step_idx].pid, step);
    if step_idx + 1 == path.len() {
        return matches!(res, Err(Stop::Failure(why)) if why == failure).then_some(consumed);
    }
    if !matches!(res, Ok(true)) {
        return None;
    }
    for (offset, m) in path[step_idx + 1..].iter().enumerate() {
        if *fuel == 0 {
            return None;
        }
        *fuel -= 1;
        let step = recorded::<M>(&state, m.pid, &m.digits)?;
        match advance::<M>(claims, &mut state, m.pid, step) {
            Ok(true) => {}
            Err(Stop::Failure(why)) if why == failure && step_idx + 2 + offset == path.len() => {
                return Some(consumed);
            }
            _ => return None,
        }
    }
    None
}

fn shrink_choices<M: Model>(claims: &Claims<M::State>, path: &mut [Move], failure: &str, fuel: &mut usize) -> bool {
    let mut changed = false;
    for step_idx in 0..path.len() {
        if path[step_idx].pinned {
            continue;
        }
        let mut digit_idx = 0;
        while digit_idx < path[step_idx].digits.len() && *fuel > 0 {
            let cur = path[step_idx].digits[digit_idx];
            if cur > 0 {
                let mut hit_small = false;
                for small in [0usize, 1, 2] {
                    if small >= cur || *fuel == 0 {
                        break;
                    }
                    if let Some(new_digits) = try_choice::<M>(claims, path, step_idx, digit_idx, small, failure, fuel) {
                        path[step_idx].digits = new_digits;
                        changed = true;
                        hit_small = true;
                        break;
                    }
                }
                if !hit_small && cur > 3 {
                    let mut lo = 3usize;
                    let mut hi = cur;
                    while lo < hi && *fuel > 0 {
                        let mid = lo + (hi - lo) / 2;
                        if let Some(new_digits) = try_choice::<M>(claims, path, step_idx, digit_idx, mid, failure, fuel) {
                            path[step_idx].digits = new_digits;
                            hi = mid;
                            changed = true;
                        } else {
                            lo = mid + 1;
                        }
                    }
                }
            }
            digit_idx += 1;
        }
    }
    changed
}

fn shrink<M: Model>(claims: &Claims<M::State>, path: &mut Vec<Move>, failure: &str) {
    let mut fuel = 100_000usize;
    shrink_steps::<M>(claims, path, failure, &mut fuel);
    if shrink_choices::<M>(claims, path, failure, &mut fuel) && fuel > 0 {
        shrink_steps::<M>(claims, path, failure, &mut fuel);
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
            let pinned = matches!(forced, Some((_, Some(_))));
            path.push(Move { pid, digits, pinned });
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

#[cfg(test)]
mod tests {
    use super::*;

    struct MultiChoice;

    impl Model for MultiChoice {
        type State = (usize, usize, usize);
        fn init() -> Self::State { (0, 0, 0) }
        fn processes(_: &Self::State) -> usize { 2 }
        fn process_name(pid: usize) -> String { if pid == 0 { "idle" } else { "pick" }.into() }
        fn is_daemon(_: usize) -> bool { false }
        fn is_fair(_: usize) -> bool { true }
        fn is_done(_: &Self::State, _: usize) -> bool { false }
        fn step(s: &mut Self::State, pid: usize, o: &mut Oracle) -> Status {
            if pid == 0 {
                s.2 += 1;
                return Status::Ran;
            }
            s.0 = o.choose(64);
            s.1 = o.choose(64);
            Status::Ran
        }
        fn location(_: &Self::State, _: usize) -> String { String::new() }
        fn describe(_: &Self::State) -> Vec<(String, String)> { Vec::new() }
        fn invariants() -> Vec<Invariant<Self::State>> {
            vec![Invariant {
                name: "ok".into(),
                holds: Box::new(|s| !(s.0 >= 3 && s.1 >= 1)),
            }]
        }
        fn properties() -> Vec<super::super::LeadsTo<Self::State>> { Vec::new() }
        fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }
    }

    struct VarLen;

    impl Model for VarLen {
        type State = bool;
        fn init() -> Self::State { false }
        fn processes(_: &Self::State) -> usize { 1 }
        fn process_name(_: usize) -> String { "act".into() }
        fn is_daemon(_: usize) -> bool { false }
        fn is_fair(_: usize) -> bool { true }
        fn is_done(_: &Self::State, _: usize) -> bool { false }
        fn step(s: &mut Self::State, _: usize, o: &mut Oracle) -> Status {
            let first = o.choose(8);
            if first == 0 {
                *s = true;
            } else {
                let second = o.choose(16);
                *s = second >= 5;
            }
            Status::Ran
        }
        fn location(_: &Self::State, _: usize) -> String { String::new() }
        fn describe(_: &Self::State) -> Vec<(String, String)> { Vec::new() }
        fn invariants() -> Vec<Invariant<Self::State>> {
            vec![Invariant { name: "safe".into(), holds: Box::new(|s| !*s) }]
        }
        fn properties() -> Vec<super::super::LeadsTo<Self::State>> { Vec::new() }
        fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }
    }

    #[test]
    fn shrinks_steps_and_multi_choice_digits_to_minimal_failure() {
        let claims = Claims::of::<MultiChoice>();
        let mut path = vec![
            Move { pid: 0, digits: vec![], pinned: false },
            Move { pid: 0, digits: vec![], pinned: false },
            Move { pid: 1, digits: vec![47, 19], pinned: false },
        ];
        shrink::<MultiChoice>(&claims, &mut path, "INVARIANT VIOLATED: `ok`");
        assert_eq!(path.len(), 1);
        assert_eq!(path[0].pid, 1);
        assert_eq!(path[0].digits, vec![3, 1]);

        let mut pinned_path = vec![Move { pid: 1, digits: vec![47, 19], pinned: true }];
        shrink::<MultiChoice>(&claims, &mut pinned_path, "INVARIANT VIOLATED: `ok`");
        assert_eq!(pinned_path[0].digits, vec![47, 19]);
    }

    #[test]
    fn shrinks_variable_length_choice_prefix() {
        let claims = Claims::of::<VarLen>();
        let mut path = vec![Move { pid: 0, digits: vec![5, 9], pinned: false }];
        shrink::<VarLen>(&claims, &mut path, "INVARIANT VIOLATED: `safe`");
        assert_eq!(path.len(), 1);
        assert_eq!(path[0].digits, vec![0]);
    }
}
