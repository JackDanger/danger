//! The words of a report, which are the same for every model.

macro_rules! say {
    ($($text:tt)*) => {
        tell(format_args!($($text)*))
    };
}

use super::{evidence, tell, Duration, STEP_FUEL};

#[inline(never)]
pub fn listed(names: &[String]) -> String {
    names.join(", ")
}

#[inline(never)]
pub fn false_at_first(name: &str) {
    say!("\nINVARIANT VIOLATED: `{name}` fails in the initial state");
    say!("  It is false before any process moves: check the initial values of the shared and aux state it reads.");
}

#[inline(never)]
pub fn unmapped_at_first(kind: &str, name: &str, why: &str) {
    say!("\n{kind} VIOLATED: `{name}`: {why}");
    say!("  The mapping fails before any process moves.");
}

#[inline(never)]
pub fn invariant(name: &str, states: usize, transitions: u64) {
    say!("\nINVARIANT VIOLATED: `{name}`");
    say!("  It holds in every state before the last one of this trace, and is false in that one.");
    say!("explored {states} states and {transitions} transitions before the violation");
}

#[inline(never)]
pub fn invariant_end(name: &str) {
    say!("  `{name}` is false here.");
}

#[inline(never)]
pub fn step(kind: &str, name: &str, why: &str, who: &str, from: &str) {
    say!("\n{kind} VIOLATED: `{name}`: {why}\n  (in the step {who} takes from {from})");
}

#[inline(never)]
pub fn step_end(name: &str) {
    say!("  The last step is the one `{name}` rejects.");
}

#[inline(never)]
pub fn hidden(why: &str) {
    say!("\nHIDDEN STATE: {why}");
}

#[inline(never)]
pub fn step_limit(states: usize, who: &str, at: &str) {
    say!("stopped after {states} states, {who} at {at} exceeded {STEP_FUEL} local transitions in one step");
}

#[inline(never)]
pub fn panic(overflow: bool, who: &str, at: &str, message: &str, choices: &[usize]) {
    let kind = if overflow { "OVERFLOW" } else { "ASSERTION FAILED" };
    say!("\n{kind} in {who} at {at}:\n  {message}");
    if overflow {
        say!("  An integer went out of its type's range. A `danger build --release` binary would wrap it silently.");
    } else {
        say!("  A step panicked: for example a failed assert!, an unwrap of None, an index out of range, a message no arm handles, or a broken contract.");
    }
    if !choices.is_empty() {
        say!("  (nondeterministic choices in the failing step: {choices:?})");
    }
}

#[inline(never)]
pub fn panic_end(who: &str, at: &str) {
    say!("  then {who} panics in its next step, from {at}");
}

#[inline(never)]
pub fn deadlock(stuck: &[(String, String)]) {
    say!("\nDEADLOCK: no process can take a step");
    for (who, at) in stuck {
        say!("  {who} is stuck at {at}");
    }
    say!("  Each one waits on a lock, a `receive` or a `load .. until` that no process left can satisfy.");
    say!("  A process that should be allowed to wait forever, such as a server, is declared `daemon`.");
}

#[inline(never)]
pub fn leak(why: &str) {
    say!("\nLEAK: {why}");
    say!("  No process can move again, and a linear message was never received: a message must be consumed exactly once.");
}

#[inline(never)]
pub fn bound(states: usize, failed: bool) {
    if failed {
        say!("\nsearched on past the failure to {states} states, and stopped there");
    } else {
        say!("stopped after {states} states, the bound that --max-states sets");
    }
}

/// Each claim whose guard no explored state made true: it held, but said nothing.
#[inline(never)]
pub fn untriggered(claims: &[(String, String)], states: usize, finished: bool, strict: bool) {
    if claims.is_empty() {
        return;
    }
    let seen = if finished { format!("in all {states} states") } else { format!("in the {states} states explored") };
    say!("");
    for (claim, guard) in claims {
        say!("UNTRIGGERED: `{claim}`: its guard `{guard}` is false {seen}, so the claim was never put to the test");
    }
    if !strict {
        say!("  A claim of the form `!GUARD || CLAIM` says nothing where its guard never holds. Reach the guard in a `model`, or fix what keeps it false; `--strict-vacuity` makes this undecided.");
    }
}

/// Each `cover` goal (named with a leading `\u{1e}`), and whether a state reached it.
#[inline(never)]
pub fn goals(goals: &[(String, String, bool)], states: usize, finished: bool) {
    if goals.is_empty() {
        return;
    }
    let reached = goals.iter().filter(|(_, _, seen)| *seen).count();
    say!("");
    for (goal, _, seen) in goals {
        say!("{}: {}", if *seen { "COVERED" } else { "UNCOVERED" }, &goal['\u{1e}'.len_utf8()..]);
    }
    let scope = if finished { format!("all {states} states") } else { format!("the {states} states explored, not all of them") };
    say!("cover: {reached} of {} goals reached in {scope}", goals.len());
}

#[inline(never)]
pub fn covered(states: usize, transitions: u64, failed: bool, cut: u64) {
    if failed {
        say!("\nsearched on past the failure: {states} distinct states, {transitions} transitions");
    } else {
        say!("explored {states} distinct states, {transitions} transitions: no invariant, assertion, deadlock or refinement violation");
    }
    if cut > 0 {
        say!("{cut} of these states broke a `constraint`: each was checked, and the search did not go past it");
    }
}

#[inline(never)]
pub fn progress(name: &str, states: usize, frontier: usize, (log, tree, index): (usize, usize, usize), (spilled, cap): (u64, Option<u64>), line: bool) {
    let mib = |bytes: u64| bytes / (1 << 20);
    let disk = match (spilled, cap) {
        (0, _) => String::new(),
        (n, Some(cap)) if cap != u64::MAX => format!(", {} MiB spilled to disk of a {} MiB cap", mib(n), mib(cap)),
        (n, _) => format!(", {} MiB spilled to disk", mib(n)),
    };
    if line {
        eprint!("\r\x1b[2K  Checking {name}  •  {states} states{disk}");
    } else {
        let per = |bytes: usize| bytes / states.max(1);
        println!("  {states} states, {frontier} in the frontier, {} bytes a state kept (log {}, tree {}, index {}){disk}", per(log + tree + index), per(log), per(tree), per(index));
    }
}

#[inline(never)]
pub fn slow_storage(states: usize, spilled: usize, reading: Duration) {
    say!("stopped after {states} states, {spilled} of them only on disk");
    say!("  Reading those back has taken {} s, more than half of the time so far. Lower the values in the", reading.as_secs());
    say!("  model's bounds, give the search more memory with DANGER_STATE_MEMORY_MB, or pass");
    say!("  --allow-slow-storage to go on.");
}

#[inline(never)]
pub fn not_robust(race: &str, mir_decides: bool) {
    say!("\nNOT ROBUST: {race}");
    say!("  No violation is reachable under sequential consistency, but a pass needs every race to be between two seqcst accesses.");
    say!("  Use a stronger ordering on one of the two accesses, or mark the location #[model(havoc)].");
    if mir_decides {
        say!("  `--explorer mir` can explore what the weak accesses of this model allow: add it to get a verdict.");
    }
}

/// What the search is of. `counts` holds processes, invariants, properties and refinements.
#[inline(never)]
pub fn opening(name: &str, counts: [usize; 4], fair: Option<[Vec<String>; 2]>, groups: &[(String, String, usize)]) {
    let nouns = [
        ("process", "processes"),
        ("invariant", "invariants"),
        ("liveness property", "liveness properties"),
        ("refinement", "refinements"),
    ];
    let summary: Vec<String> = counts
        .into_iter()
        .zip(nouns)
        .enumerate()
        .filter(|(k, (n, _))| *k == 0 || *n > 0)
        .map(|(_, (n, (one, many)))| format!("{n} {}", if n == 1 { one } else { many }))
        .collect();
    say!("danger check {name}  ·  {}", summary.join("  ·  "));
    for (who, how) in fair.iter().flatten().zip(["weak", "strong"]) {
        if !who.is_empty() {
            say!("Assuming {how} fairness for {}", who.join(", "));
        }
    }
    for (first, last, members) in groups {
        let to = if *members == 2 { "and" } else { "to" };
        say!("{first} {to} {last} are interchangeable: states that differ only in which is which count once (--no-symmetry explores them all)");
    }
    evidence();
}

#[inline(never)]
pub fn trace(count: usize, first: &[(String, String)]) {
    let plural = if count == 1 { "" } else { "s" };
    say!("\nCounterexample, {count} step{plural}. Each step names the process that moved, the statement it");
    say!("moved from and the one it stopped at, then every variable it changed (old -> new).");
    say!("Initial state:");
    for (key, value) in first {
        say!("    {key} = {value}");
    }
}

#[inline(never)]
pub fn cycle(from: usize, to: usize) {
    say!("  ---- from here the behavior repeats forever: steps {from} to {to} form a cycle ----");
}

/// One step of a trace, with what it changed.
#[inline(never)]
pub fn moved(number: usize, who: &str, from: &str, to: &str, before: &[(String, String)], after: &[(String, String)]) {
    say!("  {number:>3}. {who:<14} {from}\n         {:<14} -> {to}", "");
    for ((key, old), (_, new)) in before.iter().zip(after) {
        if old != new && !key.ends_with(".pc") {
            say!("         {key}: {old} -> {new}");
        }
    }
}

#[inline(never)]
pub fn holds(name: &str, triggers: Option<usize>) {
    match triggers {
        Some(n) => say!("liveness `{name}` holds (triggered in {n} states)"),
        None => say!("liveness `{name}` holds"),
    }
}

#[inline(never)]
pub fn liveness(name: &str, how: &str, why: &str) {
    say!("\nLIVENESS VIOLATED: `{name}`: {how}");
    say!("  {why}");
}

#[inline(never)]
pub fn in_time(name: &str, triggers: usize, latest: usize, most: usize) {
    say!("liveness `{name}` holds within {latest} steps, of the {most} it allows (triggered in {triggers} states)");
}

pub fn in_ticks(name: &str, triggers: usize, latest: usize, most: usize) {
    say!("liveness `{name}` holds within {latest} ticks, of the {most} it allows (triggered in {triggers} states)");
}

#[inline(never)]
pub fn late_ticks(name: &str, most: usize, since: usize, cycle: bool) {
    say!("\nLIVENESS VIOLATED: `{name}`: the goal does not hold within {most} ticks");
    let since = if since == 0 { "at first".to_owned() } else { format!("after step {since}") };
    let how = if cycle { "time can pass for ever without it" } else { "the steps shown let more ticks pass without it" };
    say!("  The left side holds {since}, and {how}. A tick is a step of the clock, which moves only when every fair process waits.");
}

#[inline(never)]
pub fn late(name: &str, most: usize, since: usize, cycle: bool) {
    say!("\nLIVENESS VIOLATED: `{name}`: the goal does not hold within {most} steps");
    let since = if since == 0 { "at first".to_owned() } else { format!("after step {since}") };
    let how = if cycle { "the run can go round for ever without it" } else { "each later step shown is one without it" };
    say!("  The left side holds {since}, and {how}. A bound on steps assumes no fairness.");
}

/// A process that never moves in the cycle just printed, though it could. `stop` is the step
/// after which it cannot, and who takes it.
#[inline(never)]
pub fn waits(who: &str, stop: Option<(usize, String)>, always: bool) {
    match stop {
        Some((step, by)) => {
            say!("\n  WAITS: `{who}` never moves in the cycle. It can before step {step}, and that step, by `{by}`, stops it.");
            say!("  It is never able to move for good, so weak fairness does not promise it a turn.");
        }
        None if always => {
            say!("\n  WAITS: `{who}` can move throughout the cycle, but it is `unfair`, so nothing says that it ever does.");
        }
        None => {}
    }
}

#[inline(never)]
pub fn settles(claim: &str, how: &str) {
    say!("  No explored cycle breaks `{claim}` {how}: the search was run again to check.");
    say!("  That is an assumption about the real locks and scheduler. A std Mutex does not promise a turn.");
}

#[inline(never)]
pub fn loops(nobody_waits: bool) {
    if nobody_waits {
        say!("\n  Every process that can move in the cycle does, so no process waits for a turn.");
    }
    say!("  No `fair` line settles this: the program itself can run for ever without reaching the goal.");
}
