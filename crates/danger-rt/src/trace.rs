//! The explorer answers "what can ever happen?"
//! `--trace` answers "did this run actually happen?"
//!
//! Replay one observed schedule through the same step relation the
//! explorer searches — the selected variant, the selected atomicity — and
//! name the first transition the model refuses: which process, which
//! statement, the states before and after it. The replay follows only
//! what was observed, so it proves nothing about any other run, and it
//! ends inconclusive on a partial trace: unobserved is not passed.
//!
//! Trace files are JSON — `{description, mode, steps}`, each step
//! `{proc, from}` — where `proc` is an index or a name like `worker[0]`,
//! `from` is the checker's own location text like
//! `"line 31: ack the insert"`, and a recorded `mode` (`coarse`/`fine`)
//! must equal the run's: the same step means something else in the other
//! mode. Scanned ahead by a hand-rolled reader, because the format is
//! smaller than a JSON library.

use std::path::Path;

use crate::check::{fine, Model, Options, Status, Verdict};
use crate::check::{Step, StepError, Successor};

pub(super) fn replay_trace<M: Model>(
    name: &str,
    path: &Path,
    _: &Options,
) -> (Verdict, Option<String>) {
    let recorded = match read_trace(path) {
        Ok(file) => file,
        Err(error) => refuse(format!("{}: {error}", path.display())),
    };
    if let Some(mode) = &recorded.mode {
        let selected = if fine() { "fine" } else { "coarse" };
        if mode != selected {
            refuse(format!(
                "the trace was recorded under {mode} atomicity, but this run selected {selected}. Replay it in the same atomicity mode."
            ));
        }
    }
    let selected = if fine() { "fine" } else { "coarse" };
    let plural = if recorded.obsns.len() == 1 { "" } else { "s" };
    println!(
        "danger trace replay {name}  ·  {} observed transition{plural}  ·  {selected} atomicity{}",
        recorded.obsns.len(),
        match &recorded.description {
            Some(text) => format!("  ·  {text}"),
            None => String::new(),
        }
    );
    let init = M::init();
    println!("Initial state:");
    for (key, value) in M::describe(&init) {
        println!("    {key} = {value}");
    }
    for invariant in M::invariants() {
        if !(invariant.holds)(&init) {
            println!(
                "\nINVARIANT VIOLATED: `{}` fails in the initial state",
                invariant.name
            );
            println!(
                "  The observed run starts in a state this model refuses, so its first transition"
            );
            println!("  cannot be replayed: fix the initial values or the invariant.");
            return (Verdict::Fail, None);
        }
    }
    let mut state = init.clone();
    let processes = M::processes(&state);
    let total = recorded.obsns.len();
    for (number, observed) in recorded.obsns.iter().enumerate() {
        let reported = number + 1;
        let pid = match resolve_pid::<M>(&observed.proc, processes) {
            Ok(pid) => pid,
            Err(problem) => refuse(format!("observed transition {reported}: {problem}")),
        };
        let before = M::describe(&state);
        let from_here = M::location(&state, pid);
        let mut problem = None;
        if let Some(recorded) = &observed.from {
            if recorded != &from_here {
                problem = Some(format!(
                    "`{}` is recorded moving from `{recorded}`, and the model has it at `{from_here}`",
                    M::process_name(pid),
                ));
            }
        }
        let mut ran: Vec<Successor<M::State>> = Vec::new();
        let mut blocked = false;
        for item in crate::check::successors::<M>(&state, pid) {
            match item {
                Ok(Step::Ran(successor)) => ran.push(successor),
                Ok(Step::Stopped(status)) => {
                    if status == Status::BlockedOnLock {
                        blocked = true;
                    }
                }
                Err(StepError::StepLimit) => {
                    println!(
                        "stopped at observed transition {reported}: {} at {} exceeded the local step limit in one step",
                        M::process_name(pid),
                        M::location(&state, pid)
                    );
                    return (
                        Verdict::Incomplete,
                        Some("This replay is inconclusive: one recorded step never finished, so the observation after it was not checked.".into()),
                    );
                }
                Err(StepError::Panic { message, choices }) => {
                    let overflow = crate::check::is_overflow(&message);
                    let kind = if overflow {
                        "OVERFLOW"
                    } else {
                        "ASSERTION FAILED"
                    };
                    println!(
                        "\n{kind} in {} at {}:\n  {message}",
                        M::process_name(pid),
                        M::location(&state, pid)
                    );
                    println!("  This is observed transition {reported} of {total}. The state it ran from:");
                    if overflow {
                        println!("  An integer went out of its type's range. A `danger build --release` binary would wrap it silently.");
                    } else if !choices.is_empty() {
                        println!("  (nondeterministic choices in the failing step: {choices:?})");
                    }
                    for (key, value) in &before {
                        println!("    {key} = {value}");
                    }
                    return (
                        Verdict::Fail,
                        Some("The replayed trace panics on its recorded step. Run `danger check` for every schedule, not only this one.".into()),
                    );
                }
            }
        }
        if problem.is_none() && ran.is_empty() {
            problem = Some(format!(
                "`{}` is recorded moving{}{}, and the model has it at `{from_here}` where it cannot move again",
                M::process_name(pid),
                match &observed.from {
                    Some(from) => format!(" from `{from}`"),
                    None => String::new(),
                },
                if blocked { " (it is blocked on a lock)" } else { "" },
            ));
        }
        if let Some(why) = problem {
            println!("\nTRACE VIOLATED: `trace_{reported}`: the observed transition is impossible in the model");
            println!(
                "  {total} transition{plural} observed, {reported} in. Step {reported}: {why}"
            );
            let own_step = [": send to ", ": after `"];
            if (0..processes).any(|pid| {
                own_step
                    .iter()
                    .any(|s| M::location(&state, pid).contains(s))
            }) {
                println!("  In this model a `send`, or the code behind the release of a lock, is a step of its own. A trace from before the change that made it one lacks that step: record it again.");
            }
            let stand_in = ran.first().map(|first| M::describe(&first.state));
            print_around(&before, stand_in.as_deref());
            return (
                Verdict::Fail,
                Some("The replay stops at the first transition the model refuses; the later observed transitions were never checked.".into()),
            );
        }
        let mut unique: Vec<Successor<M::State>> = Vec::new();
        for candidate in ran {
            if !unique.iter().any(|known| known.state == candidate.state) {
                unique.push(candidate);
            }
        }
        if unique.len() > 1 {
            println!("\nINCONCLUSIVE: `trace_{reported}`: the trace does not determine this step");
            println!(
                "  {} can make {} different moves from `{from_here}`, and the observation does not say which one happened.",
                M::process_name(pid),
                unique.len()
            );
            print_around(&before, None);
            return (
                Verdict::Incomplete,
                Some("This trace is inconclusive, not a pass: one observed transition maps to several model moves.".into()),
            );
        }
        let next = unique.into_iter().next().unwrap();
        if !M::constraints()
            .iter()
            .all(|check| (check.holds)(&next.state))
        {
            println!("\nINCONCLUSIVE: `trace_{reported}`: the observation leaves this model's declared bounds");
            println!("  A `model {{ ... }}` constraint is false after the recorded transition, so the model does not judge it.");
            print_around(&before, Some(&M::describe(&next.state)));
            return (
                Verdict::Incomplete,
                Some("This trace is inconclusive, not a pass: the observed run stepped outside the model's declared bounds.".into()),
            );
        }
        let after = M::describe(&next.state);
        crate::check::words::moved(
            reported,
            &M::process_name(pid),
            &from_here,
            &M::location(&next.state, pid),
            &before,
            &after,
        );
        for refinement in M::refinements() {
            if let Err(why) = refinement.check_step(&state, &next.state) {
                println!(
                    "\n{} VIOLATED: `{}`: {why}",
                    refinement.kind(),
                    refinement.name()
                );
                println!(
                    "  The observed transition {reported} of {total} breaks it: {} moves from {}.",
                    M::process_name(pid),
                    from_here
                );
                print_around(&before, Some(&M::describe(&next.state)));
                return (Verdict::Fail, None);
            }
        }
        state = next.state.clone();
    }
    let unfinished: Vec<usize> = (0..processes)
        .filter(|&pid| !M::is_daemon(pid) && !M::is_done(&state, pid))
        .collect();
    if !unfinished.is_empty() {
        let names = unfinished
            .iter()
            .map(|&pid| M::process_name(pid))
            .collect::<Vec<_>>();
        let names = crate::check::words::listed(&names);
        println!("\nINCONCLUSIVE: the observation ends before the model does");
        println!("  {names} still have steps they have not taken at the end of the trace.");
        println!("  A replay of a partial observation is inconclusive, not a pass.");
        return (
            Verdict::Incomplete,
            Some("This replay is inconclusive, not a pass: the observation ends with transitions the model still has to take.".into()),
        );
    }
    if let Some(why) = M::leaked(&state) {
        println!("\nLEAK: {why}");
        println!("  The observed run ends with every process finished and a linear message never received.");
        println!("  A message must be consumed exactly once.");
        return (Verdict::Fail, None);
    }
    (
        Verdict::Pass,
        Some("The observed trace is legal in the selected variant and atomicity mode. It is one recorded behavior: it is not a proof of the model's other executions.".into()),
    )
}

fn resolve_pid<M: Model>(observed: &ProcRef, processes: usize) -> Result<usize, String> {
    match observed {
        ProcRef::Index(index) if *index < processes => Ok(*index),
        ProcRef::Index(index) => Err(format!(
            "the trace names process {index}, and this model has {processes}"
        )),
        ProcRef::Name(wanted) => {
            let names: Vec<String> = (0..processes).map(M::process_name).collect();
            let pid = (0..processes).find(|&pid| M::process_name(pid) == *wanted);
            match pid {
                Some(pid) => Ok(pid),
                None => Err(format!(
                    "`{wanted}` is not a process in this model (they are: {})",
                    names.join(", ")
                )),
            }
        }
    }
}

fn print_around(before: &[(String, String)], stand_in: Option<&[(String, String)]>) {
    println!("Before:");
    for (key, value) in before {
        println!("    {key} = {value}");
    }
    match stand_in {
        Some(after) => {
            println!("After (the move the model can make instead):");
            for (key, value) in after {
                println!("    {key} = {value}");
            }
        }
        None => println!("After: (nothing can move)"),
    }
}

/// A bad trace is an error, not a verdict.
fn refuse(message: String) -> ! {
    eprintln!("error: {message}");
    std::process::exit(2)
}

// ─── The trace file format ────────────────────────────────────────────

enum ProcRef {
    Index(usize),
    Name(String),
}

struct Observed {
    proc: ProcRef,
    from: Option<String>,
}

struct Trace {
    description: Option<String>,
    mode: Option<String>,
    obsns: Vec<Observed>,
}

/// Reads the JSON trace with a scanner that reports byte positions as
/// trace lines. The format is the constrained object documented above;
/// anything else is an error rather than a guess.
fn read_trace(path: &Path) -> Result<Trace, String> {
    let text =
        std::fs::read_to_string(path).map_err(|error| format!("cannot read the trace: {error}"))?;
    Scanner::new(text.as_bytes()).trace()
}

enum Value {
    Null,
    Text(String),
    Number(usize),
}

struct Scanner<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> Scanner<'a> {
    fn new(src: &'a [u8]) -> Self {
        Self { src, pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn line_of(&self, pos: usize) -> usize {
        1 + self.src[..pos.min(self.src.len())]
            .iter()
            .filter(|&&b| b == b'\n')
            .count()
    }

    fn fail(&self, pos: usize, what: &str) -> String {
        let line = self.line_of(pos);
        let text = &self.src[..pos.min(self.src.len())];
        let start = text
            .iter()
            .rposition(|&b| b == b'\n')
            .map(|at| at + 1)
            .unwrap_or(0);
        let around: String = String::from_utf8_lossy(&text[start..])
            .chars()
            .take(48)
            .collect();
        format!("line {line}, before `{around}...`: {what}")
    }

    fn expect(&mut self, byte: u8, what: &str) -> Result<(), String> {
        self.skip_ws();
        if self.peek() != Some(byte) {
            return Err(self.fail(self.pos, what));
        }
        self.pos += 1;
        Ok(())
    }

    fn string(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.peek() != Some(b'"') {
            return Err(self.fail(self.pos, "expected a JSON string"));
        }
        self.pos += 1;
        let mut out = String::new();
        let mut chunks: Vec<u8> = Vec::new();
        let mut escape = false;
        loop {
            let byte = self
                .src
                .get(self.pos)
                .copied()
                .ok_or_else(|| self.fail(self.pos, "the string never closes"))?;
            self.pos += 1;
            if escape {
                match byte {
                    b'"' => chunks.push(b'"'),
                    b'\\' => chunks.push(b'\\'),
                    b'/' => chunks.push(b'/'),
                    b'n' => chunks.push(b'\n'),
                    b'r' => chunks.push(b'\r'),
                    b't' => chunks.push(b'\t'),
                    b'u' => {
                        let value = self.hex4()?;
                        let complete = if (0xD800..0xDC00).contains(&value) {
                            self.expect(b'\\', "expected the low surrogate of a paired escape")?;
                            self.expect(b'u', "expected the low surrogate of a paired escape")?;
                            let low = self.hex4()?;
                            if !(0xDC00..0xE000).contains(&low) {
                                return Err(
                                    self.fail(self.pos, "the surrogate pair is out of order")
                                );
                            }
                            0x10000 + (value - 0xD800) * 0x400 + (low - 0xDC00)
                        } else if (0xDC00..0xE000).contains(&value) {
                            return Err(self.fail(self.pos, "an unpaired low surrogate"));
                        } else {
                            value
                        };
                        match char::from_u32(complete) {
                            Some(character) => {
                                out.push_str(&String::from_utf8_lossy(&chunks));
                                chunks.clear();
                                out.push(character);
                            }
                            None => {
                                return Err(self.fail(self.pos, "the escape is not a character"))
                            }
                        }
                    }
                    _ => {
                        return Err(self.fail(
                            self.pos - 1,
                            format!("unsupported escape `\\{}`", byte as char).as_str(),
                        ))
                    }
                }
                escape = false;
            } else {
                match byte {
                    b'"' => break,
                    b'\\' => escape = true,
                    _ => chunks.push(byte),
                }
            }
        }
        out.push_str(&String::from_utf8_lossy(&chunks));
        Ok(out)
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let mut value = 0u32;
        for _ in 0..4 {
            let byte = self
                .src
                .get(self.pos)
                .copied()
                .ok_or_else(|| self.fail(self.pos, "the escape never ends"))?;
            let digit = (byte as char)
                .to_digit(16)
                .ok_or_else(|| self.fail(self.pos, "the escape wants four hex digits"))?;
            self.pos += 1;
            value = value * 16 + digit;
        }
        Ok(value)
    }

    fn value(&mut self, allowed: &str) -> Result<Value, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'"') => Ok(Value::Text(self.string()?)),
            Some(b'n') => {
                self.word("null")?;
                Ok(Value::Null)
            }
            Some(byte) if byte.is_ascii_digit() => {
                let start = self.pos;
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.pos += 1;
                }
                let digits = std::str::from_utf8(&self.src[start..self.pos]).unwrap_or_default();
                let number = digits
                    .parse::<usize>()
                    .map_err(|_| self.fail(start, "the number is out of range"))?;
                Ok(Value::Number(number))
            }
            _ => Err(self.fail(self.pos, format!("expected one of: {allowed}").as_str())),
        }
    }

    fn word(&mut self, expected: &str) -> Result<(), String> {
        if self.src.get(self.pos..self.pos + expected.len()) != Some(expected.as_bytes()) {
            return Err(self.fail(self.pos, "expected `null`"));
        }
        self.pos += expected.len();
        Ok(())
    }

    fn trace(mut self) -> Result<Trace, String> {
        self.expect(b'{', "the trace must be a JSON object")?;
        let mut description = None;
        let mut mode = None;
        let mut steps: Option<Vec<Observed>> = None;
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
        } else {
            loop {
                self.skip_ws();
                let key = self.string()?;
                self.skip_ws();
                self.expect(b':', "expected `:` after a trace key")?;
                self.skip_ws();
                let at = self.pos;
                match key.as_str() {
                    "description" => {
                        if description.is_some() {
                            return Err(self.fail(at, "`description` appears twice"));
                        }
                        match self.value("a string or null")? {
                            Value::Null => description = None,
                            Value::Text(text) => description = Some(text),
                            Value::Number(_) => return Err(self.fail(at, "`description` takes a string")),
                        }
                    }
                    "mode" => {
                        if mode.is_some() {
                            return Err(self.fail(at, "`mode` appears twice"));
                        }
                        match self.value("coarse, fine or null")? {
                            Value::Null => mode = None,
                            Value::Text(word) if word == "coarse" || word == "fine" => mode = Some(word),
                            Value::Text(word) => return Err(self.fail(at, format!("`mode` takes coarse or fine, not `{word}`").as_str())),
                            Value::Number(_) => return Err(self.fail(at, "`mode` takes coarse or fine")),
                        }
                    }
                    "steps" => {
                        if steps.is_some() {
                            return Err(self.fail(at, "`steps` appears twice"));
                        }
                        steps = Some(self.steps()?);
                    }
                    other => {
                        return Err(self.fail(at, format!("unknown trace key `{other}`: the trace supports description, mode and steps").as_str()))
                    }
                }
                self.skip_ws();
                match self.peek() {
                    Some(b',') => self.pos += 1,
                    Some(b'}') => {
                        self.pos += 1;
                        break;
                    }
                    _ => return Err(self.fail(self.pos, "expected `,` or `}` after an entry")),
                }
            }
        }
        self.skip_ws();
        if self.pos != self.src.len() {
            return Err(self.fail(self.pos, "unexpected trailing bytes after the trace object"));
        }
        let Some(steps) = steps else {
            return Err(self.fail(self.src.len(), "the trace has no `steps` array"));
        };
        Ok(Trace {
            description,
            mode,
            obsns: steps,
        })
    }

    fn steps(&mut self) -> Result<Vec<Observed>, String> {
        self.expect(b'[', "each trace step must be a JSON object")?;
        let mut obsns = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(obsns);
        }
        loop {
            self.skip_ws();
            self.expect(b'{', "each trace step must be a JSON object")?;
            let mut proc = None;
            let mut from = None;
            self.skip_ws();
            if self.peek() == Some(b'}') {
                self.pos += 1;
            } else {
                loop {
                    self.skip_ws();
                    let key = self.string()?;
                    self.skip_ws();
                    self.expect(b':', "expected `:` after a step key")?;
                    self.skip_ws();
                    let at = self.pos;
                    match key.as_str() {
                        "proc" => {
                            if proc.is_some() {
                                return Err(self.fail(at, "`proc` appears twice in one step"));
                            }
                            proc =
                                Some(
                                    match self.value("a process name (a string or an index)")? {
                                        Value::Null => return Err(self.fail(
                                            at,
                                            "a step must name the process that made the transition",
                                        )),
                                        Value::Text(name) => ProcRef::Name(name),
                                        Value::Number(index) => ProcRef::Index(index),
                                    },
                                );
                        }
                        "from" => {
                            if from.is_some() {
                                return Err(self.fail(at, "`from` appears twice in one step"));
                            }
                            match self.value("a statement location or null")? {
                                Value::Null => from = None,
                                Value::Text(location) => from = Some(location),
                                Value::Number(_) => {
                                    return Err(self.fail(at, "`from` takes a statement location"))
                                }
                            }
                        }
                        other => {
                            return Err(self.fail(
                                at,
                                format!(
                                    "unknown step key `{other}`: a step supports proc and from"
                                )
                                .as_str(),
                            ))
                        }
                    }
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            break;
                        }
                        _ => return Err(self.fail(self.pos, "expected `,` or `}` inside a step")),
                    }
                }
            }
            let Some(proc) = proc else {
                return Err(self.fail(
                    self.pos,
                    "a step must name the process that made the transition",
                ));
            };
            obsns.push(Observed { proc, from });
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(obsns);
                }
                _ => return Err(self.fail(self.pos, "expected `,` or `]` after a step")),
            }
        }
    }
}
