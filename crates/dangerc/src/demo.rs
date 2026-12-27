//! A guided view of the bundled counter. Only the presentation is specific
//! to this example. Both verdicts come from the regular model checker.
use super::{verdict_of, Command, ExitCode, Source, Verdict};
use crate::ast::{Stmt, StmtKind};
use std::io::IsTerminal;

// Take locations from the parser so edits to the bundled example move
// the numbered snippets along with the checker trace.
fn branches(body: &[Stmt]) -> Option<(&[Stmt], &[Stmt])> {
    for stmt in body {
        if let StmtKind::If {
            cond,
            then,
            otherwise: Some(other),
        } = &stmt.kind
        {
            if matches!(cond.as_slice(), [v] if v.is("racy")) {
                return Some((other, then));
            }
        }
        if let Some(pair) = stmt
            .children()
            .into_iter()
            .find_map(|child| branches(child))
        {
            return Some(pair);
        }
    }
    None
}

fn excerpt(text: &str, stmts: &[Stmt], accent: &str, reset: &str) {
    for stmt in stmts {
        if let Some(line) = text.lines().nth(stmt.line as usize - 1) {
            println!("     {accent}{:>3} │{reset} {}", stmt.line, line.trim());
        }
    }
}

pub fn run(full: bool) -> Result<ExitCode, String> {
    let file = crate::cli::examples::find("counter")?;
    let mut source = Source::load(&file)?;
    source.show_timings = false;
    let packaged = source.home.demo_checkers(&source.text);
    let color = std::io::stdout().is_terminal()
        && std::env::var_os("NO_COLOR").is_none()
        && std::env::var("TERM").as_deref() != Ok("dumb");
    let (bold, good, warn, accent, reset) = if color {
        (
            "\x1b[1m",
            "\x1b[1;32m",
            "\x1b[1;33m",
            "\x1b[1;36m",
            "\x1b[0m",
        )
    } else {
        ("", "", "", "", "")
    };
    let (atomic, racy) = source
        .program
        .procs
        .iter()
        .find_map(|p| branches(&p.body))
        .ok_or_else(|| format!("missing the racy branch in {}", source.display))?;
    let path = std::env::var_os("HOME")
        .and_then(|home| file.strip_prefix(home).ok())
        .map(|relative| format!("~/{}", relative.display()))
        .unwrap_or_else(|| source.display.clone());
    println!("\n  {bold}Danger  /  The lost update{reset}");
    println!("  Source  {accent}{path}{reset}\n");
    if packaged.is_some() {
        println!("  Running both model checkers compiled from this file for this release.");
    } else {
        println!("  Danger compiles a model checker from this file for each variant.");
    }
    println!("  Each checker explores schedules for 2 workers × 2 increments.");
    println!("  Rule  {bold}nothing_lost{reset}  →  the final count must be 4.\n");
    let _lock = if packaged.is_none() {
        let lock = crate::home::lock(&source.crate_dir)?;
        source.generate(None)?;
        Some(lock)
    } else {
        None
    };
    let build = |index: usize, variants: &[String]| match &packaged {
        Some(paths) => Ok(paths[index].clone()),
        None => source.build_checker(variants, crate::Tier::Quick),
    };
    let safe = check(&build(0, &[])?, Verdict::Pass)?;
    let states = safe.lines().find_map(|line| {
        line.strip_prefix("explored ")?
            .split_whitespace()
            .next()?
            .parse::<usize>()
            .ok()
    });
    let detail = states.map_or(String::new(), |n| format!("   {n} states explored"));
    println!("  {good}✓ PASS{reset}  default   {good}4 of 4{reset}{detail}");
    excerpt(&source.text, atomic, accent, reset);
    let trace = check(
        &build(1, &["racy".to_string()])?,
        Verdict::Violates("nothing_lost".to_string()),
    )?;
    if let Some(race) = Race::from_trace(&trace) {
        println!(
            "\n  {warn}× FAIL{reset}  racy      {warn}{} of 4{reset}   1 increment lost",
            race.count
        );
        excerpt(&source.text, racy, accent, reset);
        println!("\n  {bold}Counterexample{reset}  ·  four steps from the checker’s trace\n");
        println!("  Step    Line    Worker 0      Worker 1      Count");
        println!("  ────    ────    ──────────    ──────────    ─────");
        for event in race.events {
            let action = format!("{} {}", event.verb, event.value);
            let (left, right) = if event.worker == 0 {
                (action.as_str(), "")
            } else {
                ("", action.as_str())
            };
            let (style, note) = if event.stale {
                (warn, "  ← already written")
            } else {
                ("", "")
            };
            println!(
                "  {style}{:>4}    {:>4}    {left:<10}    {right:<10}    {:>3}{note}{reset}",
                event.step, event.line, event.count
            );
        }
        println!(
            "\n  Both workers read {}. Both write {}. Only one increment counts.",
            race.read,
            race.read + 1
        );
    } else {
        println!("\n  {warn}× FAIL{reset}  racy      Lost update detected");
        excerpt(&source.text, racy, accent, reset);
    }
    println!("  The atomic counter passed because {bold}fetch_add{reset} does both in one step.");
    if full {
        println!("\n{trace}");
    } else {
        println!("\n  Full trace   {accent}danger demo --trace{reset}");
        println!("  Edit a copy  {accent}danger example counter -o counter.dg{reset}\n");
    }
    Ok(ExitCode::SUCCESS)
}

// A checker executable includes both step modes. Build each variant once.
fn check(binary: &std::path::Path, expected: Verdict) -> Result<String, String> {
    let mut trace = String::new();
    for fine in [false, true] {
        let mut cmd = Command::new(binary);
        cmd.env_remove("DANGER_SPEC")
            .env_remove("DANGER_CHECK_PROGRESS");
        if fine {
            cmd.arg("--fine");
        }
        let out = cmd
            .output()
            .map_err(|e| format!("cannot run demo checker: {e}"))?;
        let text = String::from_utf8_lossy(&out.stdout);
        let code = if expected == Verdict::Pass { 0 } else { 1 };
        if out.status.code() != Some(code) || verdict_of(&text).as_ref() != Some(&expected) {
            return Err(format!(
                "unexpected demo result (expected {expected}, got {})\n{text}{}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        if !fine {
            trace = text.into_owned();
        }
    }
    Ok(trace)
}

struct Event {
    step: usize,
    line: usize,
    worker: usize,
    verb: &'static str,
    value: u64,
    count: u64,
    stale: bool,
}

struct Race {
    events: Vec<Event>,
    read: u64,
    count: u64,
}

impl Race {
    // Reconstruct only the four actions that collide. A store of the same
    // value has no count delta in the checker output, but is still a step.
    fn from_trace(trace: &str) -> Option<Self> {
        let mut count = 0;
        let mut seen = [None; 2];
        let mut events = Vec::new();
        for line in trace.lines() {
            let Some((step, rest)) = line.trim_start().split_once(". worker[") else {
                continue;
            };
            let (worker, stmt) = rest.split_once(']')?;
            let worker: usize = worker.parse().ok()?;
            let slot = seen.get_mut(worker)?;
            let (verb, value, stale) =
                if stmt.ends_with("= load count;") && stmt.contains("let seen") {
                    *slot = Some(count);
                    ("read", count, false)
                } else if stmt.ends_with("store count = seen + 1;") {
                    let value = slot.take()? + 1;
                    let stale = count == value;
                    count = value;
                    ("write", value, stale)
                } else {
                    continue;
                };
            events.push(Event {
                step: step.parse().ok()?,
                line: stmt
                    .trim_start()
                    .strip_prefix("line ")?
                    .split_once(':')?
                    .0
                    .parse()
                    .ok()?,
                worker,
                verb,
                value,
                count,
                stale,
            });
        }
        if events.len() != 8 || count != 3 {
            return None;
        }
        let read = events.iter().find(|e| e.stale)?.value - 1;
        events.retain(|e| {
            (e.verb == "read" && e.value == read) || (e.verb == "write" && e.value == read + 1)
        });
        (events.len() == 4).then_some(Self {
            events,
            read,
            count,
        })
    }
}
