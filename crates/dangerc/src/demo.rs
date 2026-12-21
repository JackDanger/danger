//! A guided view of the bundled counter. Only the presentation is specific
//! to this example. Both verdicts come from the regular model checker.
use super::{verdict_of, Command, ExitCode, Home, Source, Verdict};
use std::io::IsTerminal;

pub fn run(full: bool) -> Result<ExitCode, String> {
    let root = Home::find()?.root;
    let mut file = root.join("examples/counter.dg");
    if !file.is_file() {
        file = root.join("bench/agent/counter/counter.dg");
    }
    let mut source = Source::load(&file)?;
    source.show_timings = false;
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
    println!("\n  {bold}Danger  /  The lost update{reset}");
    println!("  2 workers × 2 increments  →  expected count {bold}4{reset}\n");
    source.generate(None)?;
    let safe = check(&source, &[], Verdict::Pass)?;
    let states = safe.lines().find_map(|line| {
        line.strip_prefix("explored ")?
            .split_whitespace()
            .next()?
            .parse::<usize>()
            .ok()
    });
    let detail = states.map_or(String::new(), |n| format!("   {n} states explored"));
    println!("  {good}✓{reset}  Atomic increment   {good}4 of 4{reset}{detail}");
    let trace = check(
        &source,
        &["racy".to_string()],
        Verdict::Violates("nothing_lost".to_string()),
    )?;
    if let Some(race) = Race::from_trace(&trace) {
        println!(
            "  {warn}×{reset}  Read then write    {warn}{} of 4{reset}   1 increment lost",
            race.count
        );
        println!("\n  {bold}Where it went wrong{reset}\n");
        println!("  Step    Worker 0      Worker 1      Count");
        println!("  ────    ──────────    ──────────    ─────");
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
                "  {style}{:>4}    {left:<10}    {right:<10}    {:>3}{note}{reset}",
                event.step, event.count
            );
        }
        println!(
            "\n  Both workers read {}. Both write {}. Only one increment counts.",
            race.read,
            race.read + 1
        );
    } else {
        println!("  {warn}×{reset}  Read then write    Lost update detected");
    }
    println!("  The atomic counter passed because {bold}fetch_add{reset} does both in one step.");
    if full {
        println!("\n{trace}");
    } else {
        println!("\n  Full trace  {accent}danger demo --trace{reset}\n");
    }
    Ok(ExitCode::SUCCESS)
}

// A checker executable includes both step modes. Build each variant once.
fn check(source: &Source, variants: &[String], expected: Verdict) -> Result<String, String> {
    let binary = source.build_checker(variants)?;
    let mut trace = String::new();
    for fine in [false, true] {
        let mut cmd = Command::new(&binary);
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
