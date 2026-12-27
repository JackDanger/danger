//! A checker ends with the `danger` that started it, however that `danger` ends, and a checker of
//! another `danger` running beside it goes on.

#![cfg(unix)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

/// Few states, each slow to find, so the check runs for many minutes and prints nothing for most
/// of them: nothing but the lifeline would stop its checker.
const SLOW: &str = r#"
param STEPS: u64 = 100;
model { STEPS = 100; }
shared a: u64 = 0;
shared b: u64 = 0;
shared c: u64 = 0;

proc p1 { for i in 0..STEPS { let x = load a; let mut y = x + i; for j in 0..300_000 { y = (y * 31 + j) % 1_000_003; } store a = y; } }
proc p2 { for i in 0..STEPS { let x = load b; let mut y = x + i; for j in 0..300_000 { y = (y * 37 + j) % 1_000_003; } store b = y; } }
proc p3 { for i in 0..STEPS { let x = load c; let mut y = x + i; for j in 0..300_000 { y = (y * 41 + j) % 1_000_003; } store c = y; } }

expect [] => pass;
"#;

struct Project(PathBuf);

impl Project {
    fn new(label: &str) -> Self {
        let path = std::env::temp_dir().join(format!("danger-lifeline-{label}-{}", std::process::id()));
        let home = path.join("runtime");
        fs::create_dir_all(&home).unwrap();
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        for entry in ["Cargo.toml", "crates", "examples", "bench"] {
            std::os::unix::fs::symlink(root.join(entry), home.join(entry)).unwrap();
        }
        fs::write(path.join("slow.dg"), SLOW).unwrap();
        Self(path)
    }

    fn start(&self, command: &str) -> Child {
        let mut c = Command::new(env!("CARGO_BIN_EXE_danger"));
        for k in ["DANGER_TOOLCHAIN", "DANGER_BUILD_HOST", "RATTLE", "RATTLE_SOURCES", "DANGER_FORK_ROOT", "DANGER_LIFELINE"] {
            c.env_remove(k);
        }
        c.env("DANGER_HOME", self.0.join("runtime"))
            .current_dir(&self.0)
            .args([command, "slow.dg"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(fs::File::create(self.0.join(format!("{command}.err"))).unwrap())
            .spawn()
            .unwrap()
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Every process as (pid, parent, state, command).
fn processes() -> Vec<(u32, u32, String, String)> {
    let out = Command::new("ps").args(["-A", "-o", "pid=,ppid=,stat=,command="]).output().unwrap();
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| {
            let mut words = line.split_whitespace();
            let pid = words.next()?.parse().ok()?;
            let parent = words.next()?.parse().ok()?;
            let state = words.next()?.to_owned();
            Some((pid, parent, state, words.collect::<Vec<_>>().join(" ")))
        })
        .collect()
}

/// Whether `pid` runs, and is not a zombie that its new parent has yet to reap.
fn running(pid: u32) -> bool {
    processes().iter().any(|(p, _, state, _)| *p == pid && !state.starts_with('Z'))
}

/// Whether the program is a checker. The `rustc` that builds one names it too, as an argument, and
/// on a busy machine runs for as long as a checker that has settled.
fn is_checker(command: &str) -> bool {
    let program = command.split(' ').next().unwrap_or_default();
    Path::new(program).file_name().is_some_and(|name| name.to_string_lossy().contains("-check"))
}

/// The checker that `client` runs once it has run for a while, past the short first try.
fn checker_of(project: &Project, command: &str, client: &mut Child) -> u32 {
    let deadline = Instant::now() + Duration::from_secs(300);
    let mut seen: Option<(u32, Instant)> = None;
    while Instant::now() < deadline {
        if let Some(status) = client.try_wait().unwrap() {
            let said = fs::read_to_string(project.0.join(format!("{command}.err"))).unwrap_or_default();
            panic!("`danger {command}` ended with {status} before its checker had run for long:\n{said}");
        }
        let now = processes().into_iter().find(|(_, parent, state, command)| {
            *parent == client.id() && !state.starts_with('Z') && is_checker(command)
        });
        match (now, seen) {
            (Some((pid, ..)), Some((was, since))) if pid == was && since.elapsed() > Duration::from_secs(2) => return pid,
            (Some((pid, ..)), Some((was, _))) if pid == was => {}
            (Some((pid, ..)), _) => seen = Some((pid, Instant::now())),
            (None, _) => seen = None,
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    let said = fs::read_to_string(project.0.join(format!("{command}.err"))).unwrap_or_default();
    panic!("`danger {command}` never ran a checker:\n{said}");
}

fn signal(pid: u32, name: &str) {
    assert!(Command::new("kill").args(["-s", name, &pid.to_string()]).status().unwrap().success());
}

/// Waits up to `time` for `pid` to end, and says whether it did.
fn ends_within(pid: u32, time: Duration) -> bool {
    let deadline = Instant::now() + time;
    while Instant::now() < deadline {
        if !running(pid) {
            return true;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    false
}

/// Stops a client or an orphan that a failing run left, so that it does not run on for an hour.
struct Reap(u32);

impl Drop for Reap {
    fn drop(&mut self) {
        if running(self.0) {
            let _ = Command::new("kill").args(["-s", "KILL", &self.0.to_string()]).status();
        }
    }
}

#[test]
fn a_checker_ends_with_the_danger_that_started_it() {
    let project = Project::new("one");
    for (command, sig) in [("check", "TERM"), ("check", "INT"), ("check", "KILL"), ("test", "KILL")] {
        let mut client = project.start(command);
        let _client = Reap(client.id());
        let checker = checker_of(&project, command, &mut client);
        let _reap = Reap(checker);
        signal(client.id(), sig);
        let _ = client.wait();
        assert!(ends_within(checker, Duration::from_secs(1)), "`danger {command}` got SIG{sig}, and its checker {checker} runs on");
    }

    // Each danger has its own lifeline: ending one leaves the other's checker running. The other
    // checks a copy, as two checks of one file take turns.
    let other = Project::new("other");
    let mut first = project.start("check");
    let mut second = other.start("check");
    let _clients = (Reap(first.id()), Reap(second.id()));
    let (one, two) = (checker_of(&project, "check", &mut first), checker_of(&other, "check", &mut second));
    let _reap = (Reap(one), Reap(two));
    signal(first.id(), "KILL");
    let _ = first.wait();
    assert!(ends_within(one, Duration::from_secs(1)), "the killed danger's checker {one} runs on");
    std::thread::sleep(Duration::from_millis(500));
    assert!(running(two), "the checker {two} of the danger that still runs was stopped");
    assert!(second.try_wait().unwrap().is_none(), "the danger that still runs has ended");
    signal(second.id(), "TERM");
    let _ = second.wait();
    assert!(ends_within(two, Duration::from_secs(1)));
}
