//! A checker ends with the `danger` that started it, however that `danger` ends, and a checker of
//! another `danger` running beside it goes on. So does a program that knows nothing of `danger`.

#![cfg(unix)]

#[path = "support/start.rs"]
mod start;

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

proc p1 { for i in 0..STEPS { let x = load a; std::thread::sleep(std::time::Duration::from_millis(3)); store a = (x * 31 + i) % 1_000_003; } }
proc p2 { for i in 0..STEPS { let x = load b; std::thread::sleep(std::time::Duration::from_millis(3)); store b = (x * 31 + i) % 1_000_003; } }
proc p3 { for i in 0..STEPS { let x = load c; std::thread::sleep(std::time::Duration::from_millis(3)); store c = (x * 31 + i) % 1_000_003; } }

expect [] => pass;
"#;

/// A slow model. All who check it at once share the optimized checker, which takes long to build.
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

    /// `name` is for what it says.
    fn start(&self, command: &str, name: &str) -> Child {
        let mut c = start::danger();
        c.env("DANGER_HOME", self.0.join("runtime"))
            .current_dir(&self.0)
            .args([command, "slow.dg"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(fs::File::create(self.0.join(format!("{name}.err"))).unwrap())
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
fn checker_of(project: &Project, name: &str, client: &mut Child) -> u32 {
    let deadline = Instant::now() + Duration::from_secs(300);
    let mut seen: Option<(u32, Instant)> = None;
    while Instant::now() < deadline {
        if let Some(status) = client.try_wait().unwrap() {
            let said = fs::read_to_string(project.0.join(format!("{name}.err"))).unwrap_or_default();
            panic!("`danger` for {name} ended with {status} before its checker had run for long:\n{said}");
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
    let said = fs::read_to_string(project.0.join(format!("{name}.err"))).unwrap_or_default();
    panic!("`danger` for {name} never ran a checker:\n{said}");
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
    let project = &Project::new("one");
    std::thread::scope(|scope| {
        for (command, sig) in [("check", "TERM"), ("check", "INT"), ("check", "KILL"), ("test", "KILL")] {
            scope.spawn(move || {
                let name = format!("{command}-{sig}");
                let mut client = project.start(command, &name);
                let _client = Reap(client.id());
                let checker = checker_of(project, &name, &mut client);
                let _reap = Reap(checker);
                signal(client.id(), sig);
                let _ = client.wait();
                assert!(ends_within(checker, Duration::from_secs(1)), "`danger {command}` got SIG{sig}, and its checker {checker} runs on");
            });
        }
    });

    // Each danger has its own lifeline: ending one leaves the other's checker running.
    let mut first = project.start("check", "first");
    let mut second = project.start("check", "second");
    let _clients = (Reap(first.id()), Reap(second.id()));
    let (one, two) = (checker_of(project, "first", &mut first), checker_of(project, "second", &mut second));
    let _reap = (Reap(one), Reap(two));
    signal(first.id(), "KILL");
    let _ = first.wait();
    assert!(ends_within(one, Duration::from_secs(1)), "the killed danger's checker {one} runs on");
    std::thread::sleep(Duration::from_millis(500));
    // On a busy machine `two` may have been the unoptimized checker, which its own danger stops once it
    // has built the optimized one.
    let two = if running(two) { two } else { checker_of(project, "second", &mut second) };
    let _reap = Reap(two);
    assert!(second.try_wait().unwrap().is_none(), "the danger that still runs has ended");
    signal(second.id(), "TERM");
    let _ = second.wait();
    assert!(ends_within(two, Duration::from_secs(1)));
}

/// A stand-in for Z3 or the checker for Go: it answers `--version`, and runs for minutes otherwise.
fn script(path: &Path) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, "#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'Z3 version 5.5.0 - 64 bit'; else exec sleep 611; fi\n").unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

#[test]
fn a_solver_and_a_go_checker_end_with_their_danger() {
    let project = Project::new("others");
    // The checker for Go is looked for beside `danger`.
    let danger = project.0.join("danger");
    fs::copy(env!("CARGO_BIN_EXE_danger"), &danger).unwrap();
    script(&project.0.join("danger-go-check"));
    script(&project.0.join("z3"));
    fs::write(project.0.join("m.dg"), "shared n: u64 = 0;\nproc p[i in 0..2] { fetch n += 1; }\ninvariant small: n <= 2;\n").unwrap();
    fs::write(project.0.join("m.go"), "package main\n\nfunc main() {}\n").unwrap();
    for (command, file) in [("prove", "m.dg"), ("check", "m.go")] {
        for sig in ["KILL", "INT"] {
            let mut command_line = Command::new(&danger);
            command_line
                .env("DANGER_HOME", project.0.join("runtime"))
                .env("DANGER_Z3", project.0.join("z3"))
                .env("DANGER_PROVE_ANSWERS", "off")
                .env_remove("DANGER_LIFELINE")
                .current_dir(&project.0)
                .args([command, file])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null());
            // A process that another test starts holds the new copy open for writing until it runs its
            // own program.
            let mut client = loop {
                match command_line.spawn() {
                    Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::sleep(Duration::from_millis(5)),
                    client => break client.unwrap(),
                }
            };
            let _client = Reap(client.id());
            let children = |named: &str| -> Vec<u32> {
                processes().into_iter().filter(|(_, parent, _, line)| *parent == client.id() && line.contains(named)).map(|(pid, ..)| pid).collect()
            };
            let deadline = Instant::now() + Duration::from_secs(60);
            while children("sleep 611").is_empty() {
                assert!(Instant::now() < deadline, "`danger {command} {file}` started nothing");
                std::thread::sleep(Duration::from_millis(20));
            }
            std::thread::sleep(Duration::from_millis(200));
            let (started, guard) = (children("sleep 611"), children(danger.to_str().unwrap()));
            let _reap: Vec<Reap> = started.iter().chain(&guard).map(|&pid| Reap(pid)).collect();
            // A Ctrl-C goes to the guard as well.
            guard.iter().filter(|_| sig == "INT").for_each(|&pid| signal(pid, sig));
            signal(client.id(), sig);
            let _ = client.wait();
            for pid in started.into_iter().chain(guard) {
                assert!(ends_within(pid, Duration::from_secs(1)), "`danger {command} {file}` got SIG{sig}, and {pid} runs on");
            }
        }
    }
}
