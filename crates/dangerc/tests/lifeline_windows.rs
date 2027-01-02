//! On Windows too a checker ends with the `danger` that started it. `lifeline.rs` says the same of Unix.

#![cfg(windows)]

#[path = "support/start.rs"]
mod start;

use std::ffi::c_void;
use std::fs;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

/// Few states, each slow to find: nothing but the end of its `danger` stops its checker.
const SLOW: &str = include_str!("support/slow.dg");

#[link(name = "kernel32")]
unsafe extern "system" {
    fn OpenProcess(access: u32, inherit: i32, pid: u32) -> *mut c_void;
    fn WaitForSingleObject(handle: *mut c_void, millis: u32) -> u32;
    fn TerminateProcess(handle: *mut c_void, code: u32) -> i32;
    fn CloseHandle(handle: *mut c_void) -> i32;
}

/// A process that is ended when the test ends, if it still runs. The open handle keeps its number from going to another.
struct Process(*mut c_void);

impl Process {
    fn open(pid: u32) -> Option<Self> {
        // SAFETY: SYNCHRONIZE and PROCESS_TERMINATE are all that the calls below need.
        let handle = unsafe { OpenProcess(0x0010_0000 | 1, 0, pid) };
        (!handle.is_null()).then_some(Self(handle))
    }

    fn ends_within(&self, time: Duration) -> bool {
        // SAFETY: the handle is open until `self` is dropped.
        unsafe { WaitForSingleObject(self.0, time.as_millis().try_into().unwrap()) == 0 }
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        // SAFETY: as above, and it is not used again.
        unsafe {
            TerminateProcess(self.0, 1);
            CloseHandle(self.0);
        }
    }
}

/// The children of `parent` whose program has `named` in its name.
fn children(parent: &Child, named: &str) -> Vec<u32> {
    let ask = format!("Get-CimInstance Win32_Process -Filter 'ParentProcessId={}' | ForEach-Object {{ \"$($_.ProcessId) $($_.Name)\" }}", parent.id());
    let out = Command::new("powershell").args(["-NoProfile", "-Command", &ask]).output().unwrap();
    let said = String::from_utf8_lossy(&out.stdout);
    said.lines().filter_map(|line| line.trim().split_once(' ')).filter(|(_, name)| name.to_lowercase().contains(named)).filter_map(|(pid, _)| pid.parse().ok()).collect()
}

/// The child that `parent` has run for two seconds, past a checker's short first try.
fn child_of(parent: &mut Child, named: &str, said: &dyn Fn() -> String) -> Process {
    let deadline = Instant::now() + Duration::from_secs(600);
    while Instant::now() < deadline {
        if let Some(status) = parent.try_wait().unwrap() {
            panic!("it ended with {status} before its child had run for long:\n{}", said());
        }
        for pid in children(parent, named) {
            if let Some(process) = Process::open(pid) {
                if !process.ends_within(Duration::from_secs(2)) {
                    return process;
                }
            }
        }
        std::thread::sleep(Duration::from_millis(200));
    }
    panic!("it never ran a child for long:\n{}", said());
}

#[test]
fn a_checker_ends_with_the_danger_that_started_it() {
    let dir: PathBuf = std::env::temp_dir().join(format!("danger-lifeline-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("slow.dg"), SLOW).unwrap();
    for command in ["check", "test"] {
        let log = dir.join(format!("{command}.err"));
        let mut danger = start::danger()
            .current_dir(&dir)
            .args([command, "slow.dg"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(fs::File::create(&log).unwrap())
            .spawn()
            .unwrap();
        let checker = child_of(&mut danger, "-check", &|| fs::read_to_string(&log).unwrap_or_default());
        danger.kill().unwrap();
        danger.wait().unwrap();
        assert!(checker.ends_within(Duration::from_secs(1)), "`danger {command}` was killed, and its checker runs on");
    }
    fs::remove_dir_all(&dir).unwrap();
}

/// What the test above would see without the job object: Windows ends no child with its parent.
#[test]
fn a_child_of_another_program_outlives_it() {
    let mut parent = Command::new("cmd").args(["/c", "ping -n 60 127.0.0.1"]).stdin(Stdio::null()).stdout(Stdio::null()).spawn().unwrap();
    let child = child_of(&mut parent, "ping", &String::new);
    parent.kill().unwrap();
    parent.wait().unwrap();
    assert!(!child.ends_within(Duration::from_secs(1)));
}
