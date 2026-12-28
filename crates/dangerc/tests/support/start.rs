//! The `danger` under test. Every test starts it here, so none depends on the settings of the shell
//! that the tests run in.

#![allow(dead_code)]

use std::ffi::OsString;
use std::process::Command;

/// What the runner of the tests may set for `danger` too: where to share what is named by its
/// content, and whether to ask Z3 again what it has already answered.
const KEPT: [&str; 2] = ["DANGER_SHARED_DIR", "DANGER_PROVE_ANSWERS"];

const TOOLCHAIN: [&str; 6] = ["DANGER_BUILD_HOST", "DANGER_FORK_ROOT", "DANGER_HOME", "DANGER_TOOLCHAIN", "RATTLE", "RATTLE_SOURCES"];

fn is_setting(name: &str) -> bool {
    ["DANGER_", "RATTLE"].iter().any(|p| name.starts_with(p)) && !KEPT.contains(&name)
}

/// `danger` without a toolchain, a solver or an option from the environment.
pub fn danger() -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_danger"));
    for (name, _) in std::env::vars_os() {
        if name.to_str().is_some_and(is_setting) {
            c.env_remove(name);
        }
    }
    c
}

/// `danger` with the real solver.
pub fn prover() -> Command {
    let mut c = danger();
    c.envs(chosen_z3().map(|z3| ("DANGER_Z3", z3)));
    c
}

/// `danger` with the Rattle toolchain that the environment names.
pub fn with_toolchain() -> Command {
    let mut c = prover();
    c.envs(TOOLCHAIN.iter().filter_map(|name| Some((name, std::env::var_os(name)?))));
    c
}

fn chosen_z3() -> Option<OsString> {
    std::env::var_os("DANGER_Z3").filter(|v| !v.is_empty())
}

/// The real solver: the one `DANGER_Z3` names, or else `z3` on PATH.
pub fn real_z3() -> OsString {
    chosen_z3().unwrap_or_else(|| "z3".into())
}

/// Whether there is a solver. CI installs one, so its absence there is a failure.
pub fn live_z3() -> bool {
    let live = Command::new(real_z3()).arg("--version").output().is_ok_and(|out| out.status.success());
    assert!(live || std::env::var_os("CI").is_none(), "CI runs the solver cases: put z3 on PATH");
    live
}

/// Fails without a solver, for a test that checks nothing then.
pub fn needs_z3() {
    let live = Command::new(real_z3()).arg("--version").output().is_ok_and(|out| out.status.success());
    assert!(live, "install z3 and put it on PATH: without it this test checks nothing");
}
