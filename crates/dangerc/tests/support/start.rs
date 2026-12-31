//! The `danger` under test. Every test starts it here, so none depends on the settings of the shell
//! that the tests run in.

#![allow(dead_code)]

use std::process::Command;

/// What the runner of the tests may set for `danger` too: where to share what is named by its
/// content, and whether to ask the solver again what it has already answered.
const KEPT: [&str; 2] = ["DANGER_SHARED_DIR", "DANGER_PROVE_ANSWERS"];

const TOOLCHAIN: [&str; 6] = ["DANGER_BUILD_HOST", "DANGER_FORK_ROOT", "DANGER_HOME", "DANGER_TOOLCHAIN", "RATTLE", "RATTLE_SOURCES"];

fn is_setting(name: &str) -> bool {
    ["DANGER_", "RATTLE"].iter().any(|p| name.starts_with(p)) && !KEPT.contains(&name)
}

/// `danger` without a toolchain or an option from the environment.
pub fn danger() -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_danger"));
    for (name, _) in std::env::vars_os() {
        if name.to_str().is_some_and(is_setting) {
            c.env_remove(name);
        }
    }
    c
}

/// `danger` ready to run proofs using the built-in pure-`.dg` solver.
pub fn prover() -> Command {
    danger()
}

/// `danger` with the Rattle toolchain that the environment names.
pub fn with_toolchain() -> Command {
    let mut c = prover();
    c.envs(TOOLCHAIN.iter().filter_map(|name| Some((name, std::env::var_os(name)?))));
    c
}

/// The built-in pure-`.dg` solver is always available with zero external dependencies.
pub fn live_z3() -> bool {
    true
}

/// Kept for compatibility with tests that previously required an external `z3` binary.
pub fn needs_z3() {}
