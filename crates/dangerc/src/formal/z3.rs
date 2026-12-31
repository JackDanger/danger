//! The built-in pure-`.dg` SMT solver (`z3_dg`) that `--prove` and `danger prove` run.
//!
//! All proofs execute directly in-process with zero external Z3 binary, zero downloads,
//! and live RUP + Farkas + EUF + model self-checking.
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

/// The solver version identifier stamped into `.proof` files, lockfiles, and receipts.
pub(crate) const Z3_REQUIRED_VERSION: &str = "5.5.0";

/// Registers the built-in pure-`.dg` solver with `danger-rt::engines::smt_induction` and
/// returns the current `danger` binary path (used to key answer caches and to invoke
/// `danger z3` from downstream tools such as `mir-llvm --verify-codegen`).
pub(crate) fn prepare() -> Result<PathBuf, String> {
    static PREPARED: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    super::control::remember_answers();
    PREPARED
        .get_or_init(|| {
            danger_rt::engines::smt_induction::set_in_process_solver(
                super::control::solver::z3_dg::cli::eval_in_process,
            );
            let exe = std::env::current_exe()
                .map_err(|e| format!("cannot locate current danger binary for built-in solver: {e}"))?;
            danger_rt::engines::smt_induction::set_z3_path(exe.clone());
            Ok(exe)
        })
        .clone()
}

/// The current `danger` binary holding the built-in solver, used to key cached solver answers.
pub(crate) fn program() -> Option<PathBuf> {
    std::env::current_exe().ok()
}

/// Spawns `danger z3` for callers that specifically need a subprocess SMT-LIB2 CLI.
#[allow(dead_code)]
pub(crate) fn command() -> Command {
    let exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("danger"));
    let mut cmd = Command::new(exe);
    cmd.arg("z3");
    cmd
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builtin_solver_prepares_in_process_without_external_z3() {
        let exe = prepare().expect("built-in solver always prepares");
        assert!(exe.is_file(), "expected current danger executable: {}", exe.display());
        assert!(danger_rt::engines::smt_induction::z3_available());
    }
}
