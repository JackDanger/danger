use crate::{Backend, Explorer, Invocation};

/// Validate all Danger-only options before generating files or connecting to
/// a compiler. An ignored proof or exploration option could mislead a caller.
pub(crate) fn options(inv: &Invocation, cargo: bool, rust: bool) -> Result<(), String> {
    let cmd = inv.command.as_str();
    let compile = matches!(cmd, "build" | "run");
    let checking = matches!(cmd, "check" | "test");
    let local_rust =
        rust && inv.explorer.is_none() && inv.backend.unwrap_or(Backend::Rustc) == Backend::Rustc;
    if inv.rattle_deps
        && (cargo
            || rust
            || inv.file.extension().is_some_and(|s| s == "dg")
            || !matches!(cmd, "check" | "run" | "build"))
    {
        return Err("--rattle-deps requires a Rattle project with a BUILD.bazel. Cargo resolves Rust dependencies automatically.".into());
    }
    if inv.watch {
        if cmd != "build" {
            return Err("--watch applies only to `danger build`".into());
        }
        if inv.on_host {
            return Err("--watch cannot be combined with --on-host".into());
        }
        if inv.rattle_deps {
            return Err("--watch does not yet support --rattle-deps".into());
        }
        if inv.file.extension().is_some_and(|e| e == "dg") {
            return Err("--watch currently supports Cargo projects, .rs files, and .rt files".into());
        }
        if matches!(inv.backend, Some(b) if b != Backend::Rattle) {
            return Err("--watch requires --backend rattle".into());
        }
        if inv.verdict == Some(true) {
            return Err("--watch does not support --verdict (omit --verdict or pass --unproved)".into());
        }
    }
    if inv.on_host {
        if cmd != "run" || inv.output.is_some() {
            return Err(
                "--on-host is for run. Omit --output to execute without downloading.".into(),
            );
        }
        let rattle_input = !cargo && !rust && !inv.file.extension().is_some_and(|v| v == "dg");
        if inv.backend == Some(Backend::Rustc) || (inv.backend.is_none() && !rattle_input) {
            return Err(
                "--on-host needs a Rattle backend. Try `danger run --backend rattle --on-host`."
                    .into(),
            );
        }
    }
    if inv.json && (!checking || (local_rust && cmd == "test")) {
        return Err("--json is for checks and model tests. With Cargo use --message-format=json.".into());
    }
    if inv.json && inv.verbose {
        return Err("choose either --json or --verbose".into());
    }
    if inv.explorer.is_some() && !checking {
        return Err("--explorer applies only to `danger check` and `danger test`".into());
    }
    if inv.backend.is_some() && !compile {
        return Err("--backend selects a compiler for build or run. Use --explorer mir to explore schedules.".into());
    }
    if inv.list && (cmd != "test" || rust) {
        return Err(
            "--list shows .dg model expectations. For Rust tests use `danger test -- --list`."
                .into(),
        );
    }
    if inv.quick && cmd != "test" {
        return Err("--quick skips slow expectations in `danger test`".into());
    }
    if inv.fine && !checking {
        return Err("--fine applies only to check and test".into());
    }
    if inv.protect_specs.is_some()
        && (!checking || !(cargo || inv.file.extension().is_some_and(|e| e == "dg")))
    {
        return Err("--protect-specs applies to check, test, audit, and prove on .dg models or Cargo packages".into());
    }
    if inv.receipt.is_some()
        && (!checking || !(cargo || inv.file.extension().is_some_and(|e| e == "dg")))
    {
        return Err("--receipt applies to check, test, audit, and prove on .dg models or Cargo packages".into());
    }
    if inv.edition.is_some() && !rust {
        return Err(
            "--edition is for standalone .rs files. Cargo uses the edition in Cargo.toml.".into(),
        );
    }
    if inv.output.is_some()
        && !compile
        && !inv.functions
        && inv.records.is_none()
        && !(inv.command == "check" && inv.prove && rust && !cargo && inv.file.extension().is_some_and(|s| s == "rs"))
    {
        return Err("--output applies only to build and run, `check --prove`, and `emit --functions`, `emit --records` and `emit --abi`".into());
    }
    if (inv.target.is_some()
        || inv.verdict.is_some()
        || inv.machine.is_some()
        || inv.trust_deps
        || inv.target_cpu.is_some())
        && !compile
    {
        return Err("target and proof options apply only to build and run".into());
    }
    if inv.release && !(compile || local_rust) {
        return Err("--release applies to builds and Rust tests or type checks".into());
    }
    if inv.trust_deps && !cargo {
        return Err("--trust-deps applies only to Cargo packages".into());
    }
    if inv.lib && (inv.bin.is_some() || cmd == "run" || (cargo && inv.output.is_some())) {
        return Err("--lib cannot be combined with --bin, run or a Cargo --output".into());
    }
    if inv.lib
        && !cargo
        && (!matches!(cmd, "check" | "build")
            || (cmd == "check" && inv.file.extension().is_some_and(|ext| ext == "dg")))
    {
        return Err("--lib is for Cargo projects, standalone .rs or .rt libraries, and `danger build FILE.dg --lib` (a static library)".into());
    }
    if !cargo && (inv.bin.is_some() || inv.module.is_some() || inv.selection != Default::default())
    {
        return Err(
            "--bin, --module, Cargo features and dependency options need a Cargo.toml".into(),
        );
    }
    if inv.module.is_some() && !checking {
        return Err("--module selects a model for check or test".into());
    }
    if inv.spec.is_some() && cmd != "check" {
        return Err("--spec selects a specification for `danger check`".into());
    }
    if inv.model.is_some() && !matches!(cmd, "check" | "emit") {
        return Err("--model selects model parameters for check or emit".into());
    }
    if !inv.variants.is_empty() && matches!(cmd, "test" | "emit") {
        return Err("use `danger check --variant NAME` for one variant. `danger test` reads variants from expect lines.".into());
    }
    if matches!(cmd, "build" | "emit") && !inv.passthrough.is_empty() {
        return Err("arguments after -- are for run, test or check".into());
    }
    if rust && cmd == "test" && (inv.explorer.is_some() || inv.quick || inv.fine) {
        return Err("standalone .rs tests use rustc --test. Use `danger check FILE.rs --explorer mir` for schedules.".into());
    }
    if local_rust && cmd == "check" && (inv.fine || !inv.passthrough.is_empty()) {
        return Err("a Rust type check does not explore schedules. Add --explorer mir to explore this program.".into());
    }
    if inv.target_cpu.is_some() && matches!(inv.backend, Some(Backend::Rattle | Backend::RattleO3))
    {
        return Err("--target-cpu requires --backend rustc or --backend llvm".into());
    }
    if inv.verdict == Some(false)
        && (inv.backend == Some(Backend::Rustc)
            || (inv.backend.is_none()
                && (rust || inv.file.extension().is_some_and(|e| e == "dg"))))
    {
        return Err(
            "rustc builds do not request proofs. Omit --unproved or choose a Rattle backend."
                .into(),
        );
    }
    if cargo
        && inv.explorer == Some(Explorer::Prototype)
        && (inv.lib || inv.bin.is_some() || inv.selection != Default::default())
    {
        return Err("--explorer local checks standalone .dg files. Cargo targets, features and dependency options need --explorer mir.".into());
    }
    if ((!cargo && !rust && inv.explorer.is_none()) || inv.explorer == Some(Explorer::Prototype))
        && cmd == "test"
        && inv.fine
    {
        return Err(
            "local tests already run both atomicity modes. Omit --fine or use --explorer mir."
                .into(),
        );
    }
    Ok(())
}
