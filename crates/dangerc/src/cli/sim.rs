//! Reuse the same checker binary, features, model and inputs as a local search.
use std::ffi::OsString;
use std::path::Path;
use std::process::{Command, ExitCode};

pub(super) fn run(options: &[OsString]) -> Result<ExitCode, String> {
    let (file, options) = options
        .split_first()
        .ok_or("usage: danger sim FILE.dg [OPTIONS]")?;
    let file = Path::new(file);
    if file.extension().is_none_or(|ext| ext != "dg") {
        return Err("danger sim takes a .dg model".into());
    }
    let mut args = options
        .iter()
        .map(|a| a.to_str().ok_or("expected a UTF-8 option"));
    let (mut model, mut spec, mut variants, mut fine) = (None, None, Vec::new(), false);
    let mut simulation = Vec::new();
    while let Some(arg) = args.next() {
        let flag = arg?;
        if flag == "--fine" {
            fine = true;
            continue;
        }
        let value = args
            .next()
            .ok_or_else(|| format!("{flag} needs a value"))??;
        match flag {
            "--variant" => variants.push(value.to_owned()),
            "--model" => model = Some(value),
            "--spec" => spec = Some(value),
            "--seed" | "--seeds" | "--steps" | "--fault" | "--write-trace" => simulation.extend([flag, value]),
            _ => return Err(format!("unknown simulation option {flag}")),
        }
    }
    danger_rt::check::sim::Config::parse(simulation.iter().map(|s| s.to_string()))?;
    let source = crate::Source::load(file)?;
    if source.program.unwinds {
        return Err("danger sim requires a model supported by the local explorer".into());
    }
    source.validate_case(&variants, model, spec)?;
    let binary = source.checker(model, &variants, crate::Tier::Quick)?;
    let mut cmd = Command::new(binary);
    cmd.env_remove("DANGER_SPEC")
        .env_remove(danger_rt::claims::ANSWERS);
    if let Some(name) = spec {
        cmd.env("DANGER_SPEC", name);
    }
    if fine {
        cmd.arg("--fine");
    }
    cmd.arg("--simulate").args(simulation);
    let status = crate::quick::started(|| cmd.status())
        .map_err(|e| format!("cannot start simulation: {e}"))?;
    Ok(ExitCode::from(crate::backend::code_of(status) as u8))
}
