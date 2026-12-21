//! Preserve Cargo's own argument parser, workspace discovery, configuration,
//! diagnostics, signals and artifact paths for ordinary host builds.
use std::ffi::OsString;
use std::path::Path;
use std::process::{Command, ExitCode};

pub fn host_build(args: &[OsString]) -> Result<Option<ExitCode>, String> {
    let Some((command, rest)) = args.split_first() else {
        return Ok(None);
    };
    if command != "build" && command != "run" {
        return Ok(None);
    }
    if rest.iter().take_while(|s| *s != "--").any(|s| {
        matches!(
            s.to_str(),
            Some(
                "--backend"
                    | "--unproved"
                    | "--verdict"
                    | "--trust-deps"
                    | "--target-cpu"
                    | "--variant"
                    | "-o"
                    | "--output"
            )
        )
    }) {
        return Ok(None);
    }

    let mut cargo = Command::new("cargo");
    cargo.arg(command);
    if let Some(input) = rest
        .first()
        .filter(|s| !s.as_encoded_bytes().starts_with(b"-"))
    {
        // Danger's positional form also accepts source files and mixed packages.
        let Some(manifest) = super::manifest_of(Path::new(input)) else {
            return Ok(None);
        };
        if !super::dg_modules(manifest.parent().unwrap_or(Path::new(".")))?.is_empty() {
            return Ok(None);
        }
        cargo.arg("--manifest-path").arg(manifest).args(&rest[1..]);
    } else {
        cargo.args(rest);
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        Err(format!(
            "cannot run cargo {}: {}",
            command.to_string_lossy(),
            cargo.exec()
        ))
    }
    #[cfg(not(unix))]
    {
        let status = cargo
            .status()
            .map_err(|e| format!("cannot run cargo: {e}"))?;
        Ok(Some(ExitCode::from(status.code().unwrap_or(1) as u8)))
    }
}
