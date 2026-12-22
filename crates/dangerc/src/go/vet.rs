//! Go 1.24 started resolving overlay paths in vet.cfg. Earlier releases
//! need the same mapping for vet that they already apply to the compiler.
use std::ffi::OsString;
use std::path::Path;
use std::process::Command;

// GOFLAGS and -toolexec use Go's cmd/internal/quoted syntax. A quoted
// field starts with its delimiter and is taken literally up to its match.
fn default_tool(mut flags: &str) -> Option<&str> {
    let mut tool = None;
    while !flags.trim_start().is_empty() {
        flags = flags.trim_start();
        let (flag, rest) = match flags.as_bytes()[0] {
            q @ (b'\'' | b'"') => flags[1..].split_once(q as char)?,
            _ => flags.split_once(char::is_whitespace).unwrap_or((flags, "")),
        };
        if let Some(value) = flag.trim_start_matches('-').strip_prefix("toolexec=") {
            tool = Some(value);
        }
        flags = rest;
    }
    tool
}

fn quote(path: &Path) -> Result<String, String> {
    let path = path.to_str().ok_or("Go tool paths must be UTF-8")?;
    if !path.contains('"') {
        Ok(format!("\"{path}\""))
    } else if !path.contains('\'') {
        Ok(format!("'{path}'"))
    } else {
        Err(format!("Go cannot quote {path} for -toolexec"))
    }
}

pub(super) fn tool(
    dir: &Path,
    overlay: &Path,
    explicit: Option<&str>,
    verbose: bool,
) -> Result<Option<OsString>, String> {
    // Query the version selected by this module, including GOTOOLCHAIN.
    // If go env fails, leave the original diagnostic to go test.
    let Ok(env) = Command::new("go")
        .args(["env", "GOVERSION", "GOFLAGS"])
        .current_dir(dir)
        .output()
    else {
        return Ok(None);
    };
    let values = String::from_utf8_lossy(&env.stdout);
    let Some((version, defaults)) = values.split_once('\n') else {
        return Ok(None);
    };
    let minor = version.strip_prefix("go1.").and_then(|v| {
        v.split(|c: char| !c.is_ascii_digit())
            .next()?
            .parse::<u32>()
            .ok()
    });
    if !env.status.success() || !minor.is_some_and(|n| n < 24) {
        return Ok(None);
    }
    // The last -toolexec overrides earlier flags, including GOFLAGS.
    // Keep the original command and all its arguments after our prefix.
    let tool = explicit.or_else(|| default_tool(defaults)).unwrap_or("");
    let helper = super::ensure_go_checker(verbose)?;
    let prefix = format!(
        "-toolexec={} --overlay-vet {} {tool}",
        quote(&helper)?,
        quote(overlay)?
    );
    Ok(Some(prefix.into()))
}
