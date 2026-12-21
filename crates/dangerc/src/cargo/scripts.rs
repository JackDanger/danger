//! Build scripts, compiled and run by Cargo itself. `cargo check` builds and runs every build
//! script of the graph with the environment Cargo gives it, `DEP_*` metadata, `OUT_DIR` and the
//! profile included, and reports what each printed as a `build-script-executed` message. Danger
//! keeps those reports, so a script's `cargo:` lines mean what they mean under Cargo.

use std::collections::HashMap;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use super::json::Json;
use super::metadata::{Graph, Selection};

/// What one build script printed.
#[derive(Clone, Debug, Default)]
pub struct Output {
    /// Each `cargo:rustc-cfg`, as `name` or `name="value"`.
    pub cfgs: Vec<String>,
    /// Each `cargo:rustc-env`.
    pub env: Vec<(String, String)>,
    pub out_dir: Option<PathBuf>,
    /// Each `cargo:rustc-link-lib`.
    pub linked_libs: Vec<String>,
    pub linked_paths: Vec<String>,
}

/// Runs `cargo check` on the graph's root package, which runs every build script, and returns
/// what each printed, by package. `bin` limits the check to one binary. When `allow_root_error`
/// is set (for a root package containing `.dg` modules that rustc does not read), a compile error
/// confined to the root crate is ignored once every build script and dependency succeeded.
pub fn run(
    graph: &Graph,
    work: &Path,
    selection: &Selection,
    bin: Option<&str>,
    release: bool,
    allow_root_error: bool,
) -> Result<HashMap<String, Output>, String> {
    let mut command = Command::new("cargo");
    command
        .args(["check", "--message-format=json-render-diagnostics", "--offline", "--locked", "--manifest-path"])
        .arg(&graph.manifest)
        .arg("--config")
        .arg(&graph.config)
        .arg("--target-dir")
        .arg(work.join("check"))
        .args(selection.arguments())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    match bin {
        Some(name) => {
            command.args(["--bin", name]);
        }
        None => {
            command.arg("--lib");
        }
    }
    if release {
        command.arg("--release");
    }
    let mut child = command.spawn().map_err(|e| format!("cannot run cargo check: {e}"))?;
    let stdout = child.stdout.take().ok_or("cargo check has no standard output")?;
    let stderr = child.stderr.take().ok_or("cargo check has no standard error")?;
    let errors = std::thread::spawn(move || {
        let mut text = String::new();
        let _ = std::io::Read::read_to_string(&mut BufReader::new(stderr), &mut text);
        text
    });
    let mut outputs = HashMap::new();
    let mut non_root_error = false;
    for line in BufReader::new(stdout).lines() {
        let line = line.map_err(|e| format!("cannot read cargo check's output: {e}"))?;
        let Ok(message) = Json::parse(&line) else { continue };
        match message.get("reason").str() {
            Some("build-script-executed") => {
                outputs.entry(message.get("package_id").text().to_string()).or_insert_with(|| read_output(&message));
            }
            Some("compiler-message") if message.get("message").get("level").str() == Some("error") => {
                if message.get("package_id").str() != Some(graph.root.as_str()) {
                    non_root_error = true;
                }
            }
            _ => {}
        }
    }
    let status = child.wait().map_err(|e| format!("cargo check failed: {e}"))?;
    let errors = errors.join().unwrap_or_default();
    if !status.success() && !(allow_root_error && !non_root_error) {
        return Err(format!(
            "cargo check failed, so rustc rejects this package and its build scripts may not have run; Danger reads a subset of what rustc accepts:\n{errors}"
        ));
    }
    Ok(outputs)
}

fn read_output(message: &Json) -> Output {
    let env = message
        .get("env")
        .array()
        .iter()
        .filter_map(|pair| match pair.array() {
            [name, value] => Some((name.text().to_string(), value.text().to_string())),
            _ => None,
        })
        .collect();
    Output {
        cfgs: message.get("cfgs").strings(),
        env,
        out_dir: message.get("out_dir").str().map(PathBuf::from),
        linked_libs: message.get("linked_libs").strings(),
        linked_paths: message.get("linked_paths").strings(),
    }
}

/// A build script's `cargo:rustc-cfg` as the fork's `--cfg` takes it, or as a feature when it
/// sets `feature`: `(name, value)`.
pub fn split_cfg(cfg: &str) -> Result<(String, Option<String>), String> {
    let malformed = || format!("a build script printed a cfg the fork cannot take: `{cfg}`");
    match cfg.split_once('=') {
        Some((name, quoted)) => {
            let value = quoted.trim().strip_prefix('"').and_then(|it| it.strip_suffix('"')).ok_or_else(malformed)?;
            if value.contains('"') || value.contains('\\') {
                return Err(malformed());
            }
            Ok((name.trim().to_string(), Some(value.to_string())))
        }
        None => Ok((cfg.trim().to_string(), None)),
    }
}

#[cfg(test)]
mod tests {
    use super::{read_output, split_cfg};
    use crate::cargo::json::Json;

    #[test]
    fn reads_a_build_script_report() {
        let message = Json::parse(
            r#"{"reason":"build-script-executed","package_id":"p","linked_libs":["z"],"linked_paths":[],"cfgs":["fast","level=\"3\""],"env":[["A","1"]],"out_dir":"/o"}"#,
        )
        .unwrap();
        let output = read_output(&message);
        assert_eq!(output.cfgs, vec!["fast", "level=\"3\""]);
        assert_eq!(output.env, vec![("A".to_string(), "1".to_string())]);
        assert_eq!(output.linked_libs, vec!["z"]);
        assert_eq!(split_cfg("level=\"3\"").unwrap(), ("level".to_string(), Some("3".to_string())));
        assert_eq!(split_cfg("fast").unwrap(), ("fast".to_string(), None));
        assert!(split_cfg("level=3").is_err());
    }
}
