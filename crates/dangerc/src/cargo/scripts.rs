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

fn host_target_triple() -> Option<String> {
    let output = Command::new("rustc").arg("-vV").output().ok()?;
    if !output.status.success() {
        return None;
    }
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .find_map(|line| line.strip_prefix("host: ").map(|s| s.trim().to_string()))
}

fn has_rustc_target(triple: &str) -> bool {
    let Ok(output) = Command::new("rustc")
        .args(["--print", "target-libdir", "--target", triple])
        .output()
    else {
        return false;
    };
    if !output.status.success() {
        return false;
    }
    let dir = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    dir.is_dir()
        && std::fs::read_dir(&dir).ok().is_some_and(|mut entries| {
            entries.any(|entry| {
                entry.ok().is_some_and(|e| {
                    e.file_name()
                        .to_str()
                        .is_some_and(|n| n.starts_with("libcore-") && n.ends_with(".rlib"))
                })
            })
        })
}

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

/// Results of `cargo check`: build-script outputs and per-package compiled artifact features.
#[derive(Clone, Debug, Default)]
pub struct Report {
    pub outputs: HashMap<String, Output>,
    pub artifacts: HashMap<String, Vec<String>>,
}

/// When a cross build reaches C code with no cross C toolchain, cc-rs's failure
/// names a tool the PATH lacks and tells the driver nothing about why it looked.
/// Point at the two ways out. Emits nothing for native builds or foreign errors.
fn cross_cc_hint(errors: &str, host_triple: Option<&str>, platform_triple: &str) -> String {
    if host_triple == Some(platform_triple) {
        return String::new();
    }
    if !(errors.contains("Compiler family detection failed")
        || errors.contains("failed to find tool \""))
    {
        return String::new();
    }
    let native = match host_triple {
        Some(host) => format!(" or build for this machine with `--target {host}`"),
        None => String::new(),
    };
    format!("The dependency crate compiled C for the cross target `{platform_triple}` and no cross C toolchain is in the PATH. Install the target's cross C toolchain{native}.\n")
}

/// Runs `cargo check` on the graph's root package, which runs every build script, and returns
/// what each printed, by package, along with the features Cargo actually enabled per package
/// (avoiding workspace-wide feature unification leaks from `cargo metadata`). `bin` limits the
/// check to one binary. When `allow_root_error` is set (for a root package containing `.dg`
/// modules that rustc does not read), a compile error confined to the root crate is ignored once
/// every build script and dependency succeeded.
pub fn run(
    graph: &Graph,
    work: &Path,
    selection: &Selection,
    bin: Option<&str>,
    release: bool,
    allow_root_error: bool,
) -> Result<Report, String> {
    // Keep Cargo's dependency diagnostics, including for mixed .dg roots.
    // A standalone crate without a build script has no inputs to prepare.
    let has_scripts = graph
        .packages
        .values()
        .any(|package| package.has_build_script);
    if graph.packages.len() == 1 && !has_scripts {
        return Ok(Report::default());
    }
    let mut command = Command::new("cargo");
    command
        .args(["check", "--message-format=json", "--manifest-path"])
        .arg(&graph.manifest)
        .arg("--target-dir")
        .arg(work.join("check"))
        .args(selection.arguments())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let platform = graph.platform;
    let host_triple = host_target_triple();
    let cross = host_triple.as_deref() != Some(platform.triple);
    // Cargo runs build scripts on the host, but their TARGET and CARGO_CFG_*
    // must describe the output. Host cfgs can select the wrong assembly kernel.
    // Ask Cargo even without a local rust-std. A .dg root can need only
    // its build script's output, with no Rust dependency to cross-compile.
    if cross && (has_scripts || has_rustc_target(platform.triple)) {
        command.args(["--target", platform.triple]);
    }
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
    let mut child = command
        .spawn()
        .map_err(|e| format!("cannot run cargo check: {e}"))?;
    let stdout = child
        .stdout
        .take()
        .ok_or("cargo check has no standard output")?;
    let stderr = child
        .stderr
        .take()
        .ok_or("cargo check has no standard error")?;
    let errors = std::thread::spawn(move || {
        let mut text = String::new();
        let _ = std::io::Read::read_to_string(&mut BufReader::new(stderr), &mut text);
        text
    });
    let mut outputs = HashMap::new();
    let mut artifacts: HashMap<String, Vec<String>> = HashMap::new();
    // json-render-diagnostics removes compiler-message records from stdout.
    // Keep the actual package IDs so that only expected mixed-root failures
    // are eligible for the fallback to Rattle.
    let mut root_error = false;
    let mut other_error = false;
    let mut rendered = String::new();
    for line in BufReader::new(stdout).lines() {
        let line = line.map_err(|e| format!("cannot read cargo check's output: {e}"))?;
        let Ok(message) = Json::parse(&line) else {
            continue;
        };
        match message.get("reason").str() {
            Some("build-script-executed") => {
                outputs
                    .entry(message.get("package_id").text().to_string())
                    .or_insert_with(|| read_output(&message));
            }
            Some("compiler-artifact") => {
                let is_runtime = message
                    .get("target")
                    .get("kind")
                    .array()
                    .iter()
                    .any(|kind| {
                        matches!(
                            kind.str(),
                            Some(
                                "bin"
                                    | "lib"
                                    | "rlib"
                                    | "dylib"
                                    | "cdylib"
                                    | "staticlib"
                                    | "proc-macro"
                            )
                        )
                    });
                if is_runtime {
                    let pkg_id = message.get("package_id").text().to_string();
                    let entry = artifacts.entry(pkg_id).or_default();
                    for feat in message.get("features").strings() {
                        if !entry.contains(&feat) {
                            entry.push(feat);
                        }
                    }
                }
            }
            Some("compiler-message") => {
                let diagnostic = message.get("message");
                let level = diagnostic.get("level").str();
                if matches!(level, Some("error" | "ice" | "failure-note")) {
                    if let Some(text) = diagnostic
                        .get("rendered")
                        .str()
                        .or_else(|| diagnostic.get("message").str())
                    {
                        rendered.push_str(text);
                        if !text.ends_with('\n') {
                            rendered.push('\n');
                        }
                    }
                }
                if matches!(level, Some("error" | "ice")) {
                    if level == Some("error")
                        && message.get("package_id").str() == Some(graph.root.as_str())
                        && message
                            .get("target")
                            .get("kind")
                            .array()
                            .iter()
                            .any(|kind| {
                                matches!(
                                    kind.str(),
                                    Some("bin" | "lib" | "rlib" | "dylib" | "cdylib" | "staticlib")
                                )
                            })
                    {
                        root_error = true;
                    } else {
                        other_error = true;
                    }
                }
            }
            _ => {}
        }
    }
    let status = child
        .wait()
        .map_err(|e| format!("cargo check failed: {e}"))?;
    let errors = errors.join().unwrap_or_default();
    if !status.success()
        && !(allow_root_error && root_error && !other_error && status.code() == Some(101))
    {
        let install = format!("rustup target add {}", platform.triple);
        let hint = if cross
            && has_scripts
            && !rendered.contains(&install)
            && !errors.contains(&install)
            && !has_rustc_target(platform.triple)
        {
            format!("The Rust target is missing. Install it with `{install}`.\n")
        } else {
            cross_cc_hint(
                &format!("{rendered}{errors}"),
                host_triple.as_deref(),
                platform.triple,
            )
        };
        return Err(format!(
            "Cargo could not prepare this package for Rattle.\n{hint}{rendered}{errors}"
        ));
    }
    Ok(Report { outputs, artifacts })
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
            let value = quoted
                .trim()
                .strip_prefix('"')
                .and_then(|it| it.strip_suffix('"'))
                .ok_or_else(malformed)?;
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
    use super::{cross_cc_hint, read_output, split_cfg};
    use crate::cargo::json::Json;

    #[test]
    fn hints_the_missing_cross_c_toolchain_only_on_cross_failures() {
        let failure = r#"cargo:warning=Compiler family detection failed due to error: ToolNotFound: failed to find tool "x86_64-linux-gnu-gcc": No such file or directory"#;
        let host = "aarch64-unknown-linux-gnu";
        let hint = cross_cc_hint(failure, Some(host), "x86_64-unknown-linux-gnu");
        assert!(hint.contains("cross C toolchain"), "got: {hint}");
        assert!(
            hint.contains("--target aarch64-unknown-linux-gnu"),
            "got: {hint}"
        );
        // A native build (or a non-cross failure) gets no hint.
        assert_eq!(cross_cc_hint(failure, Some(host), host), "");
        assert_eq!(
            cross_cc_hint(failure, None, "x86_64-unknown-linux-gnu"),
            "The dependency crate compiled C for the cross target `x86_64-unknown-linux-gnu` and no cross C toolchain is in the PATH. Install the target's cross C toolchain.\n"
        );
        assert_eq!(
            cross_cc_hint(
                "another script failed",
                Some(host),
                "x86_64-unknown-linux-gnu"
            ),
            ""
        );
    }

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
        assert_eq!(
            split_cfg("level=\"3\"").unwrap(),
            ("level".to_string(), Some("3".to_string()))
        );
        assert_eq!(split_cfg("fast").unwrap(), ("fast".to_string(), None));
        assert!(split_cfg("level=3").is_err());
    }
}
