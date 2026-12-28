use super::quoted;
use crate::backend::{Backend, BuildHost};
use crate::home::Home;
use std::ffi::OsString;
use std::process::{Command, ExitCode};

fn version(tool: &str) -> Result<String, String> {
    let out = Command::new(tool).arg("--version").output().map_err(|_| {
        format!("{tool} is missing from PATH. Install Rust from https://rustup.rs.")
    })?;
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout)
            .lines()
            .next()
            .unwrap_or(tool)
            .to_string())
    } else {
        let msg = String::from_utf8_lossy(&out.stderr);
        Err(format!(
            "{tool} --version failed. {}",
            msg.lines().next().unwrap_or("Check your Rust toolchain.")
        ))
    }
}

struct Row {
    name: &'static str,
    state: &'static str,
    detail: String,
}

const INSTALL_CLANG: &str = "On Debian or Ubuntu run `sudo apt install clang-19 lld-19 llvm-19`. An older release gets them from https://apt.llvm.org.";

fn major_version(banner: &str) -> Option<u32> {
    let rest = &banner[banner.find("version ")? + "version ".len()..];
    rest.chars()
        .take_while(char::is_ascii_digit)
        .collect::<String>()
        .parse()
        .ok()
}

/// Whether this machine can finish an llvm build, which runs clang and ld.lld from PATH.
fn clang(on_path: impl Fn(&str) -> Option<String>) -> Result<String, String> {
    let named = |variable: &str| std::env::var(variable).ok().filter(|v| !v.is_empty());
    let clang = named("CLANG").map_or_else(
        || {
            ["clang-19", "clang-20", "clang-18", "clang"]
                .into_iter()
                .find_map(&on_path)
        },
        |tool| on_path(&tool),
    );
    let lld = named("LLD").is_some()
        || ["ld.lld", "ld.lld-19", "ld.lld-20", "ld.lld-18"]
            .into_iter()
            .any(|t| on_path(t).is_some());
    let missing = match (&clang, lld) {
        (Some(banner), true) => {
            return match major_version(banner) {
                Some(major) if major < 18 => Err(format!(
                    "{banner} is too old for the llvm back end. {INSTALL_CLANG}"
                )),
                _ => Ok(banner.clone()),
            };
        }
        (Some(_), false) => "ld.lld is",
        (None, true) => "clang is",
        (None, false) => "clang and ld.lld are",
    };
    Err(format!("{missing} missing from PATH, and `danger build` of a Cargo package needs clang-19 with lld. {INSTALL_CLANG}"))
}

fn duplicate_danger_on_path() -> Option<String> {
    let exe_name = format!("danger{}", std::env::consts::EXE_SUFFIX);
    let path_var = std::env::var_os("PATH")?;
    let mut found: Vec<std::path::PathBuf> = Vec::new();
    let mut canonicals: Vec<std::path::PathBuf> = Vec::new();
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(&exe_name);
        if !candidate.is_file() {
            continue;
        }
        let canon = candidate
            .canonicalize()
            .unwrap_or_else(|_| candidate.clone());
        // A Homebrew installation and the standalone installer can point
        // to byte-identical builds. Never run other PATH entries to compare.
        if !canonicals.contains(&canon)
            && !canonicals
                .iter()
                .any(|p| crate::checker_cache::identical(p, &canon))
        {
            canonicals.push(canon);
            found.push(candidate);
        }
    }
    if found.len() <= 1 {
        return None;
    }
    let active = found[0].display();
    let others = found[1..]
        .iter()
        .map(|p| p.display().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    Some(format!(
        "{active} runs first on PATH. A different build is installed at {others}. Check `danger --version` if you expected a different one."
    ))
}

pub(super) fn run(args: &[OsString]) -> Result<ExitCode, String> {
    let mut json = false;
    let mut probe = false;
    let mut backend = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--json") => json = true,
            Some("--probe") => probe = true,
            Some("--backend") => {
                backend = Some(Backend::parse(
                    args.next()
                        .and_then(|v| v.to_str())
                        .ok_or("--backend needs a name")?,
                )?)
            }
            Some(s) if s.starts_with("--backend=") => {
                backend = Some(Backend::parse(&s["--backend=".len()..])?)
            }
            _ => return Err("usage: danger doctor [--backend NAME] [--probe] [--json]".into()),
        }
    }
    if probe && matches!(backend, Some(Backend::Rustc | Backend::Go)) {
        return Err(
            "--probe tests the Rattle host. Omit --probe to inspect local compilers.".into(),
        );
    }
    let detected = crate::cli::detect_project()?;
    let go_mod = match &detected {
        Some(crate::cli::Project::Go(p)) => Some(p.clone()),
        _ => None,
    };
    let go_guide = go_mod.as_deref().map(crate::go::guide::GoGuide::inspect);
    let go_project = go_mod.is_some();
    let project = match &detected {
        Some(crate::cli::Project::Cargo(p)) => Some(p.clone()),
        Some(crate::cli::Project::Rattle(p)) => Some(p.clone()),
        _ => None,
    };
    let rattle_project = matches!(detected, Some(crate::cli::Project::Rattle(_)));
    let cargo = project
        .as_deref()
        .filter(|path| path.is_file())
        .map(super::CargoGuide::inspect);
    let mixed = cargo.as_ref().is_some_and(super::CargoGuide::mixed);
    let needs_mir = mixed && cargo.as_ref().is_some_and(super::CargoGuide::needs_mir);
    let local = mixed && cargo.as_ref().is_some_and(super::CargoGuide::runs_locally);
    let go_selected = backend == Some(Backend::Go) || (backend.is_none() && go_project);
    let rust = backend.map_or(!rattle_project && !go_project, |b| b == Backend::Rustc);
    let needs_cargo = rust || cargo.is_some() || go_guide.as_ref().is_some_and(|g| g.mixed());
    let mut rows = Vec::new();
    rows.push(Row {
        name: "Project",
        state: "info",
        detail: if let Some(ref gm) = go_mod {
            if json {
                gm.display().to_string()
            } else {
                let title = go_guide.as_ref().map_or("Go module", |g| g.title());
                format!("{title}  {}", gm.display())
            }
        } else {
            project
                .as_ref()
                .map(|p| {
                    if json {
                        return p.display().to_string();
                    }
                    let title = match &cargo {
                        Some(guide) => guide.title(),
                        None if super::rattle_entry(p) == Some("src/lib.rt") => "Rattle library",
                        None => "Rattle project",
                    };
                    format!("{title}  {}", p.display())
                })
                .unwrap_or_else(|| "No project here. Try `danger demo`.".into())
        },
    });
    if let Some(ref guide) = go_guide {
        if guide.mixed() {
            let names = guide
                .models
                .iter()
                .map(|(l, _)| format!("{l}.dg"))
                .collect::<Vec<_>>()
                .join(", ");
            rows.push(Row {
                name: "Models",
                state: "info",
                detail: format!(
                    "{} .dg model(s) ({names}); compiled via clean `go -overlay`.",
                    guide.models.len()
                ),
            });
        }
    } else if mixed {
        rows.push(Row {
            name: "Models",
            state: "info",
            detail: if local && needs_mir {
                "At least one model requires the MIR explorer in the Danger fork of Rattle.".into()
            } else if local {
                "Check and test run each .dg model locally without Cargo dependencies.".into()
            } else {
                "Check and test run each .dg model locally, or with the MIR explorer if it needs its package.".into()
            },
        });
    }
    let (go_state, go_detail) = match crate::go::go_version() {
        Ok(v) => ("ok", v),
        Err(message) => (if go_selected { "error" } else { "optional" }, message),
    };
    rows.push(Row {
        name: "go",
        state: go_state,
        detail: go_detail,
    });
    for tool in ["cargo", "rustc"] {
        let (state, detail) = match version(tool) {
            Ok(v) => ("ok", v),
            Err(message) => (if needs_cargo { "error" } else { "optional" }, message),
        };
        rows.push(Row {
            name: tool,
            state,
            detail,
        });
    }
    match Home::find() {
        Ok(home) => {
            rows.push(Row {
                name: "Runtime",
                state: "ok",
                detail: home.runtime().display().to_string(),
            });
            rows.push(Row {
                name: "Cache",
                state: "info",
                detail: home.work.display().to_string(),
            });
        }
        Err(e) => rows.push(Row {
            name: "Runtime",
            state: "error",
            detail: e,
        }),
    }
    let (state, detail) = match BuildHost::choose() {
        Ok(host) if probe => match host.probe(backend) {
            Ok(info) => ("ok", info),
            Err(e) => ("error", e),
        },
        Ok(host) => match host.description(backend) {
            Ok(info) => ("configured", info),
            Err(e) => ("error", e),
        },
        Err(e) if (!rust && !go_selected) || probe => ("error", e),
        Err(e)
            if std::env::var_os("DANGER_TOOLCHAIN").is_some()
                || std::env::var_os("RATTLE_SOURCES").is_some()
                || std::env::var_os("DANGER_FORK_ROOT").is_some()
                || std::env::var_os("RATTLE").is_some() =>
        {
            ("warning", e)
        }
        Err(_) if needs_mir && backend.is_none() => (
            "error",
            "See `danger help backends` for Rattle setup.".into(),
        ),
        Err(_) => (
            "optional",
            "No Rattle toolchain configured. See `danger help backends`.".into(),
        ),
    };
    let rattle_detail = detail.clone();
    rows.push(Row {
        name: "Rattle",
        state,
        detail,
    });
    let builds_with_llvm = backend == Some(Backend::Llvm) || (backend.is_none() && cargo.is_some());
    if cfg!(target_os = "linux") && builds_with_llvm && BuildHost::is_local() {
        let (state, detail) = match clang(|tool| version(tool).ok()) {
            Ok(found) => ("ok", found),
            Err(message) => (
                if backend.is_some() {
                    "error"
                } else {
                    "warning"
                },
                message,
            ),
        };
        rows.push(Row {
            name: "Clang",
            state,
            detail,
        });
    }
    if let Some(mismatch) = check_rattle_sources_mismatch() {
        rows.push(Row {
            name: "Sources",
            state: "warning",
            detail: mismatch,
        });
    }
    if let Some(shadow) = duplicate_danger_on_path() {
        rows.push(Row {
            name: "PATH",
            state: "warning",
            detail: shadow,
        });
    }
    let ok = rows.iter().all(|r| r.state != "error");
    if json {
        let entries = rows
            .iter()
            .map(|r| {
                format!(
                    "{{\"name\":{},\"status\":{},\"detail\":{}}}",
                    quoted(r.name),
                    quoted(r.state),
                    quoted(&r.detail)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        println!(
            "{{\"version\":{},\"ok\":{ok},\"checks\":[{entries}]}}",
            quoted(&crate::version())
        );
    } else {
        println!("{}\n", crate::version());
        for r in rows {
            println!(
                "  {:<9} {:<11} {}",
                r.name,
                r.state,
                r.detail.replace('\n', "\n                        ")
            );
        }
        if ok && go_selected {
            if go_guide.as_ref().is_some_and(|g| g.mixed()) {
                println!("\nTry `danger check` to verify .dg models and Go concurrency, or `danger build` / `danger test` via clean `-overlay`.");
            } else {
                println!("\nTry `danger check` to model-check Go concurrency, `danger test` for `go test`, or `danger init --model --go` to add a .dg model.");
            }
        } else if ok
            && !rust
            && project.as_deref().and_then(super::rattle_entry) == Some("src/lib.rt")
        {
            println!("\nTry `danger check` to type-check src/lib.rt or `danger build --verdict` to check its crate proofs.");
        } else if ok && rattle_project && !rust {
            if rattle_detail.contains("no --explore") {
                println!(
                    "\nBuild native executables with `danger build --backend {} --unproved`.",
                    backend.unwrap_or(Backend::RattleO3).name()
                );
            } else {
                println!(
                    "\nTry `danger check` to explore src/main.rt or `{}` to run it.",
                    super::projects::rattle_run()
                );
            }
            if project
                .as_ref()
                .is_some_and(|p| p.join("src/lib.rt").is_file())
            {
                println!("Use `danger check --lib` to type-check src/lib.rt.");
            }
        } else if ok && !rust && rattle_detail.contains("macOS ARM64 compiler") {
            let chosen = backend.unwrap_or(Backend::RattleO3).name();
            println!("\nBuild native macOS ARM64 executables with `danger build --backend {chosen} --unproved <file>`.");
        } else if !ok && backend == Some(Backend::Llvm) {
            println!("\nFor --backend llvm, build mir-llvm (`scripts/build-toolchain.sh`) and ensure clang (clang-19+) and ld.lld are on PATH on the build host.");
        } else if ok && mixed {
            println!("\nRun `danger check` for default schedules or `danger test --list` to preview all model checks.");
            println!("For Rust, use `danger check --cargo` or `danger test --cargo`.");
        } else if ok && rust {
            match cargo {
                Some(guide) if guide.workspace => println!(
                    "\nUse `danger check --workspace` for all members or `danger` in a member to see its models."
                ),
                Some(guide) if guide.models.is_none() => println!(
                    "\nUse `danger check --cargo` for Rust or `danger test --list` to inspect .dg models."
                ),
                Some(_) => println!(
                    "\nTry `danger check` to type-check Rust or `danger test` to run its tests."
                ),
                None => {
                    println!("\nTry `danger demo` to see a lost update and its failing schedule.")
                }
            }
        }
    }
    Ok(if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    })
}

/// Checks whether the configured Rattle compiler binary matches `RATTLE_SOURCES`.
/// Warns when an older binary lacks `--cfg` or `--panic` while the library sources use them.
fn check_rattle_sources_mismatch() -> Option<String> {
    let sources = std::env::var_os("RATTLE_SOURCES")?;
    let sources_path = std::path::Path::new(&sources);
    let rattle = std::env::var_os("RATTLE")
        .or_else(|| std::env::var_os("RATTLE_BIN"))
        .map(std::path::PathBuf::from)
        .or_else(|| {
            let candidate = sources_path.join("build/rattle");
            candidate.is_file().then_some(candidate)
        })?;
    let output = std::process::Command::new(&rattle)
        .arg("--help")
        .output()
        .ok()?;
    let help = format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let mut missing = Vec::new();
    if !help.contains("--cfg") {
        missing.push("--cfg");
    }
    let panicking = sources_path.join("library/core/src/panicking.rt");
    if panicking.is_file() {
        if let Ok(text) = std::fs::read_to_string(&panicking) {
            if text.contains("cfg(panic =") && !help.contains("--panic") {
                missing.push("--panic (needed for cfg(panic = ...) in core/src/panicking.rt)");
            }
        }
    }
    if missing.is_empty() {
        None
    } else {
        Some(format!(
            "Rattle binary {} may be out of sync with RATTLE_SOURCES={} (missing: {}). Rebuild or run `danger toolchain install`.",
            rattle.display(),
            sources_path.display(),
            missing.join(", ")
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::{clang, major_version};

    #[test]
    fn reads_clang_versions() {
        assert_eq!(
            major_version("Debian clang version 19.1.7 (3~deb12u1)"),
            Some(19)
        );
        assert_eq!(major_version("clang version 14.0.6"), Some(14));
        assert_eq!(major_version("something else"), None);
    }

    #[test]
    fn names_what_an_llvm_build_is_missing() {
        if std::env::var_os("CLANG").is_some() || std::env::var_os("LLD").is_some() {
            return;
        }
        let with = |tools: &'static [(&str, &str)]| {
            clang(move |t| {
                tools
                    .iter()
                    .find(|(name, _)| *name == t)
                    .map(|(_, v)| v.to_string())
            })
        };
        assert_eq!(
            with(&[
                ("clang-19", "clang version 19.1.7"),
                ("ld.lld-19", "LLD 19")
            ]),
            Ok("clang version 19.1.7".into())
        );
        assert!(with(&[])
            .unwrap_err()
            .starts_with("clang and ld.lld are missing"));
        assert!(with(&[("clang", "clang version 19.1.7")])
            .unwrap_err()
            .starts_with("ld.lld is missing"));
        assert!(
            with(&[("clang", "clang version 14.0.6"), ("ld.lld", "LLD 14")])
                .unwrap_err()
                .contains("too old")
        );
        assert!(with(&[])
            .unwrap_err()
            .contains("apt install clang-19 lld-19 llvm-19"));
    }
}
