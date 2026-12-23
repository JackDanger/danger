//! First-run guidance must work offline without building or changing the checkout.
use super::{hint, shell_arg};
use crate::cargo::{model_modules, models};
use crate::{Explorer, Source, Verdict};
use std::path::{Path, PathBuf};

#[derive(Default)]
pub(crate) struct CargoGuide {
    pub(super) workspace: bool,
    pub(crate) rattle_port: bool,
    virtual_root: bool,
    pub(crate) submodule_hint: Option<String>,
    package: Option<String>,
    pub(super) models: Option<Vec<(String, PathBuf)>>,
}

/// Only suggest submodules referenced by missing Cargo path dependencies.
/// Cloning a dependency changes the checkout, so discovery stays read-only.
fn submodule_hint(manifest: &Path, contents: &str) -> Option<String> {
    let dir = manifest.parent()?;
    if !dir.join(".git").exists() {
        return None;
    }
    let gitmodules = std::fs::read_to_string(dir.join(".gitmodules")).ok()?;
    let mut missing = Vec::new();
    for line in gitmodules.lines() {
        let Some((key, value)) = line.split_once('=') else {
            continue;
        };
        let path = value.trim().trim_matches('"');
        if key.trim() != "path"
            || !path.split('/').all(|part| {
                !part.is_empty()
                    && !part.starts_with('.')
                    && part
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || "-_.".contains(c))
            })
        {
            continue;
        }
        if dir
            .join(path)
            .read_dir()
            .is_ok_and(|mut entries| entries.next().is_some())
        {
            continue;
        }
        if contents.lines().any(|line| {
            let line = line.split('#').next().unwrap_or_default();
            line.split(['{', ',']).any(|entry| {
                let Some((key, value)) = entry.split_once('=') else {
                    return false;
                };
                let dep = value
                    .trim()
                    .trim_end_matches('}')
                    .trim()
                    .trim_matches(['"', '\'']);
                key.trim() == "path" && Path::new(dep).starts_with(path)
            })
        }) && !missing.contains(&path)
        {
            missing.push(path);
        }
    }
    if missing.is_empty() {
        return None;
    }
    let here = std::env::current_dir().ok()?;
    let location = if dir.as_os_str().is_empty() || here == dir || dir == Path::new(".") {
        String::new()
    } else {
        let arg = dir.to_str()?;
        if arg.chars().any(char::is_control) {
            return None;
        }
        format!(" -C {}", shell_arg(arg))
    };
    Some(format!(
        "git{location} submodule update --init -- {}",
        missing.join(" ")
    ))
}

impl CargoGuide {
    /// Read just enough of the current manifest for display. Cargo decides
    /// membership and targets. Never call metadata on a welcome screen.
    pub(crate) fn manifest(manifest: &Path) -> Self {
        let text = std::fs::read_to_string(manifest).unwrap_or_default();
        let mut guide = Self {
            submodule_hint: submodule_hint(manifest, &text),
            ..Self::default()
        };
        let mut section = "";
        let mut package = false;
        let mut members = false;
        for line in text.lines() {
            let line = line.split('#').next().unwrap_or("").trim();
            if let Some(header) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                section = header.trim();
                guide.workspace |= section == "workspace";
                guide.rattle_port |= matches!(
                    section,
                    "package.metadata.danger.rattle"
                        | "package.metadata.danger.rattle.dependencies"
                );
                package |= matches!(section, "package" | "project");
            } else if let Some((key, value)) = line.split_once('=') {
                match (section, key.trim()) {
                    ("workspace", "members") => members = true,
                    ("package" | "project", "name") => {
                        let name = value.trim().trim_matches(['"', '\'']);
                        if !name.is_empty()
                            && name
                                .chars()
                                .all(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '-'))
                        {
                            guide.package = Some(name.into());
                        }
                    }
                    _ => {}
                }
            }
        }
        guide.virtual_root = guide.workspace && !package;
        guide.workspace &= !package || members;
        guide
    }

    pub(super) fn inspect(manifest: &Path) -> Self {
        let mut guide = Self::manifest(manifest);
        let dir = manifest.parent().unwrap_or(Path::new("."));
        guide.models = if guide.virtual_root {
            Some(Vec::new())
        } else if dir.join("src").is_symlink() {
            None
        } else {
            model_modules(dir).ok()
        };
        guide
    }

    pub(super) fn mixed(&self) -> bool {
        self.models.as_ref().is_some_and(|m| !m.is_empty())
    }

    pub(crate) fn is_virtual_root(&self) -> bool {
        self.virtual_root
    }

    pub(super) fn title(&self) -> &'static str {
        if self.workspace {
            "Cargo workspace"
        } else if self.mixed() {
            "Cargo project with .dg models"
        } else {
            "Cargo project"
        }
    }

    pub(super) fn needs_mir(&self) -> bool {
        self.models
            .iter()
            .flatten()
            .any(|(_, path)| Source::load(path).is_ok_and(|s| models::reason(&s.program).is_some()))
    }

    /// Offer a runnable example in the package, even from a subdirectory.
    /// Existing Rust modules and symlinks must not become ambiguous.
    fn starter(&self, manifest: &Path) -> Option<String> {
        let src = manifest.parent()?.join("src").canonicalize().ok()?;
        if !src.is_dir() {
            return None;
        }
        let stem = ["counter", "counter_model", "danger_counter"]
            .into_iter()
            .find(|stem| {
                let base = src.join(stem);
                [base.with_extension("rs"), base.with_extension("dg"), base]
                    .iter()
                    .all(|path| {
                        path.symlink_metadata()
                            .is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
                    })
            })?;
        let file = src.join(format!("{stem}.dg"));
        let cwd = std::env::current_dir().ok()?.canonicalize().ok()?;
        let display = file.strip_prefix(&cwd).unwrap_or(&file).to_str()?;
        if display.chars().any(char::is_control) {
            return None;
        }
        Some(format!("danger example counter -o {}", shell_arg(display)))
    }

    pub(super) fn welcome(&self, manifest: &Path) {
        let name = self
            .package
            .as_deref()
            .map(str::to_string)
            .unwrap_or_else(|| manifest.display().to_string());
        println!("{}  ·  {name}", self.title());
        if let Some(command) = &self.submodule_hint {
            println!(
                "Before compiling Rust, fetch the missing path dependencies with\n  {command}\n"
            );
        }
        if self.rattle_port {
            println!("This package declares a Rattle port in Cargo.toml.\n");
            hint("danger build --release", "Compile with Cargo and rustc");
            hint(
                "danger build --release --backend rattle-o3",
                "Compile the port with Rattle",
            );
            hint(
                "danger build --release --backend llvm",
                "Compile the port through LLVM on Linux",
            );
            println!();
        }
        match self.models.as_deref() {
            Some([]) if self.virtual_root => {
                println!("Run `danger` inside a member to see its concurrency models.\n");
                hint("danger check", "Type-check Cargo’s default members");
                hint("danger check --workspace", "Type-check every member");
                hint("danger build --workspace", "Compile every member");
                hint("danger test --workspace", "Run the workspace’s Rust tests");
            }
            Some([]) => {
                println!("No concurrency models found under src/ in this package.\n");
                hint("danger check", "Type-check Rust with Cargo");
                hint("danger build", "Compile the package");
                hint("danger test", "Run Rust tests");
                if self.workspace {
                    hint(
                        "danger check --workspace",
                        "Type-check every workspace member",
                    );
                }
                if let Some(command) = self.starter(manifest) {
                    println!("\nTo try schedule checking, save a sample model and run `danger check` again.");
                    println!("  {command}");
                } else {
                    println!("\nTo check schedules, describe a concurrent operation in a .dg file under src/.");
                }
            }
            Some(entries) => self.models_guide(entries),
            None => {
                println!("Could not inspect src/ for concurrency models.\n");
                hint("danger check", "Show the discovery error");
                hint("danger check --cargo", "Type-check Rust only");
            }
        }
    }

    fn models_guide(&self, entries: &[(String, PathBuf)]) {
        let local = models::default_explorer() == Explorer::Prototype;
        let count = entries.len();
        let noun = if count == 1 { "model" } else { "models" };
        let mut blocked = 0;
        let mut all_standalone = true;
        let mut ready = true;
        let mut trials = 0;
        let mut fault = None;
        let mut variants = std::collections::HashMap::new();
        println!("{count} concurrency {noun} in src/\n");
        for (i, (name, path)) in entries.iter().enumerate() {
            let description = match Source::load(path) {
                Ok(source) => {
                    let program = &source.program;
                    for v in &source.variants {
                        *variants.entry(v.clone()).or_insert(0usize) += 1;
                    }
                    let specs = program
                        .specs
                        .iter()
                        .filter(|s| !s.invariants.is_empty() || !s.properties.is_empty())
                        .count();
                    let checks = program.expectations.len() * if local { 2 } else { 1 } + specs;
                    trials += checks;
                    ready &= !program.expectations.is_empty();
                    let needs_mir = models::reason(program).is_some();
                    all_standalone &= !needs_mir;
                    if local && needs_mir {
                        blocked += 1;
                        "needs Rattle".into()
                    } else {
                        if fault.is_none() {
                            if let Some(e) = program.expectations.iter().find(|e| {
                                e.expected(local) != &Verdict::Pass
                                    && e.variants.len() == 1
                                    && e.model.is_none()
                                    && !e.slow
                            }) {
                                fault = Some((name.as_str(), e.variants[0].clone()));
                            }
                        }
                        let n = program.invariants.len() + program.properties.len();
                        if n == 0 {
                            "".into()
                        } else if n == 1 {
                            "1 rule".into()
                        } else {
                            format!("{n} rules")
                        }
                    }
                }
                Err(_) => {
                    ready = false;
                    all_standalone = false;
                    "check source".into()
                }
            };
            if i < 8 {
                let label = models::label(name).escape_default().to_string();
                println!("  {label}  {description}");
            }
        }
        if count > 8 {
            println!("  … and {} more", count - 8);
        }
        println!();
        if blocked > 0 {
            hint("danger test --list", "Preview cases before toolchain setup");
            hint("danger help backends", "Set up the Danger fork of Rattle");
            hint(
                "danger doctor --backend rattle --probe",
                "Verify the Linux toolchain",
            );
        }
        if blocked < count {
            let action = if local {
                "Explore all models locally"
            } else {
                "Explore models in the Cargo package with Rattle"
            };
            if blocked == 0 {
                hint("danger check", action);
            } else {
                hint(
                    "danger check",
                    "Run available models and report blocked ones",
                );
            }
            if ready && blocked == 0 {
                hint(
                    "danger test",
                    &format!("Compare {trials} checks with their expected results"),
                );
                hint(
                    "danger test --list",
                    "Preview the checks without running them",
                );
                if let Some((name, variant)) = fault {
                    if !name.starts_with('-') && !name.chars().any(char::is_control) {
                        let module = if variants.get(&variant) == Some(&1) {
                            String::new()
                        } else {
                            format!(" --module {}", shell_arg(models::label(name)))
                        };
                        hint(
                            &format!("danger check{module} --variant {}", shell_arg(&variant)),
                            "See an expected failure and its schedule",
                        );
                    }
                }
            }
        }
        hint("danger check --cargo", "Type-check Rust only");
        hint("danger test --cargo", "Run Rust tests");
        if local && blocked == 0 {
            println!("\nLocal checks explore each model separately. No Rattle setup needed.");
        } else if !local && all_standalone {
            println!(
                "\nThese commands explore each model in isolation without building the package."
            );
            hint("danger check --explorer local", "Check default schedules");
            if ready {
                hint("danger test --explorer local", "Check expected outcomes");
            }
        }
    }

    pub(crate) fn after_cargo(&self, manifest: &Path) {
        let subject = self.package.as_deref().unwrap_or("Cargo’s default targets");
        eprintln!("\nRust type check passed for {subject}. No thread schedules were checked.");
        if self.virtual_root {
            eprintln!("Run `danger` in a workspace member to discover its models.");
        } else if let Some(command) = self.starter(manifest) {
            eprintln!("Try `danger demo` without changing files. To add a sample model to this package, run");
            eprintln!("  {command}\n  danger check");
        } else {
            eprintln!("No models found under src/. Try `danger demo`, then add a .dg model for your own code.");
        }
    }
}
