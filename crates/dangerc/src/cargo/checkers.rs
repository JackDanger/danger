//! Compile package models together. Each (file, model, variant set) gets
//! its own package so Cargo cannot unify features across different checks.
//! Atomicity and specs are runtime options, so they share one executable.
use super::json::Json;
use crate::{home, write_if_changed, Home, Invocation, Source, CHECKER_PROFILE};
use std::collections::BTreeMap;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::IsTerminal;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

pub(crate) struct Batch {
    root: PathBuf,
    target: PathBuf,
    jobs: BTreeMap<String, Job>,
    // Keep the workspace, generated sources and outputs stable until the
    // last replay has exited, including concurrent check/test invocations.
    _lock: std::fs::File,
}

struct Job {
    features: Vec<String>,
    weak: bool,
    binary: Option<PathBuf>,
}

impl Batch {
    pub fn new(manifest: &Path) -> Result<Self, String> {
        let work = Home::find()?.work;
        let root = work
            .join("danger-checkers")
            .join(home::source_key(manifest));
        let lock = home::lock(&root)?;
        Ok(Self {
            root,
            target: work.join("danger-build"),
            jobs: BTreeMap::new(),
            _lock: lock,
        })
    }

    pub fn add(
        &mut self,
        source: &Source,
        model: Option<&str>,
        variants: &[String],
    ) -> Result<String, String> {
        let mut features = variants.to_vec();
        features.sort();
        features.dedup();
        let mut hash = DefaultHasher::new();
        (&self.root, &source.key, model, &features).hash(&mut hash);
        let id = format!("dg_{:016x}", hash.finish());
        if self.jobs.contains_key(&id) {
            return Ok(id);
        }
        let generated = source.lower(model, false)?;
        let dir = self.root.join(&id);
        let src = dir.join("src");
        std::fs::create_dir_all(&src)
            .map_err(|e| format!("cannot create {}: {e}", src.display()))?;
        write_if_changed(&dir.join("Cargo.toml"), &source.checker_package(&id, &id))?;
        write_if_changed(&src.join("check.rs"), &generated.checker)?;
        self.jobs.insert(
            id.clone(),
            Job {
                features,
                weak: generated.weak,
                binary: None,
            },
        );
        Ok(id)
    }

    pub fn build(&mut self, inv: &Invocation) -> Result<(), String> {
        if self.jobs.is_empty() {
            return Ok(());
        }
        // Explicit membership excludes stale or deleted models in the cache.
        let members = self
            .jobs
            .keys()
            .map(|id| format!("\"{id}\""))
            .collect::<Vec<_>>()
            .join(",");
        let manifest = self.root.join("Cargo.toml");
        write_if_changed(
            &manifest,
            &format!("[workspace]\nresolver = \"2\"\nmembers = [{members}]\n\n{CHECKER_PROFILE}"),
        )?;
        let mut cargo = Command::new("cargo");
        cargo
            .args([
                "build",
                "--workspace",
                "--bins",
                "--release",
                "--quiet",
                "--keep-going",
                "--message-format=json-render-diagnostics",
                "--manifest-path",
            ])
            .arg(&manifest)
            .env("CARGO_TARGET_DIR", &self.target);
        for (id, job) in &self.jobs {
            for feature in &job.features {
                cargo.arg("--features").arg(format!("{id}/{feature}"));
            }
        }
        let started = Instant::now();
        let count = self.jobs.len();
        let progress = crate::cli::report::Progress(
            !inv.json
                && !inv.verbose
                && std::io::stderr().is_terminal()
                && std::env::var_os("TERM").is_none_or(|t| t != "dumb")
                && std::env::var_os("NO_COLOR").is_none(),
        );
        if progress.0 {
            eprint!(
                "  Preparing {count} local checker{} with Cargo…",
                if count == 1 { "" } else { "s" }
            );
        }
        let out = cargo.output().map_err(|e| format!(
            "cannot run cargo ({e}). Local model checks need Rust. Install it from https://rustup.rs and put cargo on PATH. Try `danger demo` to see a prebuilt check."
        ))?;
        drop(progress);
        if inv.verbose {
            eprintln!(
                "danger: checker build (Cargo, {count} targets) {:.2} s",
                started.elapsed().as_secs_f64()
            );
        }
        if !out.stderr.is_empty() {
            eprint!("{}", String::from_utf8_lossy(&out.stderr));
        }
        // A cached path can still exist after a failed build. Only accept
        // compiler-artifact records from *this* invocation. --keep-going lets
        // independent models produce a verdict even after a Rust error.
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            let Ok(msg) = Json::parse(line) else { continue };
            if msg.get("reason").text() != "compiler-artifact" {
                continue;
            }
            let id = msg.get("target").get("name").text();
            if let Some(job) = self.jobs.get_mut(id) {
                if let Some(path) = msg.get("executable").str() {
                    job.binary = Some(crate::checker_cache::executable(
                        &self.root.join(id),
                        PathBuf::from(path),
                    ));
                }
            }
        }
        if !out.status.success() && self.jobs.values().all(|j| j.binary.is_some()) {
            return Err(format!(
                "Cargo failed after building local checkers ({}).",
                out.status
            ));
        }
        Ok(())
    }

    pub fn binary(&self, id: &str, source: &Source) -> Result<(&Path, bool), String> {
        let job = &self.jobs[id];
        let binary = job
            .binary
            .as_deref()
            .ok_or_else(|| source.checker_error(&self.root.join(id)))?;
        Ok((binary, job.weak))
    }
}
