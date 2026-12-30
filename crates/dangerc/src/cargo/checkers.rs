//! Compile package models together. Each (file, model, variant set) gets
//! its own package so Cargo cannot unify features across different checks.
//! Atomicity and specs are runtime options, so they share one executable.
use super::json::Json;
use crate::quick::{Built, Made, Quick};
use crate::search::Checker;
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
    runtime: PathBuf,
    shared: PathBuf,
    jobs: BTreeMap<String, Job>,
    /// Held until each checker is built, and to the end if Cargo built one: its next build would
    /// replace the file.
    lock: Option<std::fs::File>,
}

struct Job {
    source: Source,
    model: Option<String>,
    /// The generated checker. Another run may write another over its file.
    text: String,
    features: Vec<String>,
    weak: bool,
    /// Quick to build, and slow to explore.
    draft: Option<PathBuf>,
    /// Optimized by Cargo.
    binary: Option<PathBuf>,
    /// Why the program does not compile, told of the lines of the model.
    error: Option<String>,
}

impl Job {
    fn needs_cargo(&self) -> bool {
        self.draft.is_none() && self.error.is_none()
    }
}

impl Batch {
    pub fn new(manifest: &Path) -> Result<Self, String> {
        let home = Home::find()?;
        let (runtime, shared, work) = (home.runtime(), home.shared(), home.work);
        let root = work
            .join("danger-checkers")
            .join(home::source_key(manifest));
        let lock = home::lock(&root)?;
        Ok(Self {
            root,
            target: work.join("danger-build"),
            runtime,
            shared,
            jobs: BTreeMap::new(),
            lock: Some(lock),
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
                source: source.clone(),
                model: model.map(str::to_owned),
                text: generated.checker,
                features,
                weak: generated.weak,
                draft: None,
                binary: None,
                error: None,
            },
        );
        Ok(id)
    }

    /// A checker that is quick to build for each model. Cargo builds any that rustc alone cannot, and
    /// says what is wrong with it.
    pub fn build(&mut self, inv: &Invocation) -> Result<(), String> {
        let sources: Vec<PathBuf> = self.jobs.keys().map(|id| self.source(id)).collect();
        let started = Instant::now();
        let quick: Vec<Quick> = self.jobs.iter().zip(&sources).map(|((id, job), source)| self.quick(id, job, source, Made::Draft)).collect();
        let built = crate::quick::all(&quick);
        let count = built.iter().filter(|b| matches!(b, Built::Checker(..))).count();
        let errors: Vec<Option<String>> = built
            .iter()
            .zip(&quick)
            .zip(self.jobs.values())
            .map(|((built, quick), job)| if let Built::Refused(said) = built { job.source.explained(job.model.as_deref(), quick, said) } else { None })
            .collect();
        for (((id, job), built), error) in self.jobs.iter_mut().zip(built).zip(errors) {
            job.error = error;
            if let Built::Checker(binary, said) = built {
                eprint!("{said}");
                job.draft = Some(crate::checker_cache::executable(&self.root.join(id), binary));
            }
        }
        if inv.verbose && count > 0 {
            eprintln!("danger: checker build (rustc, {count} targets) {:.2} s", started.elapsed().as_secs_f64());
        }
        self.with_cargo(inv)?;
        if self.jobs.values().all(|job| job.binary.is_none()) {
            self.lock = None;
        }
        Ok(())
    }

    fn source(&self, id: &str) -> PathBuf {
        self.root.join(id).join("src").join("check.rs")
    }

    fn quick<'a>(&'a self, id: &'a str, job: &'a Job, source: &'a Path, made: Made) -> Quick<'a> {
        Quick { made, runtime: &self.runtime, shared: &self.shared, target: &self.target, source, name: id, variants: &job.features }
    }

    /// The checker of one model for a long search.
    fn optimized(&self, id: &str) -> Option<PathBuf> {
        let (job, source) = (&self.jobs[id], self.source(id));
        let _lock = if self.lock.is_none() { Some(home::lock(&self.root).ok()?) } else { None };
        write_if_changed(&source, &job.text).ok()?;
        match self.quick(id, job, &source, Made::Fast).build() {
            Built::Checker(binary, _) => Some(binary),
            Built::Refused(_) | Built::Unknown => None,
        }
    }

    fn with_cargo(&mut self, inv: &Invocation) -> Result<(), String> {
        let missing: Vec<String> = self.jobs.iter().filter(|(_, job)| job.needs_cargo()).map(|(id, _)| id.clone()).collect();
        if missing.is_empty() {
            return Ok(());
        }
        // Explicit membership excludes stale or deleted models in the cache.
        let members = missing
            .iter()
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
        for (id, job) in self.jobs.iter().filter(|(_, job)| job.needs_cargo()) {
            for feature in &job.features {
                cargo.arg("--features").arg(format!("{id}/{feature}"));
            }
        }
        let started = Instant::now();
        let count = missing.len();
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
        if !out.status.success() && self.jobs.values().all(|j| j.binary.is_some() || !j.needs_cargo()) {
            return Err(format!(
                "Cargo failed after building local checkers ({}).",
                out.status
            ));
        }
        Ok(())
    }

    /// The checker of one model, and whether the model has an ordering weaker than `seqcst`.
    pub fn checker<'s>(&'s self, id: &'s str, source: &'s Source) -> Result<(Checker<'s>, bool), String> {
        let job = &self.jobs[id];
        let checker = match (&job.binary, &job.draft) {
            (Some(binary), _) => Checker::ready(source, binary),
            (None, Some(draft)) => {
                let failed = move || source.checker_error(&self.root.join(id), "");
                Checker::drafted(source, &job.features, draft, Box::new(move || self.optimized(id).ok_or_else(failed)))
            }
            (None, None) if job.error.is_some() => return Err(job.error.clone().unwrap_or_default()),
            (None, None) => return Err(source.checker_error(&self.root.join(id), "")),
        };
        Ok((checker, job.weak))
    }
}
