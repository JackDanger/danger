//! First-run guidance for Go modules (`go.mod`), working offline without building.
use std::path::{Path, PathBuf};

use crate::cli::hint;
use crate::{Source, Verdict};

pub(crate) struct GoGuide {
    pub(crate) module: Option<String>,
    pub(crate) go_files: usize,
    pub(crate) models: Vec<(String, PathBuf)>,
}

impl GoGuide {
    pub(crate) fn inspect(go_mod: &Path) -> Self {
        let dir = go_mod.parent().unwrap_or(Path::new("."));
        let module = super::module_name(go_mod);
        let go_files = super::go_files(dir).len();
        let models = super::dg_files(dir).unwrap_or_default();
        Self {
            module,
            go_files,
            models,
        }
    }

    pub(crate) fn mixed(&self) -> bool {
        !self.models.is_empty()
    }

    pub(crate) fn title(&self) -> &'static str {
        if self.mixed() {
            "Go module with .dg models"
        } else {
            "Go module"
        }
    }

    pub(crate) fn welcome(&self, go_mod: &Path) {
        let name = self
            .module
            .as_deref()
            .map(str::to_string)
            .unwrap_or_else(|| go_mod.display().to_string());
        println!("{}  ·  {name}", self.title());
        let go_noun = if self.go_files == 1 { "file" } else { "files" };
        if self.models.is_empty() {
            println!(
                "{} Go source {go_noun}, no .dg models yet.\n",
                self.go_files
            );
            hint(
                "danger check",
                "Model-check Go goroutines, channels & mutexes",
            );
            hint("danger test", "Run `go test ./...`");
            hint("danger build", "Compile with `go build`");
            hint("danger run", "Run with `go run .`");
            hint(
                "danger init --model --go",
                "Add a verified .dg model to this module",
            );
        } else {
            let m_noun = if self.models.len() == 1 {
                "model"
            } else {
                "models"
            };
            println!(
                "{} Go source {go_noun}, {} concurrency {m_noun}\n",
                self.go_files,
                self.models.len()
            );
            let mut fault: Option<(String, String)> = None;
            for (i, (label, path)) in self.models.iter().enumerate() {
                let detail = match Source::load(path) {
                    Ok(src) => {
                        if fault.is_none() {
                            if let Some(e) = src.program.expectations.iter().find(|e| {
                                e.expected(true) != &Verdict::Pass
                                    && e.variants.len() == 1
                                    && e.model.is_none()
                                    && !e.slow
                            }) {
                                fault = Some((label.clone(), e.variants[0].clone()));
                            }
                        }
                        let rules = src.program.invariants.len() + src.program.properties.len();
                        if rules == 0 {
                            format!("{} expect", src.program.expectations.len())
                        } else if rules == 1 {
                            "1 rule".into()
                        } else {
                            format!("{rules} rules")
                        }
                    }
                    Err(_) => "check source".into(),
                };
                if i < 8 {
                    println!("  {label}.dg  {detail}");
                }
            }
            if self.models.len() > 8 {
                println!("  … and {} more", self.models.len() - 8);
            }
            println!();
            hint("danger check", "Check .dg models and Go concurrency");
            hint("danger check --go", "Model-check Go source files only");
            hint("danger test", "Check .dg expectations and run `go test`");
            hint(
                "danger test --go",
                "Run `go test` with generated .dg overlay",
            );
            hint("danger build", "Compile Go + .dg via clean `-overlay`");
            hint("danger run", "Run Go + .dg via clean `-overlay`");
            if let Some((_label, variant)) = fault {
                hint(
                    &format!("danger check --variant {variant}"),
                    "See an expected .dg violation and its schedule",
                );
            }
        }
    }
}
