use std::collections::HashMap;
use std::path::PathBuf;

use super::super::cfg::Cfg;
use super::super::host::{MacroDef, MacroKind};
use super::super::tokens::{Kind, Tokens};

const BUILTIN_DERIVES: [&str; 9] = ["Clone", "Copy", "Debug", "Default", "Eq", "Hash", "Ord", "PartialEq", "PartialOrd"];

const BUILTIN_ATTRIBUTES: [&str; 22] = [
    "allow",
    "automatically_derived",
    "bench",
    "cold",
    "deny",
    "deprecated",
    "forbid",
    "ignore",
    "inline",
    "macro_export",
    "macro_use",
    "must_use",
    "no_mangle",
    "non_exhaustive",
    "path",
    "repr",
    "should_panic",
    "target_feature",
    "test",
    "track_caller",
    "used",
    "warn",
];

/// The procedural macros that one crate's source can call.
#[derive(Clone, Default)]
pub struct Scope {
    /// For each name by which the crate calls a dependency, the procedural macro crates that the
    /// dependency is or reaches by normal dependencies, each with its distance.
    pub reach: HashMap<String, Vec<(usize, String)>>,
    pub definitions: HashMap<String, Vec<MacroDef>>,
    /// The dependencies that the root's `#[macro_use] extern crate` lends to every module.
    pub macro_use: Vec<String>,
    pub cfg: Cfg,
    /// The build script's `OUT_DIR`, and its copy inside the prepared crate.
    pub out_dir: Option<(PathBuf, PathBuf)>,
    /// Staged unit directory paired with its original package directory, so
    /// parent-relative `include_str!`/`include_bytes!` paths resolve correctly.
    pub source_dir: Option<(PathBuf, PathBuf)>,
    /// Build script `cargo:rustc-env=KEY=VALUE` entries for `include!(env!("KEY"))`.
    pub env: HashMap<String, String>,
    /// The published package whose source patches apply to these files.
    pub patched: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Found {
    pub package: String,
    pub definition: MacroDef,
}

/// What a file's `use` items, `macro_rules!` definitions and globs bring into scope.
#[derive(Clone, Debug, Default)]
pub struct Imports {
    /// Each name a `use` binds, with the paths it may stand for.
    pub names: HashMap<String, Vec<Vec<String>>>,
    pub globs: Vec<Vec<String>>,
    pub macro_rules: Vec<String>,
}

impl Imports {
    pub fn of(tokens: &Tokens) -> Imports {
        let mut imports = Imports::default();
        for index in 0..tokens.len() {
            if tokens.is_ident(index, "use") {
                use_tree(tokens, index + 1, Vec::new(), &mut imports);
            } else if tokens.is_ident(index, "macro_rules") && tokens.is_punct(index + 1, b'!') && tokens.kind(index + 2) == Some(Kind::Ident) {
                imports.macro_rules.push(tokens.spelling(index + 2).to_string());
            }
        }
        imports
    }

    pub(super) fn merged(&self, other: &Imports) -> Imports {
        let mut merged = self.clone();
        for (name, paths) in &other.names {
            merged.names.entry(name.clone()).or_default().extend(paths.iter().cloned());
        }
        merged.globs.extend(other.globs.iter().cloned());
        merged.macro_rules.extend(other.macro_rules.iter().cloned());
        merged
    }
}

/// Reads the use tree at `index` into `imports`, and returns the index after it.
fn use_tree(tokens: &Tokens, mut index: usize, prefix: Vec<String>, imports: &mut Imports) -> usize {
    let mut path = prefix;
    if tokens.is_path_separator(index) {
        index += 2;
    }
    loop {
        match tokens.kind(index) {
            Some(Kind::Ident) => {
                let word = tokens.spelling(index).trim_start_matches("r#").to_string();
                index += 1;
                if tokens.is_path_separator(index) {
                    path.push(word);
                    index += 2;
                    continue;
                }
                let mut local = word.clone();
                if tokens.is_ident(index, "as") && tokens.kind(index + 1) == Some(Kind::Ident) {
                    local = tokens.spelling(index + 1).trim_start_matches("r#").to_string();
                    index += 2;
                }
                let mut full = path.clone();
                if word == "self" {
                    if local == "self" {
                        local = path.last().cloned().unwrap_or_default();
                    }
                } else {
                    full.push(word);
                }
                if local != "_" && full.len() >= 2 {
                    imports.names.entry(local).or_default().push(full);
                }
                return index;
            }
            Some(Kind::Punct(b'*')) => {
                imports.globs.push(path);
                return index + 1;
            }
            Some(Kind::Open(b'{')) => {
                let close = tokens.partner[index];
                let mut at = index + 1;
                while at < close {
                    at = use_tree(tokens, at, path.clone(), imports);
                    if tokens.is_punct(at, b',') {
                        at += 1;
                    } else {
                        break;
                    }
                }
                return close + 1;
            }
            _ => return index + 1,
        }
    }
}

impl Scope {
    fn push_package_candidates(
        &self,
        package: &str,
        distance: usize,
        kind: MacroKind,
        name: &str,
        found: &mut Vec<(usize, Found)>,
    ) {
        for definition in self.definitions.get(package).into_iter().flatten() {
            if definition.kind == kind && definition.name == name {
                found.push((distance, Found { package: package.to_string(), definition: definition.clone() }));
            }
        }
    }

    fn extend_candidates(&self, extern_name: &str, kind: MacroKind, name: &str, found: &mut Vec<(usize, Found)>) {
        for (distance, package) in self.reach.get(extern_name).into_iter().flatten() {
            self.push_package_candidates(package, *distance, kind, name, found);
        }
    }

    fn extend_direct_candidates(&self, kind: MacroKind, name: &str, found: &mut Vec<(usize, Found)>) {
        for (distance, package) in self.reach.values().flatten() {
            if *distance == 0 {
                self.push_package_candidates(package, 1, kind, name, found);
            }
        }
    }

    fn extend_import_candidates(&self, root: &str, kind: MacroKind, name: &str, found: &mut Vec<(usize, Found)>) {
        if matches!(root, "crate" | "super" | "self") && kind != MacroKind::Bang {
            self.extend_direct_candidates(kind, name, found);
        } else {
            self.extend_candidates(root, kind, name, found);
        }
    }

    /// The procedural macro a path names, if it names one. A name that two macros at the same
    /// distance could have is an error.
    pub fn resolve(&self, kind: MacroKind, segments: &[&str], imports: &Imports) -> Result<Option<Found>, String> {
        let leading_colon = segments.first() == Some(&"");
        let segments: Vec<&str> = segments.iter().copied().filter(|segment| !segment.is_empty()).collect();
        let Some((&name, path)) = segments.split_last() else { return Ok(None) };
        let mut found = Vec::new();
        if let Some(&first) = path.first() {
            if matches!(first, "crate" | "self" | "super" | "Self" | "core" | "std" | "alloc") {
                return Ok(None);
            }
            self.extend_candidates(first, kind, name, &mut found);
            if found.is_empty() && !leading_colon {
                for full in imports.names.get(first).into_iter().flatten() {
                    if let Some(root) = full.first() {
                        self.extend_candidates(root, kind, name, &mut found);
                    }
                }
            }
            if found.is_empty() && !leading_colon {
                for glob in &imports.globs {
                    if let Some(root) = glob.first() {
                        self.extend_candidates(root, kind, name, &mut found);
                    }
                }
            }
        } else {
            if kind == MacroKind::Bang && imports.macro_rules.iter().any(|local| local == name) {
                return Ok(None);
            }
            for full in imports.names.get(name).into_iter().flatten() {
                if let (Some(first), Some(last)) = (full.first(), full.last()) {
                    self.extend_import_candidates(first, kind, last, &mut found);
                }
            }
            if found.is_empty() {
                if kind == MacroKind::Derive && BUILTIN_DERIVES.contains(&name) {
                    return Ok(None);
                }
                if kind == MacroKind::Attribute && BUILTIN_ATTRIBUTES.contains(&name) {
                    return Ok(None);
                }
                for glob in &imports.globs {
                    if let Some(first) = glob.first() {
                        self.extend_import_candidates(first, kind, name, &mut found);
                    }
                }
                for lender in &self.macro_use {
                    self.extend_candidates(lender, kind, name, &mut found);
                }
            }
        }
        let Some(nearest) = found.iter().map(|(distance, _)| *distance).min() else { return Ok(None) };
        let mut chosen: Vec<Found> = Vec::new();
        for (distance, candidate) in found {
            if distance == nearest && !chosen.contains(&candidate) {
                chosen.push(candidate);
            }
        }
        if chosen.len() > 1 {
            return Err(format!(
                "`{}` could be the {} macro of {} or of {}; name it by its crate's path",
                segments.join("::"),
                kind.word(),
                chosen[0].package,
                chosen[1].package
            ));
        }
        Ok(chosen.pop())
    }
}
