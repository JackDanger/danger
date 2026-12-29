//! Link contracts in ordinary source modules of small Cargo workspaces. Keep
//! the namespace of each definition until the call resolves, then give it a
//! unique solver name. Refuse imports and cfg rather than guessing bindings.
mod release;
use crate::ast::{Program, RustItem, Tokens};
use crate::formal::control::contracts::has_contracts;
pub(super) use release::build;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Default)]
struct Sources {
    items: Vec<(String, RustItem)>,
    modules: BTreeSet<String>,
    sources: BTreeMap<PathBuf, String>,
    originals: BTreeMap<PathBuf, Program>,
    local_names: BTreeMap<String, String>,
    aliases: BTreeMap<(String, String), String>,
    names: BTreeMap<String, String>,
    files: BTreeMap<String, PathBuf>,
}

pub(crate) struct Linked {
    pub program: Program,
    sources: BTreeMap<PathBuf, String>,
    originals: BTreeMap<PathBuf, Program>,
    local_names: BTreeMap<String, String>,
    metadata: super::json::Json,
    pub files: BTreeMap<String, PathBuf>,
}

impl Sources {
    fn visit(&mut self, module: &str, path: &Path, folder: &Path) -> Result<(), String> {
        if path.is_symlink()
            || folder.is_symlink()
            || self.sources.contains_key(path)
            || module.matches("::").count() > 48
            || !self.modules.insert(module.into())
        {
            return Err(format!(
                "ambiguous or recursive Cargo module {}",
                path.display()
            ));
        }
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let tokens = crate::lexer::lex(&text)
            .map_err(|e| crate::located(&path.display().to_string(), &text, e))?;
        if tokens.iter().any(|t| t.text.starts_with("__dg_contract_")) {
            return Err("the prefix __dg_contract_ is reserved in Cargo proofs".into());
        }
        let program = crate::parser::parse(tokens)
            .map_err(|e| crate::located(&path.display().to_string(), &text, e))?;
        // Compare the complete stripped token stream with the items we
        // collected. A second surface declaration must never disappear.
        let stripped = release::strip(&text)?;
        let clean = crate::lexer::lex(&stripped)
            .map_err(|e| crate::located(&path.display().to_string(), &text, e))?;
        if !clean.iter().map(|t| &t.text).eq(program
            .rust_items
            .iter()
            .flat_map(|item| &item.body)
            .map(|t| &t.text))
        {
            return Err(format!(
                "{}: expected only plain functions and external modules",
                path.display()
            ));
        }
        self.sources.insert(path.to_owned(), stripped);
        self.originals.insert(path.to_owned(), program.clone());
        for item in program.rust_items {
            let name = item
                .name
                .as_deref()
                .ok_or("expected a named function or module")?;
            let key = format!("{module}::{name}");
            if !item.attrs.is_empty() || item.only.is_some() || item.contract.antt_proof.is_some() {
                return Err(format!(
                    "{key}: only SMT contracts on ordinary Cargo functions are supported"
                ));
            }
            match item.keyword.as_str() {
                "mod" if item.body.last().is_some_and(|t| t.is(";")) => {
                    let flat = folder.join(format!("{name}.rs"));
                    let child = folder.join(name);
                    let nested = child.join("mod.rs");
                    if flat.is_file() == nested.is_file() {
                        return Err(format!("expected exactly one source file for {key}"));
                    }
                    self.visit(&key, if flat.is_file(){&flat}else{&nested}, &child)?;
                }
                "fn" => {
                    let id = format!("__dg_contract_{}_{}",self.names.len(),name);
                    if self.names.insert(key.clone(),id.clone()).is_some() {
                        return Err(format!("duplicate function {key}"));
                    }
                    self.local_names.insert(id.clone(), name.to_owned());
                    self.files.insert(id, path.to_owned());
                    self.items.push((module.to_string(),item));
                }
                _ => return Err(format!("{}: Cargo contract checking supports functions and external mod declarations, found {}",path.display(),item.keyword)),
            }
        }
        Ok(())
    }

    fn resolve(&self, module: &str, tokens: &mut Tokens) -> Result<(), String> {
        let mut i = 0;
        while i < tokens.len() {
            if !tokens[i].is_ident() || (i > 0 && tokens[i - 1].is(".")) {
                i += 1;
                continue;
            }
            let mut end = i;
            while tokens.get(end + 1).is_some_and(|t| t.is("::"))
                && tokens.get(end + 2).is_some_and(|t| t.is_ident())
            {
                end += 2;
            }
            if tokens.get(end + 1).is_some_and(|t| t.is("(")) {
                let mut scope = module.to_string();
                let root = module.split("::").next().unwrap();
                for k in (i..end).step_by(2) {
                    let part = &tokens[k].text;
                    match part.as_str() {
                        "self" if k == i => {}
                        "crate" if k == i => scope = root.into(),
                        "super" => {
                            scope = scope
                                .rsplit_once("::")
                                .ok_or("super above crate root")?
                                .0
                                .to_owned()
                        }
                        _ => {
                            let local = format!("{scope}::{part}");
                            if self.modules.contains(&local) {
                                scope = local;
                            } else if k == i {
                                scope = self
                                    .aliases
                                    .get(&(root.into(), part.clone()))
                                    .ok_or_else(|| format!("{module}: unresolved module {part}"))?
                                    .clone();
                            } else {
                                return Err(format!("unresolved module {local}"));
                            }
                        }
                    }
                }
                let key = format!("{scope}::{}", tokens[end].text);
                if let Some(id) = self.names.get(&key) {
                    tokens[i].text.clone_from(id);
                    tokens.drain(i + 1..=end);
                    end = i;
                } else if end != i {
                    return Err(format!("unresolved Cargo contract call {key}"));
                }
            }
            i = end + 1;
        }
        Ok(())
    }
}

/// Fast pre-check before spawning `cargo metadata`: true if any `.rs` file in `manifest`'s
/// directory (or any relative `path = "..."` dependency referenced in `Cargo.toml`) mentions a
/// Danger contract attribute. Keeps `danger check --prove` from invoking `cargo` on projects
/// with neither `.dg` models nor Rust contracts.
fn has_any_contract_source(manifest: &Path) -> bool {
    let Some(root) = manifest.parent() else { return false };
    let mut roots = vec![root.to_path_buf()];
    if let Ok(toml) = std::fs::read_to_string(manifest) {
        for line in toml.lines() {
            if let Some((_, rest)) = line.split_once("path") {
                let rest = rest.trim_start();
                if let Some(rest) = rest.strip_prefix('=') {
                    let rest = rest.trim_start();
                    if let Some(rest) = rest.strip_prefix('"') {
                        if let Some((rel, _)) = rest.split_once('"') {
                            let dep = root.join(rel);
                            if dep.is_dir() {
                                roots.push(dep);
                            }
                        }
                    }
                }
            }
        }
    }
    let mut visited = BTreeSet::new();
    let mut stack = roots;
    while let Some(dir) = stack.pop() {
        let Ok(canon) = dir.canonicalize() else { continue };
        if !visited.insert(canon) {
            continue;
        }
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            if entry.file_type().is_ok_and(|t| t.is_symlink()) {
                continue;
            }
            if path.is_dir() {
                if !matches!(entry.file_name().to_str(), Some("target" | ".git" | "node_modules")) {
                    stack.push(path);
                }
            } else if path.extension().is_some_and(|e| e == "rs") {
                if let Ok(text) = std::fs::read_to_string(&path) {
                    if text.contains("requires(")
                        || text.contains("ensures(")
                        || text.contains("decreases(")
                        || text.contains("antt_proof(")
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

pub(crate) fn load(manifest: &Path) -> Result<Linked, String> {
    if !has_any_contract_source(manifest) {
        return Err(format!(
            "{} contains no .dg models or contracted Rust functions",
            manifest.display()
        ));
    }
    let metadata = super::metadata::workspace(manifest)?;
    let mut sources = Sources::default();
    let mut libs = BTreeMap::new();
    for pkg in metadata.get("packages").array() {
        let package_dir = Path::new(pkg.get("manifest_path").text())
            .parent()
            .ok_or("missing package directory")?;
        if !super::model_modules(package_dir)?.is_empty() {
            return Err("select the member containing .dg models and check it separately".into());
        }
        for target in pkg.get("targets").array() {
            let kinds = target.get("kind").strings();
            if !kinds
                .iter()
                .any(|k| matches!(k.as_str(), "lib" | "bin" | "rlib"))
            {
                return Err("Cargo contracts require ordinary lib and bin targets without build scripts, tests or examples".into());
            }
            let path = Path::new(target.get("src_path").text());
            let root = format!("target{}", sources.modules.len());
            if !kinds.iter().any(|k| k == "bin") {
                libs.insert(
                    Path::new(pkg.get("manifest_path").text())
                        .parent()
                        .ok_or("missing package directory")?
                        .to_owned(),
                    (root.clone(), target.get("name").text().to_string()),
                );
            }
            sources.visit(
                &root,
                path,
                path.parent().ok_or("missing target directory")?,
            )?;
            for dep in pkg.get("dependencies").array() {
                let dir = dep
                    .get("path")
                    .str()
                    .ok_or("Cargo contracts require workspace path dependencies")?;
                if !dep.get("kind").is_null()
                    || !dep.get("target").is_null()
                    || !dep.get("rename").is_null()
                    || dep.get("optional") != &super::json::Json::Bool(false)
                {
                    return Err(
                        "Cargo contracts require unconditional, unrenamed dependencies".into(),
                    );
                }
                let alias = dep
                    .get("rename")
                    .str()
                    .unwrap_or(dep.get("name").text())
                    .replace('-', "_");
                if sources
                    .aliases
                    .insert((root.clone(), alias.clone()), dir.to_owned())
                    .is_some()
                {
                    return Err(format!("ambiguous dependency name {alias}"));
                }
            }
        }
    }
    for ((_, alias), dir) in &mut sources.aliases {
        let (root, lib) = libs
            .get(Path::new(dir))
            .ok_or_else(|| format!("{alias} is outside this workspace"))?;
        if alias != lib {
            return Err(format!("renamed library {alias} is not supported"));
        }
        dir.clone_from(root);
    }
    let mut program = Program::default();
    for (module, mut item) in std::mem::take(&mut sources.items) {
        let id = &sources.names[&format!("{}::{}", module, item.name.as_ref().unwrap())];
        sources.resolve(&module, &mut item.body)?;
        for expr in item
            .contract
            .requires
            .iter_mut()
            .chain(&mut item.contract.decreases)
            .map(|c| &mut c.expr)
            .chain(item.contract.ensures.iter_mut().map(|c| &mut c.expr))
        {
            sources.resolve(&module, expr)?;
        }
        item.name = Some(id.clone());
        program.rust_items.push(item);
    }
    if !has_contracts(&program) {
        return Err(format!(
            "{} contains no .dg models or contracted Rust functions",
            manifest.display()
        ));
    }
    let requires: BTreeSet<_> = program
        .contracted_fns()
        .filter(|f| !f.contract.requires.is_empty())
        .filter_map(|f| f.name.as_deref())
        .collect();
    for item in &program.rust_items {
        if item.contract.is_empty() && item.body.iter().any(|t| requires.contains(t.text.as_str()))
        {
            return Err("add a contract to the caller to verify the callee's preconditions".into());
        }
    }
    Ok(Linked {
        program,
        metadata,
        sources: sources.sources,
        originals: sources.originals,
        local_names: sources.local_names,
        files: sources.files,
    })
}
