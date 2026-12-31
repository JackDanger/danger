//! Link contracts in ordinary source modules of small Cargo workspaces. Keep
//! the namespace of each definition until the call resolves, then give it a
//! unique solver name. Refuse glob imports and cfg rather than guessing bindings.
mod release;
use crate::ast::{Program, RustItem, Tokens};
use crate::formal::control::contracts::has_contracts;
pub(super) use release::build;
pub(crate) use release::strip as strip_attributes;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, PartialEq, Eq)]
enum ImportTarget {
    Module(String),
    Fn(String),
}

#[derive(Clone, Debug)]
struct UseEntry {
    path: Vec<String>,
    alias: String,
    is_pub: bool,
}

#[derive(Default)]
struct Sources {
    items: Vec<(String, RustItem)>,
    uses: Vec<(String, UseEntry)>,
    imports: BTreeMap<(String, String), ImportTarget>,
    exports: BTreeMap<(String, String), ImportTarget>,
    modules: BTreeSet<String>,
    sources: BTreeMap<PathBuf, String>,
    hashes: BTreeMap<PathBuf, String>,
    originals: BTreeMap<PathBuf, Program>,
    local_names: BTreeMap<String, String>,
    aliases: BTreeMap<(String, String), String>,
    names: BTreeMap<String, String>,
    files: BTreeMap<String, PathBuf>,
}

fn parse_use_item(module: &str, body: &Tokens) -> Result<Vec<UseEntry>, String> {
    let mut i = 0;
    let mut is_pub = false;
    if body.get(i).is_some_and(|t| t.is("pub")) {
        is_pub = true;
        i += 1;
        if body.get(i).is_some_and(|t| t.is("(")) {
            is_pub = false;
            let mut depth = 0usize;
            while i < body.len() {
                if body[i].is("(") {
                    depth += 1;
                } else if body[i].is(")") {
                    depth -= 1;
                    i += 1;
                    if depth == 0 {
                        break;
                    }
                    continue;
                }
                i += 1;
            }
        }
    }
    if !body.get(i).is_some_and(|t| t.is("use")) {
        return Err(format!("{module}: malformed use item"));
    }
    i += 1;
    let end = body.len();
    if end <= i || !body[end - 1].is(";") {
        return Err(format!("{module}: expected `;` at end of use item"));
    }
    let tree = &body[i..end - 1];
    let mut out = Vec::new();
    parse_use_tree(module, tree, &[], is_pub, &mut out)?;
    Ok(out)
}

fn parse_use_tree(
    module: &str,
    tokens: &[crate::lexer::Token],
    prefix: &[String],
    is_pub: bool,
    out: &mut Vec<UseEntry>,
) -> Result<(), String> {
    let mut path = prefix.to_vec();
    let mut i = 0;
    while i < tokens.len() {
        let tok = &tokens[i];
        if tok.is("*") {
            return Err(format!(
                "{module}: glob `use *` is not supported in Cargo contracts"
            ));
        }
        if tok.is("{") {
            let mut depth = 1usize;
            let mut close = i + 1;
            while close < tokens.len() && depth > 0 {
                if tokens[close].is("{") {
                    depth += 1;
                } else if tokens[close].is("}") {
                    depth -= 1;
                }
                if depth > 0 {
                    close += 1;
                }
            }
            if depth != 0 || close + 1 != tokens.len() {
                return Err(format!("{module}: malformed grouped use item"));
            }
            let inner = &tokens[i + 1..close];
            let mut start = 0;
            let mut brace = 0usize;
            for k in 0..=inner.len() {
                let at_sep = k == inner.len() || (brace == 0 && inner[k].is(","));
                if !at_sep {
                    if inner[k].is("{") {
                        brace += 1;
                    } else if inner[k].is("}") {
                        brace = brace.saturating_sub(1);
                    }
                    continue;
                }
                if start < k {
                    parse_use_tree(module, &inner[start..k], &path, is_pub, out)?;
                }
                start = k + 1;
            }
            return Ok(());
        }
        if tok.is("as") {
            if i + 2 != tokens.len() || !tokens[i + 1].is_ident() {
                return Err(format!("{module}: malformed `use ... as` alias"));
            }
            let alias = tokens[i + 1].text.clone();
            if path.last().is_some_and(|s| s == "self") {
                path.pop();
            }
            if path.is_empty() {
                return Err(format!("{module}: empty path in `use ... as {alias}`"));
            }
            out.push(UseEntry { path, alias, is_pub });
            return Ok(());
        }
        if !tok.is_ident() && !matches!(tok.text.as_str(), "self" | "super" | "crate") {
            return Err(format!("{module}: unsupported token `{}` in use item", tok.text));
        }
        path.push(tok.text.clone());
        i += 1;
        if i < tokens.len() {
            if tokens[i].is("::") {
                i += 1;
                if i == tokens.len() {
                    return Err(format!("{module}: trailing `::` in use item"));
                }
            } else if !tokens[i].is("as") {
                return Err(format!("{module}: expected `::` or `as` in use item"));
            }
        }
    }
    if path.last().is_some_and(|s| s == "self") {
        path.pop();
    }
    let Some(alias) = path.last().cloned() else {
        return Err(format!("{module}: empty use item"));
    };
    out.push(UseEntry { path, alias, is_pub });
    Ok(())
}

pub(crate) struct Linked {
    pub program: Program,
    sources: BTreeMap<PathBuf, String>,
    hashes: BTreeMap<PathBuf, String>,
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
        crate::deprecations::record(&path.display().to_string(), &program.deprecations);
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
                "{}: expected only plain functions, use imports, and external modules",
                path.display()
            ));
        }
        self.hashes.insert(
            path.to_owned(),
            crate::cli::toolchain::sha256_bytes(text.as_bytes()),
        );
        self.sources.insert(path.to_owned(), stripped);
        self.originals.insert(path.to_owned(), program.clone());
        for item in program.rust_items {
            if !item.attrs.is_empty() || item.only.is_some() || item.contract.antt_proof.is_some() {
                return Err(format!(
                    "{module}: only SMT contracts on ordinary Cargo functions are supported"
                ));
            }
            if item.keyword == "use" {
                for entry in parse_use_item(module, &item.body)? {
                    self.uses.push((module.to_string(), entry));
                }
                continue;
            }
            let name = item
                .name
                .as_deref()
                .ok_or("expected a named function or module")?;
            let key = format!("{module}::{name}");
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
                _ => return Err(format!("{}: Cargo contract checking supports functions, use imports, and external mod declarations, found {}",path.display(),item.keyword)),
            }
        }
        Ok(())
    }

    fn resolve_use_entry(&self, module: &str, entry: &UseEntry) -> Result<Option<ImportTarget>, String> {
        let root = module.split("::").next().unwrap();
        let mut scope = module.to_string();
        let (prefixes, last) = entry.path.split_at(entry.path.len() - 1);
        for (k, part) in prefixes.iter().enumerate() {
            match part.as_str() {
                "self" if k == 0 => {}
                "crate" if k == 0 => scope = root.into(),
                "super" => {
                    scope = scope
                        .rsplit_once("::")
                        .ok_or_else(|| format!("{module}: super above crate root"))?
                        .0
                        .to_owned();
                }
                _ => {
                    let local = format!("{scope}::{part}");
                    if self.modules.contains(&local) {
                        scope = local;
                    } else if k == 0 {
                        if let Some(target) = self.aliases.get(&(root.into(), part.clone())) {
                            scope = target.clone();
                        } else if let Some(ImportTarget::Module(target)) = self.imports.get(&(module.into(), part.clone())) {
                            scope = target.clone();
                        } else {
                            return Ok(None);
                        }
                    } else if let Some(ImportTarget::Module(target)) = self.exports.get(&(scope.clone(), part.clone())) {
                        scope = target.clone();
                    } else {
                        return Ok(None);
                    }
                }
            }
        }
        let leaf = &last[0];
        if prefixes.is_empty() && matches!(leaf.as_str(), "crate" | "super") {
            let target = if leaf == "crate" {
                root.to_owned()
            } else {
                scope
                    .rsplit_once("::")
                    .ok_or_else(|| format!("{module}: super above crate root"))?
                    .0
                    .to_owned()
            };
            return Ok(Some(ImportTarget::Module(target)));
        }
        let full = format!("{scope}::{leaf}");
        if let Some(id) = self.names.get(&full) {
            return Ok(Some(ImportTarget::Fn(id.clone())));
        }
        if self.modules.contains(&full) {
            return Ok(Some(ImportTarget::Module(full)));
        }
        if let Some(target) = self.exports.get(&(scope, leaf.clone())) {
            return Ok(Some(target.clone()));
        }
        if prefixes.is_empty() {
            if let Some(target) = self.aliases.get(&(root.into(), leaf.clone())) {
                return Ok(Some(ImportTarget::Module(target.clone())));
            }
        }
        Ok(None)
    }

    fn resolve_uses(&mut self) -> Result<(), String> {
        let mut pending = std::mem::take(&mut self.uses);
        for _ in 0..16 {
            if pending.is_empty() {
                return Ok(());
            }
            let mut next = Vec::new();
            let mut progressed = false;
            for (module, entry) in pending {
                match self.resolve_use_entry(&module, &entry)? {
                    Some(target) => {
                        let key = (module.clone(), entry.alias.clone());
                        let local_key = format!("{module}::{}", entry.alias);
                        if self.names.contains_key(&local_key) || self.modules.contains(&local_key) {
                            return Err(format!("{module}: import `{}` conflicts with local item", entry.alias));
                        }
                        if let Some(prev) = self.imports.insert(key.clone(), target.clone()) {
                            if prev != target {
                                return Err(format!("{module}: conflicting import `{}`", entry.alias));
                            }
                        }
                        if entry.is_pub {
                            if let Some(prev) = self.exports.insert(key, target.clone()) {
                                if prev != target {
                                    return Err(format!("{module}: conflicting re-export `{}`", entry.alias));
                                }
                            }
                        }
                        progressed = true;
                    }
                    None => next.push((module, entry)),
                }
            }
            pending = next;
            if !progressed {
                break;
            }
        }
        if let Some((module, entry)) = pending.first() {
            return Err(format!("{module}: unresolved use {}", entry.path.join("::")));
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
                                if let Some(ImportTarget::Module(target)) = self.imports.get(&(module.into(), part.clone())) {
                                    scope = target.clone();
                                } else {
                                    scope = self
                                        .aliases
                                        .get(&(root.into(), part.clone()))
                                        .ok_or_else(|| format!("{module}: unresolved module {part}"))?
                                        .clone();
                                }
                            } else if let Some(ImportTarget::Module(target)) = self.exports.get(&(scope.clone(), part.clone())) {
                                scope = target.clone();
                            } else {
                                return Err(format!("unresolved module {local}"));
                            }
                        }
                    }
                }
                let last = &tokens[end].text;
                let key = format!("{scope}::{last}");
                if let Some(id) = self.names.get(&key) {
                    tokens[i].text.clone_from(id);
                    tokens.drain(i + 1..=end);
                    end = i;
                } else if end == i {
                    if let Some(ImportTarget::Fn(id)) = self.imports.get(&(module.into(), last.clone())) {
                        tokens[i].text.clone_from(id);
                    }
                } else if let Some(ImportTarget::Fn(id)) = self.exports.get(&(scope, last.clone())) {
                    tokens[i].text.clone_from(id);
                    tokens.drain(i + 1..=end);
                    end = i;
                } else {
                    return Err(format!("unresolved Cargo contract call {key}"));
                }
            }
            i = end + 1;
        }
        Ok(())
    }
}

/// A plain package without contracts needs no Cargo process. Defer path
/// dependencies, custom targets and workspace membership to Cargo itself.
/// Do not interpret arbitrary strings in a manifest as directories to scan.
fn has_any_contract_source(manifest: &Path) -> bool {
    let root = manifest.parent().filter(|r| !r.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let Ok(toml) = std::fs::read_to_string(manifest) else {return true};
    if toml.contains("path") || toml.contains("members") || toml.contains("workspace.") {
        return true;
    }
    let mut stack = vec![root.join("src")];
    while let Some(dir) = stack.pop() {
        if dir.is_symlink() {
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
                    if text.contains("requires")
                        || text.contains("ensures")
                        || text.contains("decreases")
                        || text.contains("antt_proof")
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
                    || dep.get("optional") != &super::json::Json::Bool(false)
                {
                    return Err(
                        "Cargo contracts require unconditional workspace path dependencies".into(),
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
        let (root, _lib) = libs
            .get(Path::new(dir.as_str()))
            .ok_or_else(|| format!("{alias} is outside this workspace"))?;
        dir.clone_from(root);
    }
    sources.resolve_uses()?;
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
        hashes: sources.hashes,
        originals: sources.originals,
        local_names: sources.local_names,
        files: sources.files,
    })
}
