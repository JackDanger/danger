//! Link contracts in ordinary source modules of Cargo workspaces, including
//! selected features, `#[cfg(...)]` gating, structs, inherent impls, traits,
//! and mixed Rust/model packages. Keep the namespace of each definition until
//! paths resolve, then assign a deterministic canonical mangled identifier so
//! proof identities stay invariant across feature flags, traversal order, and
//! `.dg` models. Refuse glob imports and unsupported attributes rather than
//! guessing bindings.
mod release;
use crate::ast::{Program, RustItem, Tokens};
use crate::cargo::cfg::Cfg;
use crate::cargo::json::Json;
use crate::cargo::Selection;
use crate::formal::control::contracts::has_contracts;
use crate::lexer::{Kind, Token};
pub(super) use release::build;
pub(crate) use release::strip as strip_attributes;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, PartialEq, Eq)]
enum ImportTarget {
    Module(String),
    Fn(String),
    Type(String),
    Trait(String),
}

#[derive(Clone, Debug)]
struct UseEntry {
    path: Vec<String>,
    alias: String,
    is_pub: bool,
}

#[derive(Clone)]
struct PendingImpl {
    module: String,
    item: RustItem,
    path: PathBuf,
}

#[derive(Default)]
struct Sources {
    items: Vec<(String, RustItem)>,
    pending_impls: Vec<PendingImpl>,
    uses: Vec<(String, UseEntry)>,
    imports: BTreeMap<(String, String), ImportTarget>,
    exports: BTreeMap<(String, String), ImportTarget>,
    modules: BTreeSet<String>,
    sources: BTreeMap<PathBuf, String>,
    hashes: BTreeMap<PathBuf, String>,
    originals: BTreeMap<PathBuf, Program>,
    local_names: BTreeMap<String, String>,
    display_names: BTreeMap<String, String>,
    aliases: BTreeMap<(String, String), String>,
    fn_names: BTreeMap<String, String>,
    type_names: BTreeMap<String, String>,
    trait_names: BTreeMap<String, String>,
    trait_methods: BTreeMap<String, Vec<String>>,
    files: BTreeMap<String, PathBuf>,
}

fn escape_ident(seg: &str) -> String {
    seg.replace('_', "_u")
}

fn mangle_path(module: &str, name: &str) -> String {
    let mut parts: Vec<String> = module.split("::").map(escape_ident).collect();
    parts.push(escape_ident(name));
    format!("__dg_contract_{}", parts.join("__"))
}

fn host_cfg(features: Vec<String>) -> Cfg {
    let vendor = if cfg!(target_os = "macos") {
        "apple"
    } else if cfg!(target_os = "windows") {
        "pc"
    } else {
        "unknown"
    };
    Cfg {
        features,
        target_arch: std::env::consts::ARCH.to_owned(),
        target_os: std::env::consts::OS.to_owned(),
        target_vendor: vendor.to_owned(),
        ..Cfg::default()
    }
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
    tokens: &[Token],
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

fn is_contract_attr_name(name: &str) -> bool {
    matches!(
        name,
        "requires" | "ensures" | "decreases" | "invariant" | "fresh" | "opaque"
    )
}

fn strip_contract_token_groups<'a>(tokens: impl IntoIterator<Item = &'a Token>) -> Vec<&'a str> {
    let all: Vec<&Token> = tokens.into_iter().collect();
    let mut out = Vec::with_capacity(all.len());
    let mut i = 0;
    while i < all.len() {
        if all[i].is("#")
            && all.get(i + 1).is_some_and(|t| t.is("["))
            && all.get(i + 2).is_some_and(|t| is_contract_attr_name(&t.text))
            && all.get(i + 3).is_some_and(|t| t.is("("))
        {
            let mut depth = 0i32;
            let mut j = i + 1;
            while j < all.len() {
                depth += i32::from(all[j].is("[")) - i32::from(all[j].is("]"));
                j += 1;
                if depth == 0 {
                    break;
                }
            }
            if depth == 0 {
                i = j;
                continue;
            }
        }
        out.push(all[i].text.as_str());
        i += 1;
    }
    out
}

fn eval_cfg_attrs(attrs: &[Token], cfg: &Cfg, module: &str) -> Result<bool, String> {
    let mut i = 0;
    let mut active = true;
    while i < attrs.len() {
        if !attrs[i].is("#") || !attrs.get(i + 1).is_some_and(|t| t.is("[")) {
            return Err(format!("{module}: unsupported attribute in Cargo contracts"));
        }
        let end = crate::sugar::matching_close(attrs, i + 1)
            .ok_or_else(|| format!("{module}: unterminated attribute"))?;
        let group = &attrs[i + 2..end];
        if !group.first().is_some_and(|t| t.is("cfg"))
            || !group.get(1).is_some_and(|t| t.is("("))
            || crate::sugar::matching_close(group, 1) != Some(group.len() - 1)
        {
            return Err(format!(
                "{module}: only `#[cfg(...)]` and SMT contract attributes are supported in Cargo contracts"
            ));
        }
        let inner = &group[2..group.len() - 1];
        let rendered = crate::lexer::render(inner);
        let ctokens = crate::cargo::tokens::Tokens::lex(&rendered)?;
        if !cfg.holds(&ctokens, 0, ctokens.len())? {
            active = false;
        }
        i = end + 1;
    }
    Ok(active)
}

fn filter_block_items_by_cfg(body: &mut Tokens, cfg: &Cfg, module: &str) -> Result<Vec<String>, String> {
    let Some(open) = body.iter().position(|t| t.is("{")) else {
        return Ok(Vec::new());
    };
    let Some(close) = body.iter().rposition(|t| t.is("}")) else {
        return Ok(Vec::new());
    };
    if close <= open {
        return Ok(Vec::new());
    }
    let inner = &body[open + 1..close];
    let mut kept = Vec::with_capacity(inner.len());
    let mut method_names = Vec::new();
    let mut i = 0;
    while i < inner.len() {
        let start = i;
        let mut cfg_attrs = Vec::new();
        while inner.get(i).is_some_and(|t| t.is("#")) && inner.get(i + 1).is_some_and(|t| t.is("[")) {
            let end = crate::sugar::matching_close(inner, i + 1)
                .ok_or_else(|| format!("{module}: unterminated attribute inside block"))?;
            let is_contract = inner.get(i + 2).is_some_and(|t| is_contract_attr_name(&t.text));
            if !is_contract {
                cfg_attrs.extend_from_slice(&inner[i..=end]);
            }
            i = end + 1;
        }
        if i >= inner.len() {
            kept.extend_from_slice(&inner[start..i]);
            break;
        }
        let mut kw_pos = i;
        if inner.get(kw_pos).is_some_and(|t| t.is("pub")) {
            kw_pos += 1;
            if inner.get(kw_pos).is_some_and(|t| t.is("(")) {
                kw_pos = crate::sugar::matching_close(inner, kw_pos)
                    .ok_or_else(|| format!("{module}: unterminated visibility"))?
                    + 1;
            }
        }
        while let Some(t) = inner.get(kw_pos) {
            if matches!(t.text.as_str(), "const" | "unsafe" | "async")
                && inner
                    .get(kw_pos + 1)
                    .is_some_and(|n| matches!(n.text.as_str(), "fn" | "unsafe" | "async" | "extern"))
            {
                kw_pos += 1;
            } else if t.is("extern") {
                kw_pos += 1;
                if inner.get(kw_pos).is_some_and(|n| n.kind == Kind::Literal) {
                    kw_pos += 1;
                }
            } else {
                break;
            }
        }
        let kw = inner.get(kw_pos).map(|t| t.text.as_str()).unwrap_or("");
        let mname = inner
            .get(kw_pos + 1)
            .filter(|t| t.is_ident())
            .map(|t| t.text.clone());
        let ends_at_semi_only = matches!(kw, "use" | "const" | "static" | "type");
        let mut depth = 0i32;
        let mut j = kw_pos;
        while let Some(t) = inner.get(j) {
            if t.kind != Kind::Literal {
                if matches!(t.text.as_str(), "(" | "[" | "{") {
                    depth += 1;
                } else if matches!(t.text.as_str(), ")" | "]" | "}") {
                    depth -= 1;
                    if depth == 0 && t.is("}") && !ends_at_semi_only {
                        j += 1;
                        break;
                    }
                } else if depth == 0 && t.is(";") {
                    j += 1;
                    break;
                }
            }
            j += 1;
        }
        if j <= start {
            kept.push(inner[start].clone());
            i = start + 1;
            continue;
        }
        if eval_cfg_attrs(&cfg_attrs, cfg, module)? {
            // Drop evaluated #[cfg(...)] attrs while retaining contract attrs and item body.
            let mut k = start;
            while k < j {
                if inner.get(k).is_some_and(|t| t.is("#"))
                    && inner.get(k + 1).is_some_and(|t| t.is("["))
                {
                    let end = crate::sugar::matching_close(inner, k + 1).unwrap_or(k);
                    let is_contract = inner.get(k + 2).is_some_and(|t| is_contract_attr_name(&t.text));
                    if is_contract {
                        kept.extend_from_slice(&inner[k..=end]);
                    }
                    k = end + 1;
                    if k >= i {
                        kept.extend_from_slice(&inner[k..j]);
                        break;
                    }
                } else {
                    kept.extend_from_slice(&inner[k..j]);
                    break;
                }
            }
            if kw == "fn" {
                if let Some(n) = mname {
                    method_names.push(n);
                }
            }
        }
        i = j;
    }
    let mut rebuilt = body[..=open].to_vec();
    rebuilt.extend(kept);
    rebuilt.extend_from_slice(&body[close..]);
    *body = rebuilt;
    Ok(method_names)
}

pub(crate) struct Linked {
    pub program: Program,
    sources: BTreeMap<PathBuf, String>,
    hashes: BTreeMap<PathBuf, String>,
    originals: BTreeMap<PathBuf, Program>,
    local_names: BTreeMap<String, String>,
    pub display_names: BTreeMap<String, String>,
    metadata: Json,
    pub files: BTreeMap<String, PathBuf>,
}

pub(crate) fn demangle(display_names: &BTreeMap<String, String>, text: &str) -> String {
    if !text.contains("__dg_contract_") {
        return text.to_owned();
    }
    let mut out = String::with_capacity(text.len());
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_alphanumeric() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &text[start..i];
            if let Some(pretty) = display_names.get(word) {
                out.push_str(pretty);
            } else {
                out.push_str(word);
            }
        } else {
            let ch = text[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

impl Sources {
    fn register_symbol(
        &mut self,
        module: &str,
        name: &str,
        kind: &str,
    ) -> Result<String, String> {
        let key = format!("{module}::{name}");
        let id = mangle_path(module, name);
        let target = match kind {
            "fn" => &mut self.fn_names,
            "struct" => &mut self.type_names,
            "trait" => &mut self.trait_names,
            _ => unreachable!(),
        };
        if target.insert(key.clone(), id.clone()).is_some() {
            return Err(format!("duplicate {kind} {key}"));
        }
        self.display_names.insert(id.clone(), key);
        Ok(id)
    }

    fn visit(&mut self, module: &str, path: &Path, folder: &Path, cfg: &Cfg) -> Result<(), String> {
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
        let stripped = release::strip(&text)?;
        let clean = crate::lexer::lex(&stripped)
            .map_err(|e| crate::located(&path.display().to_string(), &text, e))?;
        let parsed_tokens = strip_contract_token_groups(
            program
                .rust_items
                .iter()
                .flat_map(|item| item.attrs.iter().chain(&item.body)),
        );
        if !clean.iter().map(|t| t.text.as_str()).eq(parsed_tokens) {
            return Err(format!(
                "{}: expected only plain functions, structs, traits, impls, use imports, and external modules",
                path.display()
            ));
        }
        self.hashes.insert(
            path.to_owned(),
            crate::cli::toolchain::sha256_bytes(text.as_bytes()),
        );
        self.sources.insert(path.to_owned(), stripped);
        self.originals.insert(path.to_owned(), program.clone());
        for mut item in program.rust_items {
            if item.only.is_some() || item.contract.antt_proof.is_some() {
                return Err(format!(
                    "{module}: only SMT contracts on ordinary Cargo items are supported"
                ));
            }
            if !eval_cfg_attrs(&item.attrs, cfg, module)? {
                continue;
            }
            item.attrs.clear();
            if item.keyword == "use" {
                for entry in parse_use_item(module, &item.body)? {
                    self.uses.push((module.to_string(), entry));
                }
                continue;
            }
            if item.keyword == "impl" {
                filter_block_items_by_cfg(&mut item.body, cfg, module)?;
                self.pending_impls.push(PendingImpl {
                    module: module.to_owned(),
                    item,
                    path: path.to_owned(),
                });
                continue;
            }
            let name = item
                .name
                .as_deref()
                .ok_or("expected a named function, struct, trait, or module")?;
            let key = format!("{module}::{name}");
            match item.keyword.as_str() {
                "mod" if item.body.last().is_some_and(|t| t.is(";")) => {
                    let flat = folder.join(format!("{name}.rs"));
                    let child = folder.join(name);
                    let nested = child.join("mod.rs");
                    if !flat.is_file() && !nested.is_file() && folder.join(format!("{name}.dg")).is_file() {
                        continue;
                    }
                    if flat.is_file() == nested.is_file() {
                        return Err(format!("expected exactly one source file for {key}"));
                    }
                    self.visit(
                        &key,
                        if flat.is_file() { &flat } else { &nested },
                        &child,
                        cfg,
                    )?;
                }
                "fn" => {
                    let id = self.register_symbol(module, name, "fn")?;
                    self.local_names.insert(id.clone(), name.to_owned());
                    self.files.insert(id, path.to_owned());
                    self.items.push((module.to_string(), item));
                }
                "struct" => {
                    let id = self.register_symbol(module, name, "struct")?;
                    self.files.insert(id, path.to_owned());
                    self.items.push((module.to_string(), item));
                }
                "trait" => {
                    let method_names = filter_block_items_by_cfg(&mut item.body, cfg, module)?;
                    let id = self.register_symbol(module, name, "trait")?;
                    self.files.insert(format!("trait {id}"), path.to_owned());
                    self.trait_methods.insert(id, method_names);
                    self.items.push((module.to_string(), item));
                }
                other => {
                    return Err(format!(
                        "{}: Cargo contract checking supports functions, structs, traits, impls, use imports, and external mod declarations, found {other}",
                        path.display()
                    ));
                }
            }
        }
        Ok(())
    }

    fn resolve_module_path(&self, module: &str, segs: &[String]) -> Result<Option<String>, String> {
        let root = module.split("::").next().unwrap();
        let mut scope = module.to_owned();
        for (k, part) in segs.iter().enumerate() {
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
                        } else if let Some(ImportTarget::Module(target)) =
                            self.imports.get(&(module.into(), part.clone()))
                        {
                            scope = target.clone();
                        } else {
                            return Ok(None);
                        }
                    } else if let Some(ImportTarget::Module(target)) =
                        self.exports.get(&(scope.clone(), part.clone()))
                    {
                        scope = target.clone();
                    } else {
                        return Ok(None);
                    }
                }
            }
        }
        Ok(Some(scope))
    }

    fn lookup_symbol_in(&self, scope: &str, leaf: &str, allow_aliases: bool) -> Option<ImportTarget> {
        let full = format!("{scope}::{leaf}");
        if let Some(id) = self.fn_names.get(&full) {
            return Some(ImportTarget::Fn(id.clone()));
        }
        if let Some(id) = self.type_names.get(&full) {
            return Some(ImportTarget::Type(id.clone()));
        }
        if let Some(id) = self.trait_names.get(&full) {
            return Some(ImportTarget::Trait(id.clone()));
        }
        if self.modules.contains(&full) {
            return Some(ImportTarget::Module(full));
        }
        if let Some(target) = self.exports.get(&(scope.to_owned(), leaf.to_owned())) {
            return Some(target.clone());
        }
        if allow_aliases {
            let root = scope.split("::").next().unwrap();
            if let Some(target) = self.aliases.get(&(root.to_owned(), leaf.to_owned())) {
                return Some(ImportTarget::Module(target.clone()));
            }
        }
        None
    }

    fn resolve_use_entry(&self, module: &str, entry: &UseEntry) -> Result<Option<ImportTarget>, String> {
        let root = module.split("::").next().unwrap();
        let (prefixes, last) = entry.path.split_at(entry.path.len() - 1);
        let Some(scope) = self.resolve_module_path(module, prefixes)? else {
            return Ok(None);
        };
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
        Ok(self.lookup_symbol_in(&scope, leaf, prefixes.is_empty()))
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
                        if self.fn_names.contains_key(&local_key)
                            || self.type_names.contains_key(&local_key)
                            || self.trait_names.contains_key(&local_key)
                            || self.modules.contains(&local_key)
                        {
                            return Err(format!(
                                "{module}: import `{}` conflicts with local item",
                                entry.alias
                            ));
                        }
                        if let Some(prev) = self.imports.insert(key.clone(), target.clone()) {
                            if prev != target {
                                return Err(format!(
                                    "{module}: conflicting import `{}`",
                                    entry.alias
                                ));
                            }
                        }
                        if entry.is_pub {
                            if let Some(prev) = self.exports.insert(key, target.clone()) {
                                if prev != target {
                                    return Err(format!(
                                        "{module}: conflicting re-export `{}`",
                                        entry.alias
                                    ));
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

    fn resolve_path_target(&self, module: &str, segs: &[String]) -> Result<Option<ImportTarget>, String> {
        if segs.is_empty() {
            return Ok(None);
        }
        if segs.len() == 1 {
            let leaf = &segs[0];
            if let Some(t) = self.lookup_symbol_in(module, leaf, false) {
                return Ok(Some(t));
            }
            if let Some(t) = self.imports.get(&(module.to_owned(), leaf.clone())) {
                return Ok(Some(t.clone()));
            }
            return Ok(None);
        }
        let (prefixes, last) = segs.split_at(segs.len() - 1);
        let Some(scope) = self.resolve_module_path(module, prefixes)? else {
            return Ok(None);
        };
        Ok(self.lookup_symbol_in(&scope, &last[0], false))
    }

    fn resolve_type_or_trait_path(&self, module: &str, tokens: &mut Tokens, start: usize, end: usize) -> Result<usize, String> {
        let segs: Vec<String> = (start..=end).step_by(2).map(|k| tokens[k].text.clone()).collect();
        if let Some(ImportTarget::Type(id) | ImportTarget::Trait(id)) =
            self.resolve_path_target(module, &segs)?
        {
            tokens[start].text = id;
            tokens.drain(start + 1..=end);
            return Ok(start);
        }
        if segs.len() > 1 {
            return Err(format!(
                "{module}: unresolved type or trait `{}`",
                segs.join("::")
            ));
        }
        Ok(end)
    }

    fn resolve_type_region(&self, module: &str, tokens: &mut Tokens, start: usize, mut limit: usize) -> Result<usize, String> {
        let mut i = start;
        while i < limit && i < tokens.len() {
            if tokens[i].is("#") && tokens.get(i + 1).is_some_and(|t| t.is("[")) {
                if let Some(close) = crate::sugar::matching_close(tokens, i + 1) {
                    i = close + 1;
                    continue;
                }
            }
            if !tokens[i].is_ident() {
                i += 1;
                continue;
            }
            let mut end = i;
            while end + 2 < limit
                && tokens.get(end + 1).is_some_and(|t| t.is("::"))
                && tokens.get(end + 2).is_some_and(|t| t.is_ident())
            {
                end += 2;
            }
            let segs: Vec<String> = (i..=end).step_by(2).map(|k| tokens[k].text.clone()).collect();
            let old_len = tokens.len();
            if let Some(ImportTarget::Type(id) | ImportTarget::Trait(id)) =
                self.resolve_path_target(module, &segs)?
            {
                tokens[i].text = id;
                tokens.drain(i + 1..=end);
                let delta = old_len - tokens.len();
                limit = limit.saturating_sub(delta);
                i += 1;
                continue;
            }
            i = end + 1;
        }
        Ok(limit)
    }

    fn resolve_fn_header_and_body(&self, module: &str, tokens: &mut Tokens) -> Result<(), String> {
        let mut i = 0;
        let mut body_start = None;
        let mut type_params = BTreeSet::new();
        while i < tokens.len() {
            if tokens[i].is("#") && tokens.get(i + 1).is_some_and(|t| t.is("[")) {
                if let Some(close) = crate::sugar::matching_close(tokens, i + 1) {
                    self.resolve_expr_range(module, tokens, i + 2, close, &type_params)?;
                    i = close + 1;
                    continue;
                }
            }
            if tokens[i].is("fn") {
                i += 2;
                if i < tokens.len() && tokens[i].is("<") {
                    let mut depth = 0i32;
                    let lt = i;
                    let mut gt = lt;
                    while gt < tokens.len() {
                        depth += i32::from(tokens[gt].is("<")) - i32::from(tokens[gt].is(">"));
                        if depth == 0 {
                            break;
                        }
                        gt += 1;
                    }
                    if gt < tokens.len() {
                        let mut k = lt + 1;
                        let mut bound_end = gt;
                        while k < bound_end {
                            if tokens[k].is_ident()
                                && (k == lt + 1 || tokens[k - 1].is(","))
                            {
                                type_params.insert(tokens[k].text.clone());
                            }
                            if tokens[k].is(":") {
                                let seg_start = k + 1;
                                let mut seg_end = seg_start;
                                while seg_end < bound_end && !tokens[seg_end].is(",") {
                                    seg_end += 1;
                                }
                                let new_end = self.resolve_type_region(module, tokens, seg_start, seg_end)?;
                                bound_end = bound_end.saturating_sub(seg_end - new_end);
                                k = new_end;
                            }
                            k += 1;
                        }
                        i = bound_end + 1;
                    }
                }
                if i < tokens.len() && tokens[i].is("(") {
                    if let Some(mut close) = crate::sugar::matching_close(tokens, i) {
                        let mut k = i + 1;
                        while k < close {
                            if tokens[k].is(":") {
                                let seg_start = k + 1;
                                let mut seg_end = seg_start;
                                let mut d = 0i32;
                                while seg_end < close {
                                    if matches!(tokens[seg_end].text.as_str(), "(" | "[" | "<") {
                                        d += 1;
                                    } else if matches!(tokens[seg_end].text.as_str(), ")" | "]" | ">") {
                                        d -= 1;
                                    } else if d == 0 && tokens[seg_end].is(",") {
                                        break;
                                    }
                                    seg_end += 1;
                                }
                                let new_end = self.resolve_type_region(module, tokens, seg_start, seg_end)?;
                                let delta = seg_end - new_end;
                                close = close.saturating_sub(delta);
                                k = new_end;
                            }
                            k += 1;
                        }
                        i = close + 1;
                    }
                }
                let mut sig_end = i;
                while sig_end < tokens.len() && !tokens[sig_end].is("{") && !tokens[sig_end].is(";") {
                    sig_end += 1;
                }
                if i < sig_end && tokens[i].is("->") {
                    let mut arrow_end = i + 1;
                    while arrow_end < sig_end && !tokens[arrow_end].is("where") {
                        arrow_end += 1;
                    }
                    let new_end = self.resolve_type_region(module, tokens, i + 1, arrow_end)?;
                    sig_end = sig_end.saturating_sub(arrow_end - new_end);
                    i = new_end;
                }
                if i < sig_end && tokens[i].is("where") {
                    let mut k = i + 1;
                    while k < sig_end {
                        if tokens[k].is(":") {
                            let seg_start = k + 1;
                            let mut seg_end = seg_start;
                            while seg_end < sig_end && !tokens[seg_end].is(",") {
                                seg_end += 1;
                            }
                            let new_end = self.resolve_type_region(module, tokens, seg_start, seg_end)?;
                            sig_end = sig_end.saturating_sub(seg_end - new_end);
                            k = new_end;
                        }
                        k += 1;
                    }
                }
                if tokens.get(sig_end).is_some_and(|t| t.is("{")) {
                    body_start = Some(sig_end);
                }
                break;
            }
            i += 1;
        }
        if let Some(start) = body_start {
            let end = tokens.len();
            self.resolve_expr_range(module, tokens, start, end, &type_params)?;
        }
        Ok(())
    }

    fn resolve_expr_range(
        &self,
        module: &str,
        tokens: &mut Tokens,
        start: usize,
        mut limit: usize,
        type_params: &BTreeSet<String>,
    ) -> Result<usize, String> {
        let mut i = start;
        while i < limit && i < tokens.len() {
            if tokens[i].is("let") {
                let mut k = i + 1;
                while k < limit && !tokens[k].is(":") && !tokens[k].is("=") && !tokens[k].is(";") {
                    k += 1;
                }
                if k < limit && tokens[k].is(":") {
                    let seg_start = k + 1;
                    let mut seg_end = seg_start;
                    let mut d = 0i32;
                    while seg_end < limit {
                        if matches!(tokens[seg_end].text.as_str(), "(" | "[" | "<" | "{") {
                            d += 1;
                        } else if matches!(tokens[seg_end].text.as_str(), ")" | "]" | ">" | "}") {
                            d -= 1;
                        } else if d == 0 && (tokens[seg_end].is("=") || tokens[seg_end].is(";")) {
                            break;
                        }
                        seg_end += 1;
                    }
                    let new_end = self.resolve_type_region(module, tokens, seg_start, seg_end)?;
                    limit = limit.saturating_sub(seg_end - new_end);
                    i = new_end;
                    continue;
                }
            }
            if !tokens[i].is_ident() || (i > 0 && tokens[i - 1].is(".")) {
                i += 1;
                continue;
            }
            let mut end = i;
            while end + 2 < limit
                && tokens.get(end + 1).is_some_and(|t| t.is("::"))
                && tokens.get(end + 2).is_some_and(|t| t.is_ident())
            {
                end += 2;
            }
            let next_tok = tokens.get(end + 1).map(|t| t.text.as_str());
            if next_tok == Some("(") {
                let segs: Vec<String> = (i..=end).step_by(2).map(|k| tokens[k].text.clone()).collect();
                let old_len = tokens.len();
                if let Some(ImportTarget::Fn(id)) = self.resolve_path_target(module, &segs)? {
                    tokens[i].text = id;
                    tokens.drain(i + 1..=end);
                    limit = limit.saturating_sub(old_len - tokens.len());
                    i += 1;
                    continue;
                }
                if segs.len() >= 2 {
                    if segs.len() == 2 && (segs[0] == "Self" || type_params.contains(&segs[0])) {
                        i = end + 1;
                        continue;
                    }
                    let prefix_segs = &segs[..segs.len() - 1];
                    if let Some(ImportTarget::Type(id) | ImportTarget::Trait(id)) =
                        self.resolve_path_target(module, prefix_segs)?
                    {
                        let method = segs.last().unwrap().clone();
                        tokens[i].text = id;
                        tokens[i + 1].text = "::".into();
                        tokens[i + 2].text = method;
                        if end > i + 2 {
                            tokens.drain(i + 3..=end);
                        }
                        limit = limit.saturating_sub(old_len - tokens.len());
                        i += 3;
                        continue;
                    }
                    let key = segs.join("::");
                    return Err(format!("{module}: unresolved Cargo contract call {key}"));
                }
            } else if next_tok == Some("{")
                && !matches!(
                    tokens[i].text.as_str(),
                    "if" | "else" | "match" | "while" | "for" | "loop" | "unsafe" | "return" | "struct" | "impl" | "trait" | "fn"
                )
            {
                let segs: Vec<String> = (i..=end).step_by(2).map(|k| tokens[k].text.clone()).collect();
                let old_len = tokens.len();
                if let Some(ImportTarget::Type(id)) = self.resolve_path_target(module, &segs)? {
                    tokens[i].text = id;
                    tokens.drain(i + 1..=end);
                    limit = limit.saturating_sub(old_len - tokens.len());
                    i += 1;
                    continue;
                }
            }
            i = end + 1;
        }
        Ok(limit)
    }

    fn resolve_block_methods(&self, module: &str, body: &mut Tokens) -> Result<Vec<String>, String> {
        let Some(open) = body.iter().position(|t| t.is("{")) else {
            return Ok(Vec::new());
        };
        let Some(close) = body.iter().rposition(|t| t.is("}")) else {
            return Ok(Vec::new());
        };
        if close <= open {
            return Ok(Vec::new());
        }
        let inner = &body[open + 1..close];
        let mut out = Vec::with_capacity(inner.len());
        let mut method_names = Vec::new();
        let mut i = 0;
        while i < inner.len() {
            let start = i;
            while inner.get(i).is_some_and(|t| t.is("#")) && inner.get(i + 1).is_some_and(|t| t.is("[")) {
                i = crate::sugar::matching_close(inner, i + 1).unwrap_or(i) + 1;
            }
            let mut kw_pos = i;
            if inner.get(kw_pos).is_some_and(|t| t.is("pub")) {
                kw_pos += 1;
                if inner.get(kw_pos).is_some_and(|t| t.is("(")) {
                    kw_pos = crate::sugar::matching_close(inner, kw_pos).unwrap_or(kw_pos) + 1;
                }
            }
            while let Some(t) = inner.get(kw_pos) {
                if matches!(t.text.as_str(), "const" | "unsafe" | "async")
                    && inner
                        .get(kw_pos + 1)
                        .is_some_and(|n| matches!(n.text.as_str(), "fn" | "unsafe" | "async" | "extern"))
                {
                    kw_pos += 1;
                } else {
                    break;
                }
            }
            let kw = inner.get(kw_pos).map(|t| t.text.as_str()).unwrap_or("");
            let mname = inner
                .get(kw_pos + 1)
                .filter(|t| t.is_ident())
                .map(|t| t.text.clone());
            let mut depth = 0i32;
            let mut j = kw_pos;
            while let Some(t) = inner.get(j) {
                if t.kind != Kind::Literal {
                    if matches!(t.text.as_str(), "(" | "[" | "{") {
                        depth += 1;
                    } else if matches!(t.text.as_str(), ")" | "]" | "}") {
                        depth -= 1;
                        if depth == 0 && t.is("}") {
                            j += 1;
                            break;
                        }
                    } else if depth == 0 && t.is(";") {
                        j += 1;
                        break;
                    }
                }
                j += 1;
            }
            if j <= start {
                out.push(inner[start].clone());
                i = start + 1;
                continue;
            }
            let mut chunk = inner[start..j].to_vec();
            if kw == "fn" {
                self.resolve_fn_header_and_body(module, &mut chunk)?;
                if let Some(n) = mname {
                    method_names.push(n);
                }
            }
            out.extend(chunk);
            i = j;
        }
        let mut rebuilt = body[..=open].to_vec();
        rebuilt.extend(out);
        rebuilt.extend_from_slice(&body[close..]);
        *body = rebuilt;
        Ok(method_names)
    }

    fn resolve_struct_fields(&self, module: &str, body: &mut Tokens) -> Result<(), String> {
        let Some(open) = body.iter().position(|t| t.is("{")) else {
            return Ok(());
        };
        let Some(mut close) = body.iter().rposition(|t| t.is("}")) else {
            return Ok(());
        };
        let mut k = open + 1;
        while k < close {
            if body[k].is(":") {
                let seg_start = k + 1;
                let mut seg_end = seg_start;
                let mut d = 0i32;
                while seg_end < close {
                    if matches!(body[seg_end].text.as_str(), "(" | "[" | "<") {
                        d += 1;
                    } else if matches!(body[seg_end].text.as_str(), ")" | "]" | ">") {
                        d -= 1;
                    } else if d == 0 && body[seg_end].is(",") {
                        break;
                    }
                    seg_end += 1;
                }
                let new_end = self.resolve_type_region(module, body, seg_start, seg_end)?;
                close = close.saturating_sub(seg_end - new_end);
                k = new_end;
            }
            k += 1;
        }
        Ok(())
    }

    fn resolve_impls(&mut self) -> Result<(), String> {
        let pending = std::mem::take(&mut self.pending_impls);
        for p in pending {
            let mut item = p.item;
            let Some(open) = item.body.iter().position(|t| t.is("{")) else {
                return Err(format!("{}: malformed impl block", p.module));
            };
            let Some(impl_pos) = item.body[..open].iter().position(|t| t.is("impl")) else {
                return Err(format!("{}: malformed impl header", p.module));
            };
            let for_pos = item.body[..open].iter().position(|t| t.is("for"));
            let (trait_id, ty_id) = if let Some(fp) = for_pos {
                let mut trait_end = fp - 1;
                let trait_start = impl_pos + 1;
                let old_len = item.body.len();
                let new_end = self.resolve_type_or_trait_path(&p.module, &mut item.body, trait_start, trait_end)?;
                let delta = old_len - item.body.len();
                trait_end = new_end;
                let new_fp = fp - delta;
                let new_open = open - delta;
                let ty_start = new_fp + 1;
                let ty_end = new_open - 1;
                self.resolve_type_or_trait_path(&p.module, &mut item.body, ty_start, ty_end)?;
                (Some(item.body[trait_start..=trait_end].iter().map(|t| t.text.as_str()).collect::<String>()),
                 item.body[ty_start..item.body.iter().position(|t| t.is("{")).unwrap()].iter().map(|t| t.text.as_str()).collect::<String>())
            } else {
                let ty_start = impl_pos + 1;
                let ty_end = open - 1;
                let new_end = self.resolve_type_or_trait_path(&p.module, &mut item.body, ty_start, ty_end)?;
                (None, item.body[ty_start..=new_end].iter().map(|t| t.text.as_str()).collect::<String>())
            };
            let method_names = self.resolve_block_methods(&p.module, &mut item.body)?;
            if let Some(tid) = trait_id {
                self.files
                    .insert(format!("{tid} for {ty_id}"), p.path.clone());
                let mut all_methods: BTreeSet<String> = method_names.into_iter().collect();
                if let Some(defaults) = self.trait_methods.get(&tid) {
                    all_methods.extend(defaults.iter().cloned());
                }
                for m in all_methods {
                    self.files
                        .insert(format!("<{ty_id} as {tid}>::{m}"), p.path.clone());
                }
            } else {
                for m in method_names {
                    self.files.insert(format!("{ty_id}::{m}"), p.path.clone());
                }
            }
            self.items.push((p.module, item));
        }
        Ok(())
    }
}

fn dir_has_contract_tokens(dir: &Path) -> bool {
    let mut stack = vec![dir.join("src")];
    while let Some(cur) = stack.pop() {
        if cur.is_symlink() {
            continue;
        }
        let Ok(entries) = std::fs::read_dir(&cur) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if entry.file_type().is_ok_and(|t| t.is_symlink()) {
                continue;
            }
            if path.is_dir() {
                if !matches!(
                    entry.file_name().to_str(),
                    Some("target" | ".git" | "node_modules")
                ) {
                    stack.push(path);
                }
            } else if path.extension().is_some_and(|e| e == "rs") {
                if let Ok(text) = std::fs::read_to_string(&path) {
                    if text.contains("requires")
                        || text.contains("ensures")
                        || text.contains("decreases")
                        || text.contains("antt_proof")
                    {
                        if let Ok(tokens) = crate::lexer::lex(&text) {
                            if tokens.windows(3).any(|w| {
                                w[0].is("#")
                                    && w[1].is("[")
                                    && matches!(
                                        w[2].text.as_str(),
                                        "requires" | "ensures" | "decreases" | "antt_proof"
                                    )
                            }) {
                                return true;
                            }
                        } else {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

/// A plain package without contracts needs no Cargo process. Defer path
/// dependencies, custom targets and workspace membership to Cargo itself.
/// Do not interpret arbitrary strings in a manifest as directories to scan.
fn has_any_contract_source(manifest: &Path) -> bool {
    let root = manifest
        .parent()
        .filter(|r| !r.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let Ok(toml) = std::fs::read_to_string(manifest) else {
        return true;
    };
    if toml.contains("path") || toml.contains("members") || toml.contains("workspace.") {
        return true;
    }
    dir_has_contract_tokens(root)
}

fn target_root(pkg_crate: &str, bin_crate: &str, is_bin: bool, has_lib: bool, bin_count: usize) -> String {
    if !is_bin || (!has_lib && bin_count == 1 && bin_crate == pkg_crate) {
        pkg_crate.to_owned()
    } else {
        format!("{pkg_crate}__bin_{bin_crate}")
    }
}

pub(crate) fn load(manifest: &Path, selection: &Selection) -> Result<Linked, String> {
    try_load(manifest, selection)?.ok_or_else(|| {
        format!(
            "{} contains no .dg models or contracted Rust functions",
            manifest.display()
        )
    })
}

pub(crate) fn try_load(manifest: &Path, selection: &Selection) -> Result<Option<Linked>, String> {
    if !has_any_contract_source(manifest) {
        return Ok(None);
    }
    let metadata = super::metadata::workspace_resolved(manifest, selection)?;
    let mut pkgs: Vec<&Json> = metadata.get("packages").array().iter().collect();
    pkgs.sort_by_key(|p| p.get("manifest_path").text());

    // In mixed Rust/model workspaces whose `.rs` files carry no contracts, skip
    // linking so ordinary Rust code (`println!`, `std::...`) is left alone.
    let any_rs_contract = pkgs.iter().any(|pkg| {
        Path::new(pkg.get("manifest_path").text())
            .parent()
            .is_some_and(dir_has_contract_tokens)
    });
    if !any_rs_contract {
        return Ok(None);
    }

    for pkg in &pkgs {
        if !pkg.get("source").is_null() {
            return Err("Cargo contracts require workspace path dependencies".into());
        }
    }

    let mut resolve_features: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut resolve_deps: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for node in metadata.get("resolve").get("nodes").array() {
        let id = node.get("id").text().to_owned();
        resolve_features.insert(id.clone(), node.get("features").strings());
        let mut active_deps = Vec::new();
        for d in node.get("deps").array() {
            let kinds = d.get("dep_kinds").array();
            let normal = kinds.is_empty()
                || kinds
                    .iter()
                    .any(|dk| dk.get("kind").is_null() && dk.get("target").is_null());
            if normal {
                active_deps.push((d.get("name").text().to_owned(), d.get("pkg").text().to_owned()));
            }
        }
        resolve_deps.insert(id, active_deps);
    }

    let mut sources = Sources::default();
    let mut lib_roots: BTreeMap<String, String> = BTreeMap::new();
    let mut pkg_id_by_dir: BTreeMap<PathBuf, String> = BTreeMap::new();
    let mut pending_aliases: Vec<(String, String, String)> = Vec::new();

    for pkg in &pkgs {
        let pkg_id = pkg.get("id").text().to_owned();
        let pkg_dir = Path::new(pkg.get("manifest_path").text())
            .parent()
            .ok_or("missing package directory")?
            .to_owned();
        pkg_id_by_dir.insert(pkg_dir, pkg_id.clone());
        let pkg_crate = pkg.get("name").text().replace('-', "_");
        let mut targets: Vec<&Json> = pkg.get("targets").array().iter().collect();
        targets.sort_by_key(|t| (t.get("name").text(), t.get("src_path").text()));
        let mut rs_targets = Vec::new();
        for t in targets {
            let src_path = Path::new(t.get("src_path").text());
            if src_path.extension().is_some_and(|e| e != "rs") {
                continue;
            }
            let kinds = t.get("kind").strings();
            if !kinds
                .iter()
                .any(|k| matches!(k.as_str(), "lib" | "bin" | "rlib"))
            {
                return Err("Cargo contracts require ordinary lib and bin targets without build scripts, tests or examples".into());
            }
            rs_targets.push((t, kinds));
        }
        let has_lib = rs_targets
            .iter()
            .any(|(_, ks)| ks.iter().any(|k| matches!(k.as_str(), "lib" | "rlib")));
        let bin_count = rs_targets
            .iter()
            .filter(|(_, ks)| ks.iter().any(|k| k == "bin"))
            .count();
        let cfg = host_cfg(resolve_features.get(&pkg_id).cloned().unwrap_or_default());

        for dep in pkg.get("dependencies").array() {
            if dep.get("path").str().is_none() {
                return Err("Cargo contracts require workspace path dependencies".into());
            }
            if !dep.get("kind").is_null() || !dep.get("target").is_null() {
                return Err(
                    "Cargo contracts require unconditional workspace path dependencies".into(),
                );
            }
        }

        let active_deps: BTreeMap<String, String> = resolve_deps
            .get(&pkg_id)
            .cloned()
            .unwrap_or_default()
            .into_iter()
            .collect();

        for (target, kinds) in rs_targets {
            let is_bin = kinds.iter().any(|k| k == "bin");
            let bin_crate = target.get("name").text().replace('-', "_");
            let root = target_root(&pkg_crate, &bin_crate, is_bin, has_lib, bin_count);
            if !is_bin {
                lib_roots.insert(pkg_id.clone(), root.clone());
            }
            let path = Path::new(target.get("src_path").text());
            sources.visit(
                &root,
                path,
                path.parent().ok_or("missing target directory")?,
                &cfg,
            )?;
            for (alias, dep_pkg_id) in &active_deps {
                pending_aliases.push((root.clone(), alias.clone(), dep_pkg_id.clone()));
            }
        }
    }

    for (root, alias, dep_pkg_id) in pending_aliases {
        let Some(target_root) = lib_roots.get(&dep_pkg_id) else {
            return Err(format!("{alias} is outside this workspace"));
        };
        if let Some(prev) = sources
            .aliases
            .insert((root.clone(), alias.clone()), target_root.clone())
        {
            if prev != *target_root {
                return Err(format!("ambiguous dependency name {alias}"));
            }
        }
    }

    sources.resolve_uses()?;
    sources.resolve_impls()?;

    let mut program = Program::default();
    for (module, mut item) in std::mem::take(&mut sources.items) {
        match item.keyword.as_str() {
            "fn" => {
                let name = item.name.clone().unwrap();
                let id = sources.fn_names[&format!("{module}::{name}")].clone();
                sources.resolve_fn_header_and_body(&module, &mut item.body)?;
                let no_type_params = BTreeSet::new();
                for expr in item
                    .contract
                    .requires
                    .iter_mut()
                    .chain(&mut item.contract.decreases)
                    .map(|c| &mut c.expr)
                    .chain(item.contract.ensures.iter_mut().map(|c| &mut c.expr))
                {
                    let len = expr.len();
                    sources.resolve_expr_range(&module, expr, 0, len, &no_type_params)?;
                }
                item.name = Some(id);
            }
            "struct" => {
                let name = item.name.clone().unwrap();
                let id = sources.type_names[&format!("{module}::{name}")].clone();
                if let Some(pos) = item.body.iter().position(|t| t.is(&name)) {
                    item.body[pos].text = id.clone();
                }
                sources.resolve_struct_fields(&module, &mut item.body)?;
                item.name = Some(id);
            }
            "trait" => {
                let name = item.name.clone().unwrap();
                let id = sources.trait_names[&format!("{module}::{name}")].clone();
                if let Some(pos) = item.body.iter().position(|t| t.is(&name)) {
                    item.body[pos].text = id.clone();
                }
                sources.resolve_block_methods(&module, &mut item.body)?;
                item.name = Some(id);
            }
            "impl" => {}
            _ => {}
        }
        program.rust_items.push(item);
    }
    if !has_contracts(&program) {
        return Ok(None);
    }
    let requires: BTreeSet<_> = program
        .contracted_fns()
        .filter(|f| !f.contract.requires.is_empty())
        .filter_map(|f| f.name.as_deref())
        .collect();
    for item in &program.rust_items {
        if item.keyword == "fn"
            && item.contract.is_empty()
            && item.body.iter().any(|t| requires.contains(t.text.as_str()))
        {
            return Err("add a contract to the caller to verify the callee's preconditions".into());
        }
    }
    Ok(Some(Linked {
        program,
        metadata,
        sources: sources.sources,
        hashes: sources.hashes,
        originals: sources.originals,
        local_names: sources.local_names,
        display_names: sources.display_names,
        files: sources.files,
    }))
}
