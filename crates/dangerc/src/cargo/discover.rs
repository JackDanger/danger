//! Discovering `.dg` modules and concurrency models inside Cargo packages.

use std::path::{Path, PathBuf};

use super::tokens;

pub(crate) fn module_name(name: &str) -> String {
    let name = name.trim().trim_start_matches("crate::").trim_start_matches("src/").trim_end_matches(".dg");
    match name {
        "<root>" | "crate" => String::new(),
        _ => name.replace('/', "::"),
    }
}

/// Every `.dg` module under `package_dir/src`, as `(module_path, file_path)` pairs.
/// `src/foo.dg` -> `"foo"`, `src/foo/mod.dg` -> `"foo"`, `src/a/b.dg` -> `"a::b"`,
/// `src/lib.dg` or `src/main.dg` -> `""`.
pub fn dg_modules(package_dir: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    let src = package_dir.join("src");
    if !src.is_dir() {
        return Ok(Vec::new());
    }
    let mut found = Vec::new();
    fn walk(src: &Path, dir: &Path, found: &mut Vec<(String, PathBuf)>) -> Result<(), String> {
        let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
            let path = entry.path();
            let kind = entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", path.display()))?;
            if kind.is_dir() {
                walk(src, &path, found)?;
            } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "dg") {
                let rel = path.strip_prefix(src).unwrap_or(&path);
                let mut parts: Vec<String> = rel
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().to_string())
                    .collect();
                if let Some(last) = parts.last_mut() {
                    if let Some(stem) = last.strip_suffix(".dg") {
                        *last = stem.to_string();
                    }
                }
                if parts.len() == 1 && matches!(parts[0].as_str(), "lib" | "main") {
                    parts.clear();
                } else if parts.last().is_some_and(|last| last == "mod") {
                    parts.pop();
                }
                found.push((parts.join("::"), path));
            }
        }
        Ok(())
    }
    walk(&src, &src, &mut found)?;
    found.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(found)
}

/// A .dg file can also be plain Rust (e.g. a port with shared sources).
/// Only top-level Danger declarations switch check/test into model mode.
pub fn model_modules(package_dir: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    discover_models(package_dir, false)
}

pub(super) fn discover_models(package_dir: &Path, first_only: bool) -> Result<Vec<(String, PathBuf)>, String> {
    let mut models = Vec::new();
    for (name, path) in dg_modules(package_dir)? {
        let text = std::fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        if is_model(&text).map_err(|e| format!("{}: {e}", path.display()))? {
            models.push((name, path));
            if first_only { return Ok(models) }
        }
    }
    Ok(models)
}

/// Whether the text of a .dg file declares something for a checker. It may say `≤` or `∧`, which Rust has not.
pub fn is_model(text: &str) -> Result<bool, String> {
    let tokens = tokens::Tokens::rattle(text)?;
    let mut i = 0;
    while i < tokens.len() {
        if matches!(tokens.kind(i), Some(tokens::Kind::Open(_))) {
            i = tokens.partner[i] + 1;
            continue;
        }
        if matches!(tokens.spelling(i), "proc" | "process" | "model" | "expect" | "invariant" | "property" | "spec" | "monitor")
            && matches!(tokens.kind(i + 1), Some(tokens::Kind::Ident | tokens::Kind::Open(b'{') | tokens::Kind::Punct(b'+')))
            && (i == 0 || !matches!(tokens.spelling(i - 1), "fn" | "mod" | "struct" | "enum" | "union" | "type" | "trait" | "impl" | "use"))
        {
            return Ok(true);
        }
        i += 1;
    }
    Ok(false)
}

/// Rewrites a crate root so `main()` calls `crate::<module>::__dg_model_main()` instead of its
/// normal entry point, keeping all sibling modules and `crate::` items intact.
pub(super) fn rewrite_main_for_model(text: &str, module: &str) -> String {
    if module.is_empty() {
        return text.to_string();
    }
    let mut out = text.to_string();
    if let Ok(tokens) = tokens::Tokens::lex(text) {
        let mut depth: usize = 0;
        let mut replace_span: Option<(usize, usize)> = None;
        for i in 0..tokens.len() {
            match tokens.kind(i) {
                Some(tokens::Kind::Open(_)) => depth += 1,
                Some(tokens::Kind::Close(_)) => depth = depth.saturating_sub(1),
                _ => {}
            }
            if depth == 0
                && tokens.is_ident(i, "fn")
                && tokens.is_ident(i + 1, "main")
                && tokens.kind(i + 2) == Some(tokens::Kind::Open(b'('))
            {
                let tok = &tokens.list[i + 1];
                replace_span = Some((tok.start, tok.end));
                break;
            }
        }
        if let Some((start, end)) = replace_span {
            out.replace_range(start..end, "__dg_orig_main");
        }
    }
    out.push_str(&format!("\n#[allow(dead_code)]\nfn main() {{\n    crate::{module}::__dg_model_main();\n}}\n"));
    out
}

/// Promotes private `mod <seg>;` declarations along a nested module path `a::b` to `pub(crate) mod`
/// inside the prepared copy so `crate::a::b::__dg_model_main()` is reachable from the crate root.
pub(super) fn promote_module_visibility(unit_dir: &Path, root_folder: &Path, module: &str) -> Result<(), String> {
    let segments: Vec<_> = module.split("::").filter(|s| !s.is_empty()).collect();
    let mut folder = unit_dir.join(root_folder);
    for window in segments.windows(2) {
        let parent = window[0];
        let child = window[1];
        for ext in ["rs", "rt", "dg"] {
            for file in [folder.join(format!("{parent}.{ext}")), folder.join(parent).join(format!("mod.{ext}"))] {
                if !file.is_file() {
                    continue;
                }
                let text = std::fs::read_to_string(&file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
                if let Some(updated) = expose_model_child(&text, child) {
                    std::fs::write(&file, updated).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
                }
            }
        }
        folder = folder.join(parent);
    }
    Ok(())
}

/// Change only the staged module declaration. A comment, string or macro
/// body can contain a second copy of the same text. Conditional declarations
/// at file scope all need to be reachable, regardless of the host's cfg.
pub(super) fn expose_model_child(text: &str, child: &str) -> Option<String> {
    use tokens::Kind;
    let tokens = tokens::Tokens::rattle(text).ok()?;
    let mut edits = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        if matches!(tokens.kind(i), Some(Kind::Open(_))) {
            i = tokens.partner[i] + 1;
            continue;
        }
        if tokens.is_ident(i, "mod") && tokens.is_ident(i + 1, child) && tokens.is_punct(i + 2, b';') {
            let start = tokens.list[i].start;
            if i > 0 && tokens.kind(i - 1) == Some(Kind::Close(b'(')) {
                let open = tokens.partner[i - 1];
                if open > 0 && tokens.is_ident(open - 1, "pub") {
                    if !tokens.is_ident(open + 1, "crate") {
                        edits.push((tokens.list[open].end..tokens.list[i - 1].start, "crate"));
                    }
                    i += 3;
                    continue;
                }
            }
            if i == 0 || !tokens.is_ident(i - 1, "pub") {
                edits.push((start..start, "pub(crate) "));
            }
        }
        i += 1;
    }
    if edits.is_empty() {
        return None;
    }
    let mut result = text.to_owned();
    for (span, replacement) in edits.into_iter().rev() {
        result.replace_range(span, replacement);
    }
    Some(result)
}

/// The manifest that a path names: a `Cargo.toml`, or a folder that has one.
pub fn manifest_of(path: &Path) -> Option<PathBuf> {
    if path.file_name().is_some_and(|name| name == "Cargo.toml") && path.is_file() {
        return Some(path.to_path_buf());
    }
    let inside = path.join("Cargo.toml");
    (path.is_dir() && inside.is_file()).then_some(inside)
}

#[test]
fn a_model_may_use_signs_that_rust_has_not() {
    assert_eq!(is_model("invariant Low { x ≤ 3 ∧ y ≠ 2 }"), Ok(true));
    assert_eq!(is_model("fn f() {}\nspec S { var x: u64 = 0; }"), Ok(true));
    assert_eq!(is_model("fn model() -> bool { 1 <= 2 }"), Ok(false));
}
