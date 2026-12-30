//! Inlining of local `#[path = "..."] mod name;` declarations for Rattle compilation.

use std::path::Path;

use super::{Kind, Tokens};
use crate::cargo::files;

/// Rewrites eligible `?Sized` reference-wrapper `struct`/`enum` items (and any `impl Deref` for
/// them with `type Target = T`) in `text`.
/// Inline `#[path = "..."] [pub] mod name;` declarations that appear inside function bodies
/// (brace depth > 0) or inside nested `#[path = "dir"] mod ... { ... }` blocks (such as
/// `opentelemetry_proto`'s `#[path = "proto/tonic"] pub mod tonic { #[path = ""] pub mod ... }`).
fn has_path_attr(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i + 6 < bytes.len() {
        if bytes[i] == b'#' && bytes[i + 1] == b'[' {
            let mut j = i + 2;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if bytes[j..].starts_with(b"path") {
                return true;
            }
        }
        i += 1;
    }
    false
}

pub(in crate::cargo) fn inline_local_path_mods(text: String, folder: &Path) -> Result<String, String> {
    if !text.contains("mod ") || !has_path_attr(&text) {
        return Ok(text);
    }
    let tokens = Tokens::lex(&text)?;
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut dir_stack: Vec<std::path::PathBuf> = vec![folder.to_path_buf()];
    let mut pending_dir: Option<std::path::PathBuf> = None;
    let mut in_path_mod_depth: usize = 0;
    let mut i = 0;
    while i < tokens.len() {
        match tokens.kind(i) {
            Some(Kind::Open(b'{')) => {
                let next_dir = pending_dir.take().unwrap_or_else(|| {
                    dir_stack.last().cloned().unwrap_or_else(|| folder.to_path_buf())
                });
                dir_stack.push(next_dir);
                i += 1;
                continue;
            }
            Some(Kind::Close(b'}')) => {
                if dir_stack.len() > 1 {
                    dir_stack.pop();
                }
                if in_path_mod_depth > 0 && dir_stack.len() <= in_path_mod_depth {
                    in_path_mod_depth = 0;
                }
                i += 1;
                continue;
            }
            _ => {}
        }
        let depth = dir_stack.len().saturating_sub(1);
        if tokens.is_punct(i, b'#')
            && i + 5 < tokens.len()
            && tokens.kind(i + 1) == Some(Kind::Open(b'['))
        {
            let attr_close = tokens.partner[i + 1];
            if attr_close == i + 5
                && tokens.is_ident(i + 2, "path")
                && tokens.is_punct(i + 3, b'=')
                && tokens.kind(i + 4) == Some(Kind::Literal)
            {
                let lit = tokens.spelling(i + 4);
                if let Some(rel) = lit.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
                    // Skip any subsequent outer attributes (`#[doc = ...]`, `#[cfg(...)]`) and visibility.
                    let mut j = attr_close + 1;
                    while j < tokens.len() {
                        if j + 1 < tokens.len()
                            && tokens.is_punct(j, b'#')
                            && tokens.kind(j + 1) == Some(Kind::Open(b'['))
                        {
                            j = tokens.partner[j + 1] + 1;
                        } else if tokens.kind(j) == Some(Kind::OuterDoc) {
                            j += 1;
                        } else {
                            break;
                        }
                    }
                    let vis_start = j;
                    if j < tokens.len() && tokens.is_ident(j, "pub") {
                        j += 1;
                        if j < tokens.len() && tokens.kind(j) == Some(Kind::Open(b'(')) {
                            j = tokens.partner[j] + 1;
                        }
                    }
                    if j + 2 < tokens.len()
                        && tokens.is_ident(j, "mod")
                        && tokens.kind(j + 1) == Some(Kind::Ident)
                    {
                        let cur_dir = dir_stack.last().map(|p| p.as_path()).unwrap_or(folder);
                        if tokens.kind(j + 2) == Some(Kind::Open(b'{')) {
                            // Inline module with `#[path = "..."]`: strip attribute and push directory.
                            let next = if rel.is_empty() {
                                cur_dir.to_path_buf()
                            } else {
                                cur_dir.join(rel)
                            };
                            files::reads_another(&next);
                            if next.is_dir() {
                                edits.push((tokens.list[i].start, tokens.list[attr_close].end, String::new()));
                                pending_dir = Some(next);
                                if in_path_mod_depth == 0 {
                                    in_path_mod_depth = dir_stack.len();
                                }
                                i = attr_close + 1;
                                continue;
                            }
                        } else if tokens.is_punct(j + 2, b';') && (depth > 0 || in_path_mod_depth > 0) {
                            let target = cur_dir.join(rel);
                            files::reads_another(&target);
                            if let Ok(mut contents) = std::fs::read_to_string(&target) {
                                if let Some(target_dir) = target.parent() {
                                    contents = inline_sibling_mods(&contents, target_dir);
                                }
                                let name = tokens.spelling(j + 1);
                                let between = &text[tokens.list[attr_close].end..tokens.list[vis_start].start];
                                let vis = &text[tokens.list[vis_start].start..tokens.list[j].start];
                                edits.push((
                                    tokens.list[i].start,
                                    tokens.list[j + 2].end,
                                    format!("{between}{vis}mod {name} {{\n{contents}\n}}"),
                                ));
                                i = j + 3;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
    if edits.is_empty() {
        return Ok(text);
    }
    let mut out = String::with_capacity(text.len() + 256);
    let mut cursor = 0;
    for (start, end, replacement) in edits {
        if start < cursor {
            continue;
        }
        out.push_str(&text[cursor..start]);
        out.push_str(&replacement);
        cursor = end;
    }
    out.push_str(&text[cursor..]);
    Ok(out)
}

fn inline_sibling_mods(contents: &str, dir: &Path) -> String {
    let mut out = String::with_capacity(contents.len());
    for line in contents.lines() {
        let trimmed = line.trim();
        let rest = trimmed
            .strip_prefix("pub(crate) ")
            .or_else(|| trimmed.strip_prefix("pub(super) "))
            .or_else(|| trimmed.strip_prefix("pub "))
            .unwrap_or(trimmed);
        if let Some(name) = rest.strip_prefix("mod ").and_then(|s| s.strip_suffix(';')) {
            let name = name.trim();
            if !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                let candidate = dir.join(format!("{name}.rs"));
                files::reads_another(&candidate);
                if let Ok(sub) = std::fs::read_to_string(&candidate) {
                    let vis = &trimmed[..trimmed.len() - rest.len()];
                    out.push_str(vis);
                    out.push_str("mod ");
                    out.push_str(name);
                    out.push_str(" {\n");
                    out.push_str(&sub);
                    out.push_str("\n}\n");
                    continue;
                }
            }
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

