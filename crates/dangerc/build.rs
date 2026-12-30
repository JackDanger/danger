// Records the hash of the runtime crate this binary is built with, so that it never compiles a
// model against another one, and compiles the in-tree pure-Danger (.dg) Z3 solver modules.
include!("src/runtime_hash.rs");
include!("src/commit_files.rs");

use std::fs;
use std::path::Path;

fn main() {
    let manifest_dir = std::env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR");
    let manifest = Path::new(&manifest_dir);
    let dir = manifest.join("..").join("danger-rt");
    println!("cargo:rerun-if-changed={}", dir.join("Cargo.toml").display());
    watch_tree(&dir.join("src"));
    println!("cargo:rerun-if-changed={}", manifest.join("Cargo.toml").display());
    watch_tree(&manifest.join("src"));
    println!("cargo:rerun-if-changed={}", manifest.join("../../AGENTS.md").display());
    for extra in [
        "../../scripts/cargo-build.sh",
        "../../scripts/cargo-verdict.sh",
        "../../scripts/cargo-check.sh",
        "../../scripts/rattle-library.sh",
        "../../scripts/rattle-build.sh",
        "../../scripts/rattle-verdict.sh",
        "../../bench/agent/counter/counter.dg",
    ] {
        println!("cargo:rerun-if-changed={}", manifest.join(extra).display());
    }
    let hash = runtime_hash(&dir).expect("the runtime crate's sources can be read");
    let out_dir = std::env::var("OUT_DIR").expect("OUT_DIR");
    // A file, since `danger fast` compiles every crate again after a change of a variable.
    fs::write(Path::new(&out_dir).join("runtime_hash"), format!("{hash:016x}")).expect("write the runtime's hash");
    commit(manifest);

    let dg_dir = manifest.join("src/formal/control/solver/z3_dg");
    println!("cargo:rerun-if-changed={}", dg_dir.display());
    let out_dir = Path::new(&out_dir).join("z3_dg");
    fs::create_dir_all(&out_dir).expect("create OUT_DIR/z3_dg");
    if let Ok(entries) = fs::read_dir(&dg_dir) {
        let mut files: Vec<_> = entries
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("dg"))
            .collect();
        files.sort();
        for path in files {
            println!("cargo:rerun-if-changed={}", path.display());
            let src = fs::read_to_string(&path).expect("read .dg solver source");
            let rs = strip_dg_verification_items(&src);
            let stem = path.file_stem().and_then(|s| s.to_str()).expect("dg stem");
            fs::write(out_dir.join(format!("{stem}.rs")), rs).expect("write compiled .dg module");
        }
    }
}

fn watch_tree(dir: &Path) {
    println!("cargo:rerun-if-changed={}", dir.display());
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        if name.as_encoded_bytes().starts_with(b".") {
            continue;
        }
        let path = entry.path();
        if path.is_dir() {
            watch_tree(&path);
        } else {
            println!("cargo:rerun-if-changed={}", path.display());
        }
    }
}

/// Names the commit a checkout build comes from in `DANGER_COMMIT`, so that `danger --version` tells
/// a stale binary apart. Without git, or outside a checkout, it is left unset.
fn commit(manifest: &Path) {
    for file in commit_files(manifest) {
        println!("cargo:rerun-if-changed={}", file.display());
    }
    if let Some(short) = git(manifest, &["rev-parse", "--short=12", "HEAD"]) {
        println!("cargo:rustc-env=DANGER_COMMIT={short}");
    }
}

/// Lowers a pure-Danger (.dg) library file to Rust by stripping top-level Danger verification
/// items (`spec`, `invariant`, `lemma`, `transition`, `property`, `expect`, `accept`, `variant`,
/// `param`, `cover`, `coverage`, `fair`, `model`, `monitor`, `refines`) while preserving exact
/// line numbers (replacing stripped spans with newlines) so diagnostics map 1:1 back to `.dg`.
fn strip_dg_verification_items(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0;
    let mut brace_depth: usize = 0;

    while i < len {
        // Handle whitespace / newlines directly.
        if bytes[i].is_ascii_whitespace() {
            out.push(bytes[i] as char);
            i += 1;
            continue;
        }
        // Line comment.
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            let start = i;
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            out.push_str(&src[start..i]);
            continue;
        }
        // Block comment (nested).
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            let start = i;
            i = skip_block_comment(bytes, i);
            out.push_str(&src[start..i]);
            continue;
        }
        // String / char / raw string literal.
        if let Some(end) = try_skip_literal(bytes, i) {
            out.push_str(&src[i..end]);
            i = end;
            continue;
        }
        // Top-level Danger verification keyword check.
        if brace_depth == 0 && (bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
            let word_end = scan_ident_end(bytes, i);
            let word = &src[i..word_end];
            if is_dg_block_item(word) {
                let end = skip_dg_block_item(bytes, word_end);
                push_newlines_only(&src[i..end], &mut out);
                i = end;
                continue;
            }
            if is_dg_semi_item(word) {
                let end = skip_dg_semi_item(bytes, word_end);
                push_newlines_only(&src[i..end], &mut out);
                i = end;
                continue;
            }
            out.push_str(word);
            i = word_end;
            continue;
        }
        match bytes[i] {
            b'{' => brace_depth += 1,
            b'}' => brace_depth = brace_depth.saturating_sub(1),
            _ => {}
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn is_dg_block_item(w: &str) -> bool {
    matches!(w, "spec" | "coverage" | "model" | "monitor")
}

fn is_dg_semi_item(w: &str) -> bool {
    matches!(
        w,
        "variant"
            | "param"
            | "invariant"
            | "lemma"
            | "transition"
            | "property"
            | "expect"
            | "accept"
            | "cover"
            | "fair"
            | "refines"
    )
}

fn scan_ident_end(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    i
}

fn skip_block_comment(bytes: &[u8], mut i: usize) -> usize {
    let mut depth = 1usize;
    i += 2;
    while i < bytes.len() && depth > 0 {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            depth += 1;
            i += 2;
        } else if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    i
}

fn try_skip_literal(bytes: &[u8], i: usize) -> Option<usize> {
    let len = bytes.len();
    // Raw string: r"...", r#"..."#, br"...", br#"..."#
    let mut k = i;
    if k < len && bytes[k] == b'b' {
        k += 1;
    }
    if k < len && bytes[k] == b'r' && k + 1 < len && (bytes[k + 1] == b'"' || bytes[k + 1] == b'#') {
        k += 1;
        let mut hashes = 0usize;
        while k < len && bytes[k] == b'#' {
            hashes += 1;
            k += 1;
        }
        if k < len && bytes[k] == b'"' {
            k += 1;
            while k < len {
                if bytes[k] == b'"' {
                    let mut h = 0usize;
                    while h < hashes && k + 1 + h < len && bytes[k + 1 + h] == b'#' {
                        h += 1;
                    }
                    if h == hashes {
                        return Some(k + 1 + hashes);
                    }
                }
                k += 1;
            }
            return Some(len);
        }
    }
    // Byte string b"..." or normal string "..."
    let s = if bytes[i] == b'b' && i + 1 < len && bytes[i + 1] == b'"' {
        i + 2
    } else if bytes[i] == b'"' {
        i + 1
    } else {
        0
    };
    if s > 0 {
        let mut j = s;
        while j < len {
            if bytes[j] == b'\\' {
                j += 2;
            } else if bytes[j] == b'"' {
                return Some(j + 1);
            } else {
                j += 1;
            }
        }
        return Some(len);
    }
    // Byte char b'...' or char literal '...' (avoid lifetime `'a`!)
    let c = if bytes[i] == b'b' && i + 1 < len && bytes[i + 1] == b'\'' {
        i + 2
    } else if bytes[i] == b'\'' {
        i + 1
    } else {
        0
    };
    if c > 0 && c < len {
        if bytes[c] == b'\\' {
            let mut j = c + 2;
            while j < len && bytes[j] != b'\'' && bytes[j] != b'\n' {
                j += 1;
            }
            if j < len && bytes[j] == b'\'' {
                return Some(j + 1);
            }
        } else if c + 1 < len && bytes[c + 1] == b'\'' {
            return Some(c + 2);
        } else {
            // Multi-byte UTF-8 char literal
            let rest = std::str::from_utf8(&bytes[c..]).ok()?;
            let ch = rest.chars().next()?;
            let after = c + ch.len_utf8();
            if after < len && bytes[after] == b'\'' {
                return Some(after + 1);
            }
        }
    }
    None
}

fn skip_dg_block_item(bytes: &[u8], mut i: usize) -> usize {
    let len = bytes.len();
    let mut depth = 0usize;
    let mut entered = false;
    while i < len {
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i = skip_block_comment(bytes, i);
            continue;
        }
        if let Some(end) = try_skip_literal(bytes, i) {
            i = end;
            continue;
        }
        if bytes[i] == b'{' {
            depth += 1;
            entered = true;
        } else if bytes[i] == b'}' {
            depth = depth.saturating_sub(1);
            if entered && depth == 0 {
                return i + 1;
            }
        } else if !entered && bytes[i] == b';' {
            return i + 1;
        }
        i += 1;
    }
    len
}

fn skip_dg_semi_item(bytes: &[u8], mut i: usize) -> usize {
    let len = bytes.len();
    let mut depth = 0usize;
    while i < len {
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i = skip_block_comment(bytes, i);
            continue;
        }
        if let Some(end) = try_skip_literal(bytes, i) {
            i = end;
            continue;
        }
        match bytes[i] {
            b'{' | b'(' | b'[' => depth += 1,
            b'}' | b')' | b']' => depth = depth.saturating_sub(1),
            b';' if depth == 0 => return i + 1,
            _ => {}
        }
        i += 1;
    }
    len
}

fn push_newlines_only(slice: &str, out: &mut String) {
    for b in slice.bytes() {
        if b == b'\n' {
            out.push('\n');
        }
    }
}
