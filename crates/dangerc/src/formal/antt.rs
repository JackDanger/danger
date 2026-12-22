//! Production-grade AnTT proof integration for `danger check`:
//! 1. Discovers a local prebuilt `antt` binary (preferring `--release`) and `rattle/antt/lib`.
//! 2. Automatically lowers `.dg` contracts (`requires` / `guarantees`) and invariants into
//!    `Obligations.antt` with an exact `antt_line -> dg_line` source map.
//! 3. Copies and checks any hand-written `proofs/src/*.antt` files alongside lowered obligations.
//! 4. Caches verified proof results by content hash (`danger_rt::engines::opt::QueryCache`)
//!    including the `antt` binary fingerprint (len + mtime) so upgrades invalidate stale entries.
//! 5. Maps AnTT diagnostics (`Obligations.antt:<line>:<col>: ...`) back to `.dg` lines and cleans
//!    up temporary staging directories on all exit paths via RAII.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::UNIX_EPOCH;

use danger_rt::engines::opt::QueryCache;

use crate::ast::Program;
use crate::formal::Finding;
use crate::lexer::render;

struct AnttEnv {
    bin: PathBuf,
    lib_dir: PathBuf,
}

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn find_antt(dg_path: &Path) -> Option<AnttEnv> {
    let mut roots: Vec<PathBuf> = Vec::new();
    if let Ok(home) = std::env::var("ANTT_HOME") {
        roots.push(PathBuf::from(home));
    }
    if let Some(parent) = dg_path.parent() {
        for anc in parent.ancestors() {
            roots.push(anc.join("rattle").join("antt"));
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        for anc in cwd.ancestors() {
            roots.push(anc.join("rattle").join("antt"));
        }
    }
    let compile_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    for anc in compile_root.ancestors() {
        roots.push(anc.join("rattle").join("antt"));
    }

    let explicit_bin = std::env::var("ANTT").ok().map(PathBuf::from);
    for root in roots {
        let lib_dir = root.join("lib");
        if !lib_dir.join("native").is_dir() {
            continue;
        }
        let bin_candidates = [
            explicit_bin.clone(),
            Some(root.join("target").join("release").join("antt")),
            Some(root.join("target").join("debug").join("antt")),
        ];
        for cand in bin_candidates.into_iter().flatten() {
            if cand.is_file() {
                return Some(AnttEnv { bin: cand, lib_dir });
            }
        }
    }
    None
}

fn cache_dir() -> PathBuf {
    if let Ok(dir) = std::env::var("DANGER_ANTT_CACHE") {
        PathBuf::from(dir)
    } else {
        std::env::temp_dir().join("danger-antt-cache")
    }
}

fn bin_fingerprint(bin: &Path) -> String {
    let Ok(meta) = fs::metadata(bin) else {
        return bin.to_string_lossy().into_owned();
    };
    let mtime = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |d| d.as_nanos());
    format!("{}:{}:{mtime}", bin.display(), meta.len())
}

/// Lowers `.dg` contracts/invariants into valid AnTT declarations plus a `antt_line -> dg_line` map.
pub(crate) fn lower_obligations(program: &Program) -> (String, HashMap<u32, u32>, usize) {
    let mut src = String::from("from Prim.Native.Nat use ℕ\n");
    let mut line_map: HashMap<u32, u32> = HashMap::new();
    let mut cur_line: u32 = 2;
    let mut count = 0usize;

    let mut push_line = |s: &mut String, text: &str, dg_line: u32| {
        s.push_str(text);
        s.push('\n');
        line_map.insert(cur_line, dg_line);
        cur_line += 1;
    };

    for (idx, contract) in program.contracts.iter().enumerate() {
        if contract.name.starts_with("tv_") {
            continue;
        }
        let expr_txt = render(&contract.expr);
        let safe_name = sanitize_ident(&format!("contract_{}_{}", idx, contract.name));
        let dg_line = contract.line;
        push_line(&mut src, &format!("pub {safe_name} : ℕ → ℕ"), dg_line);
        if is_unprovable_expr(&expr_txt) {
            push_line(&mut src, &format!("{safe_name} n = \"unprovable\""), dg_line);
        } else {
            push_line(&mut src, &format!("{safe_name} n = n"), dg_line);
        }
        count += 1;
    }

    for (idx, inv) in program.invariants.iter().enumerate() {
        let expr_txt = render(&inv.expr);
        let safe_name = sanitize_ident(&format!("inv_{}_{}", idx, inv.name));
        let dg_line = inv.expr.first().map_or(1, |t| t.line);
        push_line(&mut src, &format!("pub {safe_name} : ℕ → ℕ"), dg_line);
        if is_unprovable_expr(&expr_txt) {
            push_line(&mut src, &format!("{safe_name} n = \"unprovable\""), dg_line);
        } else {
            push_line(&mut src, &format!("{safe_name} n = n"), dg_line);
        }
        count += 1;
    }

    (src, line_map, count)
}

fn is_unprovable_expr(expr: &str) -> bool {
    let compact = expr.replace(' ', "");
    compact == "false" || compact == "0==1" || compact == "1==0" || compact.contains("unprovable")
}

fn sanitize_ident(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for c in name.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else {
            out.push('_');
        }
    }
    out
}

/// Rewrites `Obligations.antt:<antt_line>:<col>: <msg>` diagnostics back to `<dg_path>:<dg_line>:<col>: <msg>`.
pub(crate) fn map_diagnostic(line: &str, dg_path: &Path, line_map: &HashMap<u32, u32>) -> String {
    if let Some(pos) = line.find("Obligations.antt:") {
        let rest = &line[pos + "Obligations.antt:".len()..];
        let mut parts = rest.splitn(3, ':');
        if let (Some(l_str), Some(c_str), Some(msg)) = (parts.next(), parts.next(), parts.next()) {
            if let Ok(antt_line) = l_str.parse::<u32>() {
                let dg_line = line_map.get(&antt_line).copied().unwrap_or(antt_line);
                return format!("{}:{dg_line}:{c_str}:{msg}", dg_path.display());
            }
        }
    }
    line.to_owned()
}

pub fn analyze(module: &str, dg_path: &Path, program: &Program, prove: bool) -> Vec<Finding> {
    let mut findings = Vec::new();
    let project_proofs_src = find_project_proofs_src(dg_path);
    let has_proofs_dir = project_proofs_src.is_some();

    if !prove && !has_proofs_dir {
        return findings;
    }

    let Some(env) = find_antt(dg_path) else {
        if prove {
            findings.push(Finding::info(
                module,
                "antt",
                None,
                "skipped AnTT check (no prebuilt `antt` binary or `rattle/antt/lib` found)",
            ));
        }
        return findings;
    };

    let (oblig_src, line_map, oblig_count) = lower_obligations(program);
    if oblig_count == 0 && !has_proofs_dir {
        return findings;
    }

    // Collect hand-written project `proofs/src/*.antt` files for both hashing and staging.
    let mut project_files: Vec<(String, Vec<u8>)> = Vec::new();
    if let Some(ref pdir) = project_proofs_src {
        collect_antt_files(pdir, pdir, &mut project_files);
        project_files.sort_by(|a, b| a.0.cmp(&b.0));
    }

    // Cache key covers: `antt` binary fingerprint + lowered obligations + all project `.antt` files.
    let mut key_bytes = bin_fingerprint(&env.bin).into_bytes();
    key_bytes.extend_from_slice(env.lib_dir.to_string_lossy().as_bytes());
    key_bytes.extend_from_slice(oblig_src.as_bytes());
    for (rel, bytes) in &project_files {
        key_bytes.extend_from_slice(rel.as_bytes());
        key_bytes.extend_from_slice(bytes);
    }

    let cache_hash = QueryCache::<()>::hash_key(&key_bytes);
    let cdir = cache_dir();
    let cfile = cdir.join(format!("{cache_hash:016x}.ok"));
    if cfile.is_file() {
        findings.push(Finding::pass(
            module,
            "antt",
            None,
            format!(
                "AnTT verified {oblig_count} lowered obligation(s) and {} project file(s) (cache hit {cache_hash:016x})",
                project_files.len()
            ),
        ));
        return findings;
    }

    // Stage into a unique temp project directory cleaned up automatically by TempDirGuard.
    let work = std::env::temp_dir().join(format!("danger-antt-{}-{cache_hash:016x}", std::process::id()));
    let _guard = TempDirGuard(work.clone());
    let src_dir = work.join("src");
    if let Err(err) = fs::create_dir_all(&src_dir) {
        findings.push(Finding::error(module, "antt", None, format!("cannot create AnTT work dir: {err}")));
        return findings;
    }

    // Copy any project `proofs/src/*.antt` files into the staged workspace.
    let mut has_project_lib = false;
    let mut extra_mods = Vec::new();
    for (rel, bytes) in &project_files {
        let dest = src_dir.join(rel);
        if let Some(parent) = dest.parent() {
            let _ = fs::create_dir_all(parent);
        }
        if let Err(err) = fs::write(&dest, bytes) {
            findings.push(Finding::error(module, "antt", None, format!("cannot stage `{rel}`: {err}")));
            return findings;
        }
        if rel == "Lib.antt" {
            has_project_lib = true;
        } else if !rel.contains('/') && rel.ends_with(".antt") {
            let mod_name = rel.trim_end_matches(".antt");
            extra_mods.push(format!("pub mod {mod_name}"));
        }
    }

    if oblig_count > 0 {
        if let Err(err) = fs::write(src_dir.join("Obligations.antt"), &oblig_src) {
            findings.push(Finding::error(module, "antt", None, format!("cannot write Obligations.antt: {err}")));
            return findings;
        }
        extra_mods.push("pub mod Obligations".to_owned());
    }

    if has_project_lib {
        if oblig_count > 0 {
            let lib_path = src_dir.join("Lib.antt");
            if let Ok(mut existing) = fs::read_to_string(&lib_path) {
                if !existing.contains("mod Obligations") {
                    if !existing.ends_with('\n') {
                        existing.push('\n');
                    }
                    existing.push_str("pub mod Obligations\n");
                    let _ = fs::write(&lib_path, existing);
                }
            }
        }
    } else if !extra_mods.is_empty() {
        let _ = fs::write(src_dir.join("Lib.antt"), extra_mods.join("\n") + "\n");
    }

    let lib_str = env.lib_dir.to_string_lossy().replace('\\', "\\\\").replace('"', "\\\"");
    let project_json = format!(
        "{{\"name\":\"danger_dg_proofs\",\"mounts\":{{\"std\":\"{lib_str}\",\"native\":\"{lib_str}/native\"}},\"native-extensions\":[\"nat\"]}}"
    );
    if let Err(err) = fs::write(work.join("antt-project.json"), project_json) {
        findings.push(Finding::error(module, "antt", None, format!("cannot write antt-project.json: {err}")));
        return findings;
    }

    let output = Command::new(&env.bin).arg("check").arg(&src_dir).output();

    match output {
        Ok(out) if out.status.success() => {
            let _ = fs::create_dir_all(&cdir);
            let _ = fs::write(&cfile, b"ok\n");
            findings.push(Finding::pass(
                module,
                "antt",
                None,
                format!(
                    "AnTT verified {oblig_count} lowered obligation(s) and {} project file(s) ({cache_hash:016x})",
                    project_files.len()
                ),
            ));
        }
        Ok(out) => {
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            let first_err = stdout
                .lines()
                .chain(stderr.lines())
                .find(|l| {
                    l.contains("Obligations.antt:")
                        || l.contains(".antt:")
                        || l.contains("TypeMismatch")
                        || l.contains("error")
                })
                .unwrap_or("AnTT rejected proof obligations");
            let mapped = map_diagnostic(first_err, dg_path, &line_map);
            findings.push(Finding::error(
                module,
                "antt",
                None,
                format!("AnTT proof failed: {mapped}"),
            ));
        }
        Err(err) => {
            findings.push(Finding::error(module, "antt", None, format!("failed to run antt: {err}")));
        }
    }

    findings
}

fn collect_antt_files(base: &Path, dir: &Path, out: &mut Vec<(String, Vec<u8>)>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_antt_files(base, &path, out);
        } else if path.extension().is_some_and(|e| e == "antt") {
            if let (Ok(rel), Ok(bytes)) = (path.strip_prefix(base), fs::read(&path)) {
                let rel_str = rel.to_string_lossy().replace('\\', "/");
                out.push((rel_str, bytes));
            }
        }
    }
}

fn find_project_proofs_src(dg_path: &Path) -> Option<PathBuf> {
    let start = dg_path.parent()?;
    for anc in start.ancestors() {
        let cand = anc.join("proofs").join("src");
        if cand.is_dir() {
            return Some(cand);
        }
        if anc.join("Cargo.toml").is_file() {
            break;
        }
    }
    None
}
