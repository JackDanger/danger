//! Content-addressed unit caching for expanded Cargo compilation units.

use std::collections::{BTreeMap, HashMap};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use super::files::Linked;
use super::json::Json;
use super::metadata::Package;
use super::rewrite::Scope;
use super::{host, stage, Unit};

const UNIT_CACHE_VERSION: &str = "v13";
static CACHE_TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

pub(super) struct UnitHasher(u128);

impl UnitHasher {
    pub(super) fn new(seed: &str) -> Self {
        let mut hasher = Self(0x6c62_272e_07bb_0142_62b8_2175_6295_c58d);
        hasher.update_str(seed);
        hasher
    }

    fn update_raw(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u128::from(byte);
            self.0 = self.0.wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013b);
        }
    }

    fn update_bytes(&mut self, bytes: &[u8]) {
        self.update_raw(&(bytes.len() as u64).to_le_bytes());
        self.update_raw(bytes);
    }

    pub(super) fn update_str(&mut self, text: &str) {
        self.update_bytes(text.as_bytes());
    }

    fn copy(&self) -> Self {
        Self(self.0)
    }

    pub(super) fn finish(self) -> String {
        format!("{:032x}", self.0)
    }
}

fn hash_file(hasher: &mut UnitHasher, path: &Path) -> Result<(), String> {
    let mut file = std::fs::File::open(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let len = file.metadata().map_err(|e| format!("cannot inspect {}: {e}", path.display()))?.len();
    hasher.update_raw(&len.to_le_bytes());
    let mut buf = [0u8; 16384];
    loop {
        let read = file.read(&mut buf).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        if read == 0 {
            break;
        }
        hasher.update_raw(&buf[..read]);
    }
    Ok(())
}

pub(super) fn collect_dir_files(root: &Path, dir: &Path, skip_copy_excluded: bool, found: &mut Vec<(String, PathBuf)>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        let kind = entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        if kind.is_symlink() {
            continue;
        }
        let name = entry.file_name();
        if skip_copy_excluded && matches!(name.to_str(), Some("target" | ".git" | ".env" | "node_modules")) {
            continue;
        }
        let path = entry.path();
        if kind.is_dir() {
            if skip_copy_excluded && path.join("CACHEDIR.TAG").is_file() {
                continue;
            }
            collect_dir_files(root, &path, skip_copy_excluded, found)?;
        } else if kind.is_file() {
            let rel = path.strip_prefix(root).unwrap_or(&path).to_string_lossy().replace('\\', "/");
            found.push((rel, path));
        }
    }
    Ok(())
}

fn is_binary_build_artifact(rel: &str) -> bool {
    matches!(
        Path::new(rel).extension().and_then(|e| e.to_str()),
        Some("o" | "a" | "so" | "dylib" | "dll" | "lib" | "rlib" | "rmeta" | "d")
    )
}

fn hash_dir_tree(hasher: &mut UnitHasher, root: &Path, skip_copy_excluded: bool, fast_binary_stamps: bool) -> Result<(), String> {
    let mut files = Vec::new();
    collect_dir_files(root, root, skip_copy_excluded, &mut files)?;
    files.sort_by(|a, b| a.0.cmp(&b.0));
    hasher.update_raw(&(files.len() as u64).to_le_bytes());
    for (rel, path) in files {
        hasher.update_str(&rel);
        if fast_binary_stamps && is_binary_build_artifact(&rel) {
            let stamp = crate::daemon::FileStamp::of(&path)
                .map(crate::daemon::FileStamp::encode)
                .unwrap_or_else(|| "-".into());
            hasher.update_str(&stamp);
        } else {
            hash_file(hasher, &path)?;
        }
    }
    Ok(())
}

/// A digest of each file below a folder, or None if one can't be read.
pub(super) fn contents_of(folder: &Path) -> Option<String> {
    let mut hasher = UnitHasher::new("contents");
    hash_dir_tree(&mut hasher, folder, false, false).ok()?;
    Some(hasher.finish())
}

pub(super) fn is_immutable_package(package_id: &str) -> bool {
    !package_id.starts_with("path+")
        && !package_id.contains("(path+")
        && (package_id.starts_with("registry+")
            || package_id.starts_with("git+")
            || package_id.contains("(registry+")
            || package_id.contains("(git+"))
}

pub(super) fn link_or_copy_dir(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("cannot create {}: {e}", to.display()))?;
    let entries = std::fs::read_dir(from).map_err(|e| format!("cannot read {}: {e}", from.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", from.display()))?;
        let kind = entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        let src = entry.path();
        let dst = to.join(entry.file_name());
        if kind.is_dir() {
            link_or_copy_dir(&src, &dst)?;
        } else if kind.is_file() && std::fs::hard_link(&src, &dst).is_err() {
            std::fs::copy(&src, &dst).map_err(|e| format!("cannot copy {}: {e}", src.display()))?;
        }
    }
    Ok(())
}

pub(super) fn read_unit_cache_meta(cache_entry: &Path) -> Option<(usize, bool, Linked)> {
    if !cache_entry.join("unit").is_dir() {
        return None;
    }
    let text = std::fs::read_to_string(cache_entry.join(".meta")).ok()?;
    let mut lines = text.lines();
    let expansions = lines.next()?.strip_prefix("expansions=")?.parse().ok()?;
    let rewritten = lines.next()?.strip_prefix("rewritten=")?.parse().ok()?;
    let linked = Linked::from_json(&Json::parse(lines.next()?.strip_prefix("linked=")?).ok()?)?;
    Some((expansions, rewritten, linked))
}

pub(super) fn save_unit_cache(cache_root: &Path, cache_entry: &Path, unit_dir: &Path, expansions: usize, rewritten: bool, linked: &Linked) -> Result<(), String> {
    std::fs::create_dir_all(cache_root).map_err(|e| format!("cannot create {}: {e}", cache_root.display()))?;
    let unique = CACHE_TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp = cache_root.join(format!(".tmp-{}-{unique}", std::process::id()));
    if tmp.exists() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    let result = (|| -> Result<(), String> {
        link_or_copy_dir(unit_dir, &tmp.join("unit"))?;
        std::fs::write(tmp.join(".meta"), format!("expansions={expansions}\nrewritten={rewritten}\nlinked={}\n", linked.json()))
            .map_err(|e| format!("cannot write {}: {e}", tmp.join(".meta").display()))?;
        match std::fs::rename(&tmp, cache_entry) {
            Ok(()) => Ok(()),
            Err(_) if cache_entry.is_dir() => Ok(()),
            Err(e) => Err(format!("cannot publish {}: {e}", cache_entry.display())),
        }
    })();
    if tmp.exists() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    result
}


pub(super) struct UnitCacheInput<'a> {
    pub(super) unit: &'a Unit,
    pub(super) package: &'a Package,
    pub(super) relative: &'a Path,
    pub(super) scope: &'a Scope,
    pub(super) macros: &'a HashMap<String, host::MacroCrate>,
    pub(super) out_dir: Option<&'a Path>,
    pub(super) model_check: Option<&'a str>,
    /// The package's folder and Danger's own, for sources that may change.
    pub(super) staged_dir: Option<(&'a Path, &'a Path)>,
}

pub(super) fn unit_cache_key(
    input: &UnitCacheInput<'_>,
    expander_hashes: &mut HashMap<String, String>,
) -> Result<(String, String), String> {
    let unit = input.unit;
    let package = input.package;
    let relative = input.relative;
    let scope = input.scope;
    let macros = input.macros;
    let out_dir = input.out_dir;
    let model_check = input.model_check;
    let exe_stamp = crate::daemon::current_exe_stamp();
    let seed = host::digest(&[
        UNIT_CACHE_VERSION,
        exe_stamp,
        &unit.name,
        &package.id,
        &unit.target.edition,
        model_check.unwrap_or(""),
    ]);
    let mut hasher = UnitHasher::new(&seed);
    hasher.update_str(UNIT_CACHE_VERSION);
    hasher.update_str(exe_stamp);
    hasher.update_str(&unit.name);
    hasher.update_str(&package.id);
    hasher.update_str(&relative.to_string_lossy());
    hasher.update_str(&unit.target.edition);
    hasher.update_str(model_check.unwrap_or(""));

    hasher.update_raw(&[u8::from(scope.cfg.debug_assertions)]);
    hasher.update_str(&scope.cfg.target_arch);
    hasher.update_str(&scope.cfg.target_os);
    hasher.update_str(&scope.cfg.target_vendor);

    let mut features = scope.cfg.features.clone();
    features.sort();
    hasher.update_raw(&(features.len() as u64).to_le_bytes());
    for feature in &features {
        hasher.update_str(feature);
    }
    let mut cfg_options = scope.cfg.options.clone();
    cfg_options.sort();
    hasher.update_raw(&(cfg_options.len() as u64).to_le_bytes());
    for option in &cfg_options {
        hasher.update_str(option);
    }
    let mut valued = scope.cfg.valued.clone();
    valued.sort();
    hasher.update_raw(&(valued.len() as u64).to_le_bytes());
    for (k, v) in &valued {
        hasher.update_str(k);
        hasher.update_str(v);
    }

    let env: BTreeMap<&String, &String> = scope.env.iter().collect();
    hasher.update_raw(&(env.len() as u64).to_le_bytes());
    for (name, value) in env {
        hasher.update_str(name);
        hasher.update_str(value);
    }

    hasher.update_raw(&(scope.macro_use.len() as u64).to_le_bytes());
    for crate_name in &scope.macro_use {
        hasher.update_str(crate_name);
    }

    let mut reach: BTreeMap<&str, &[(usize, String)]> = BTreeMap::new();
    for (extern_name, reached) in &scope.reach {
        reach.insert(extern_name.as_str(), reached.as_slice());
    }
    let mut reached_macros: BTreeMap<&str, ()> = BTreeMap::new();
    hasher.update_raw(&(reach.len() as u64).to_le_bytes());
    for (extern_name, entries) in reach {
        hasher.update_str(extern_name);
        hasher.update_raw(&(entries.len() as u64).to_le_bytes());
        for (distance, macro_pkg) in entries {
            hasher.update_raw(&(*distance as u64).to_le_bytes());
            hasher.update_str(macro_pkg);
            reached_macros.insert(macro_pkg.as_str(), ());
        }
    }

    hasher.update_raw(&(reached_macros.len() as u64).to_le_bytes());
    for macro_pkg in reached_macros.keys() {
        hasher.update_str(macro_pkg);
        if let Some(found) = macros.get(*macro_pkg) {
            hasher.update_str("present");
            hasher.update_raw(&(found.definitions.len() as u64).to_le_bytes());
            for def in &found.definitions {
                hasher.update_str(def.kind.word());
                hasher.update_str(&def.name);
                hasher.update_str(&def.function);
                hasher.update_raw(&(def.helpers.len() as u64).to_le_bytes());
                for helper in &def.helpers {
                    hasher.update_str(helper);
                }
            }
            let expander_key = match expander_hashes.get(*macro_pkg) {
                Some(cached) => cached.clone(),
                None => {
                    let mut exp_hasher = UnitHasher::new("expander");
                    exp_hasher.update_str(&found.expander.to_string_lossy());
                    if found.expander.is_file() {
                        hash_file(&mut exp_hasher, &found.expander)?;
                    } else {
                        exp_hasher.update_str("missing");
                    }
                    let digest = exp_hasher.finish();
                    expander_hashes.insert((*macro_pkg).to_string(), digest.clone());
                    digest
                }
            };
            hasher.update_str(&expander_key);
        } else {
            hasher.update_str("absent");
        }
    }

    match out_dir {
        Some(dir) if dir.is_dir() => {
            hasher.update_str("out_dir");
            hash_dir_tree(&mut hasher, dir, true, true)?;
        }
        Some(_) => hasher.update_str("out_dir_missing"),
        None => hasher.update_str("no_out_dir"),
    }

    let seed = hasher.copy().finish();
    match input.staged_dir {
        // A procedural macro may read any file of the package. Otherwise only what is staged matters,
        // and a repository can hold thousands of files besides.
        Some((staged_dir, _)) if scope.definitions.values().any(|macros| !macros.is_empty()) => {
            hasher.update_str("package");
            hash_dir_tree(&mut hasher, staged_dir, true, false)?;
        }
        Some((staged_dir, work)) => {
            hasher.update_str("staged");
            for (place, path) in stage::files(staged_dir, &unit.target.root, work)? {
                hasher.update_str(&place.to_string_lossy());
                hash_file(&mut hasher, &path)?;
            }
        }
        None => {
            hasher.update_str("immutable");
            hasher.update_str(&package.dir.to_string_lossy());
        }
    }

    Ok((hasher.finish(), seed))
}

