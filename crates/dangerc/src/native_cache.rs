//! Reuses the native program of a `.dg` file when nothing that goes into it changed: not the source,
//! the options or the compiler. The program itself is hashed too, so a changed or damaged one is
//! built again.

use std::collections::HashMap;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use crate::cli::toolchain::sha256_bytes;

/// What a source may name that is not in its text. Such a program is always built.
const OUTSIDE: [&str; 4] = ["include", "env!", "extern crate", "asm!"];
/// Attributes that name a file, as whole words, since `fastpath` names none.
const ATTRIBUTES: [&str; 2] = ["path", "link"];
const RACY_CLEAN_WINDOW: Duration = Duration::from_secs(2);

pub(crate) struct Stamp {
    file: PathBuf,
    key: String,
    output: PathBuf,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct FileMeta {
    len: u64,
    mtime_secs: i64,
    mtime_nanos: u32,
    #[cfg(unix)]
    ino: u64,
    #[cfg(unix)]
    ctime_secs: i64,
    #[cfg(unix)]
    ctime_nanos: i32,
}

impl FileMeta {
    fn of(path: &Path) -> Option<Self> {
        let meta = std::fs::metadata(path).ok()?;
        let (mtime_secs, mtime_nanos) = unix_time(meta.modified().ok()?);
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            Some(Self {
                len: meta.len(),
                mtime_secs,
                mtime_nanos,
                ino: meta.ino(),
                ctime_secs: meta.ctime(),
                ctime_nanos: meta.ctime_nsec() as i32,
            })
        }
        #[cfg(not(unix))]
        {
            Some(Self { len: meta.len(), mtime_secs, mtime_nanos })
        }
    }

    fn encode(self) -> String {
        #[cfg(unix)]
        {
            format!("{}:{}:{}:{}:{}:{}", self.len, self.mtime_secs, self.mtime_nanos, self.ino, self.ctime_secs, self.ctime_nanos)
        }
        #[cfg(not(unix))]
        {
            format!("{}:{}:{}", self.len, self.mtime_secs, self.mtime_nanos)
        }
    }

    fn older_than_racy_window(self) -> bool {
        let mtime = if self.mtime_secs >= 0 {
            UNIX_EPOCH.checked_add(Duration::new(self.mtime_secs as u64, self.mtime_nanos))
        } else {
            return false;
        };
        mtime
            .and_then(|t| SystemTime::now().duration_since(t).ok())
            .is_some_and(|age| age >= RACY_CLEAN_WINDOW)
    }
}

fn unix_time(t: SystemTime) -> (i64, u32) {
    match t.duration_since(UNIX_EPOCH) {
        Ok(d) => (d.as_secs() as i64, d.subsec_nanos()),
        Err(e) => {
            let d = e.duration();
            (-(d.as_secs() as i64), d.subsec_nanos())
        }
    }
}

fn resolve_program(program: &OsStr) -> Option<PathBuf> {
    let path = Path::new(program);
    if path.components().count() > 1 || path.is_absolute() {
        return std::fs::canonicalize(path).ok().or_else(|| path.is_file().then(|| path.to_owned()));
    }
    let search = std::env::var_os("PATH")?;
    for entry in std::env::split_paths(&search) {
        let candidate = entry.join(program);
        if candidate.is_file() {
            return std::fs::canonicalize(&candidate).ok().or(Some(candidate));
        }
        #[cfg(windows)]
        if path.extension().is_none() {
            let exe = entry.join(format!("{}.exe", program.to_string_lossy()));
            if exe.is_file() {
                return std::fs::canonicalize(&exe).ok().or(Some(exe));
            }
        }
    }
    None
}

fn compiler_version(program: &OsStr, dir: &Path) -> Option<Vec<u8>> {
    static MEM: OnceLock<Mutex<HashMap<String, Vec<u8>>>> = OnceLock::new();
    let exe = std::env::consts::EXE_SUFFIX;
    let cache_id = resolve_program(program).and_then(|resolved| {
        if resolved.parent().is_some_and(|p| p.join(format!("rustup{exe}")).is_file()) {
            return None;
        }
        let meta = FileMeta::of(&resolved)?;
        let mut raw = Vec::new();
        raw.extend_from_slice(resolved.as_os_str().as_encoded_bytes());
        raw.push(0);
        raw.extend_from_slice(meta.encode().as_bytes());
        Some(sha256_bytes(&raw)[..16].to_owned())
    });
    if let Some(id) = &cache_id {
        if let Some(hit) = MEM.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner()).get(id).cloned() {
            return Some(hit);
        }
        let file = dir.join(format!("rustc-vv-{id}"));
        if let Ok(bytes) = std::fs::read(&file) {
            if !bytes.is_empty() {
                MEM.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner()).insert(id.clone(), bytes.clone());
                return Some(bytes);
            }
        }
    }
    let stdout = Command::new(program).arg("-vV").output().ok().filter(|o| o.status.success())?.stdout;
    if let Some(id) = cache_id {
        let _ = std::fs::create_dir_all(dir);
        let file = dir.join(format!("rustc-vv-{id}"));
        let tmp = dir.join(format!(".rustc-vv-{id}.{}.tmp", std::process::id()));
        if std::fs::write(&tmp, &stdout).is_ok() {
            let _ = std::fs::rename(&tmp, &file);
        }
        MEM.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner()).insert(id, stdout.clone());
    }
    Some(stdout)
}

impl Stamp {
    /// None if the text does not say all that `command` reads.
    pub(crate) fn of(command: &Command, source: &Path, output: &Path, dir: &Path) -> Option<Stamp> {
        let text = std::fs::read_to_string(source).ok()?;
        if !says_all(&text) {
            return None;
        }
        let mut all = compiler_version(command.get_program(), dir)?;
        for arg in command.get_args() {
            all.extend(arg.as_encoded_bytes());
            all.push(0);
        }
        all.extend(text.as_bytes());
        let place = sha256_bytes(output.as_os_str().as_encoded_bytes());
        Some(Stamp { file: dir.join(format!("native-{}", &place[..16])), key: sha256_bytes(&all), output: output.to_owned() })
    }

    fn now(&self) -> Option<String> {
        let meta = FileMeta::of(&self.output)?;
        let digest = sha256_bytes(&std::fs::read(&self.output).ok()?);
        Some(format!("v2 {} {} {}\n", self.key, meta.encode(), digest))
    }

    pub(crate) fn is_current(&self) -> bool {
        let Ok(was) = std::fs::read_to_string(&self.file) else { return false };
        let mut parts = was.split_whitespace();
        let (Some("v2"), Some(stored_key), Some(stored_meta), Some(stored_digest), None) =
            (parts.next(), parts.next(), parts.next(), parts.next(), parts.next())
        else {
            return false;
        };
        if stored_key != self.key {
            return false;
        }
        let Some(meta) = FileMeta::of(&self.output) else { return false };
        if meta.encode() == stored_meta && meta.older_than_racy_window() {
            return true;
        }
        std::fs::read(&self.output)
            .ok()
            .is_some_and(|bytes| sha256_bytes(&bytes) == stored_digest)
    }

    /// Remembers what was just built. A stamp that cannot be written costs the next build its time.
    pub(crate) fn built(&self) {
        match self.now() {
            Some(now) => drop(std::fs::write(&self.file, now)),
            None => self.forget(),
        }
    }

    pub(crate) fn forget(&self) {
        let _ = std::fs::remove_file(&self.file);
    }
}

/// Whether nothing but its text goes into a Rust program.
pub(crate) fn says_all(text: &str) -> bool {
    let mut words = text.split(|c: char| !c.is_alphanumeric() && c != '_');
    !OUTSIDE.iter().any(|word| text.contains(word)) && !words.any(|w| ATTRIBUTES.contains(&w)) && !names_a_file(text)
}

/// Whether the text has a `mod NAME;`, whose items are in another file.
fn names_a_file(text: &str) -> bool {
    let words: Vec<&str> = text.split_whitespace().collect();
    words.windows(2).any(|w| w[0] == "mod" && w[1].contains(';')) || words.windows(3).any(|w| w[0] == "mod" && w[2].starts_with(';'))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_attribute_that_names_a_file_is_seen() {
        assert!(!says_all("# [path = \"x.rs\"] mod a {}") && !says_all("#[link(name = \"c\")]") && says_all("fn fastpath() { linked() }"));
    }

    #[test]
    fn a_module_in_another_file_is_seen() {
        assert!(names_a_file("mod a;") && names_a_file("pub mod a ;") && !names_a_file("mod a { fn f() {} }"));
    }

    #[test]
    fn a_changed_source_option_or_program_is_built_again() {
        let dir = std::env::temp_dir().join(format!("danger-native-cache-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (source, output) = (dir.join("a.rs"), dir.join("a.out"));
        std::fs::write(&source, "fn main() {}").unwrap();
        std::fs::write(&output, "program").unwrap();
        let real_rustc = crate::compiler::real(&dir);
        let stamp = |options: &[&str]| Stamp::of(Command::new(&real_rustc).args(options), &source, &output, &dir);
        assert!(!stamp(&["-O"]).unwrap().is_current());
        stamp(&["-O"]).unwrap().built();
        assert!(stamp(&["-O"]).unwrap().is_current() && !stamp(&[]).unwrap().is_current());
        std::fs::write(&output, "Program").unwrap();
        assert!(!stamp(&["-O"]).unwrap().is_current());
        std::fs::write(&output, "program").unwrap();
        std::fs::write(&source, "fn main() { }").unwrap();
        assert!(!stamp(&["-O"]).unwrap().is_current());
        std::fs::write(&source, "const A: &str = include_str!(\"a\"); fn main() {}").unwrap();
        assert!(stamp(&["-O"]).is_none());
        let cached_vv = std::fs::read_dir(&dir)
            .unwrap()
            .filter_map(|e| e.ok())
            .filter(|e| e.file_name().to_string_lossy().starts_with("rustc-vv-"))
            .count();
        assert_eq!(cached_vv, 1, "compiler -vV output should be cached in dir");
        for file in std::fs::read_dir(&dir).unwrap() {
            std::fs::remove_file(file.unwrap().path()).unwrap();
        }
        std::fs::remove_dir(&dir).unwrap();
    }
}
