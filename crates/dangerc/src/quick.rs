//! Builds a checker in the time that `rustc` takes for the model alone.
//!
//! The runtime is compiled once, optimized, into a library that every checker links to. It holds an
//! explorer of its own, so that a [`Made::Draft`] is only the unoptimized model and a table that the
//! explorer calls it through. Nothing here is an error to
//! the user: whatever fails and has no line in the `.dg` file is built again with Cargo, which says
//! what is wrong.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

use crate::cli::toolchain::sha256_bytes;

/// What rustc says of a library that another rustc built.
const OTHER_COMPILER: [&str; 4] = ["E0460", "E0463", "E0514", "E0786"];
/// How long a checker of older text is kept, for an edit that is taken back.
const KEPT: Duration = Duration::from_secs(600);

/// How long a command waits for the runtime that another one compiles, before it compiles its own.
const PATIENCE: Duration = Duration::from_secs(120);

/// How well a checker is compiled. What it answers is the same.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Made {
    /// Unoptimized, with the explorer that the runtime holds.
    Draft,
    /// Unoptimized, with an explorer of its own.
    Plain,
    /// Optimized, with an explorer of its own. Takes several times longer to build.
    Fast,
}

pub(crate) struct Quick<'a> {
    pub made: Made,
    /// Where the runtime library is kept.
    pub shared: &'a Path,
    /// The runtime crate.
    pub runtime: &'a Path,
    /// Where checkers are built.
    pub target: &'a Path,
    /// The generated checker.
    pub source: &'a Path,
    /// Names the program and nothing else.
    pub name: &'a str,
    pub variants: &'a [String],
}

pub(crate) enum Built {
    /// The checker, and what the compiler said about it.
    Checker(PathBuf, String),
    /// What the compiler said of a program that it refused.
    Refused(String),
    /// Only Cargo can tell what is wrong.
    Unknown,
}

/// The runtime, compiled, and the compiler that reads it.
struct Runtime {
    library: PathBuf,
    compiler: PathBuf,
}

impl Quick<'_> {
    pub(crate) fn build(&self) -> Built {
        self.checker().unwrap_or(Built::Unknown)
    }

    fn checker(&self) -> Option<Built> {
        let text = std::fs::read_to_string(self.source).ok()?;
        let runtime = Runtime::of(self.runtime, self.shared)?;
        let dir = self.dir();
        let binary = self.named(&runtime.library.display().to_string(), &text);
        let whole = crate::native_cache::says_all(&text);
        if whole && binary.is_file() {
            // Young again, so that nobody forgets it before it starts.
            let _ = std::fs::File::open(&binary).and_then(|f| f.set_modified(std::time::SystemTime::now()));
            return Some(Built::Checker(binary, String::new()));
        }
        let own = Own::new(&dir)?;
        let made = own.0.join("checker");
        let build = |runtime: &Runtime| self.rustc(runtime, self.source).arg("-C").arg("strip=debuginfo").arg("-o").arg(&made).output().ok();
        let mut output = build(&runtime)?;
        let mut said = String::from_utf8_lossy(&output.stderr).into_owned();
        if !output.status.success() && OTHER_COMPILER.iter().any(|code| said.contains(code)) {
            runtime.compile(self.runtime)?;
            output = build(&runtime)?;
            said = String::from_utf8_lossy(&output.stderr).into_owned();
        }
        if !output.status.success() {
            return Some(Built::Refused(said));
        }
        self.forget_older(&dir);
        std::fs::rename(&made, &binary).ok()?;
        Some(Built::Checker(binary, said))
    }

    /// The name says all that went into the file, so two commands never disagree about it.
    fn named(&self, built_with: &str, text: &str) -> PathBuf {
        let key = sha256_bytes(format!("{built_with}\n{:?}\n{}\n{text}", self.options(), self.variants.join("\n")).as_bytes());
        self.dir().join(format!("{}-{}{}", self.name, &key[..16], std::env::consts::EXE_SUFFIX))
    }

    /// Keeps what Cargo built under such a name, since Cargo has one for all variants.
    pub(crate) fn keep(&self, built: &Path) -> Option<PathBuf> {
        let kept = self.named(&sha256_bytes(&std::fs::read(built).ok()?), "");
        std::fs::create_dir_all(self.dir()).ok()?;
        self.forget_older(&self.dir());
        let own = Own::new(&self.dir())?;
        let copy = own.0.join("checker");
        std::fs::copy(built, &copy).ok()?;
        std::fs::rename(&copy, &kept).ok()?;
        Some(kept)
    }

    fn dir(&self) -> PathBuf {
        self.target.join(if self.made == Made::Fast { "fast" } else { "quick" })
    }

    fn options(&self) -> &'static [&'static str] {
        match self.made {
            Made::Draft => &["--cfg", "danger_quick"],
            Made::Plain => &[],
            Made::Fast => &["-C", "opt-level=3"],
        }
    }

    /// The compiler's messages about `source`, as JSON.
    pub(crate) fn messages(&self, source: &Path) -> Option<Output> {
        let runtime = Runtime::of(self.runtime, self.shared)?;
        let own = Own::new(&self.dir())?;
        self.rustc(&runtime, source).args(["--error-format=json", "--emit=metadata", "-o"]).arg(own.0.join("checker")).output().ok()
    }

    fn rustc(&self, runtime: &Runtime, source: &Path) -> Command {
        let mut rustc = Command::new(&runtime.compiler);
        rustc.args(["--edition", "2021", "--crate-name", "checker", "-C", "overflow-checks=on", "-C", "debug-assertions=off"]).args(self.options());
        for v in self.variants {
            rustc.arg("--cfg").arg(format!("feature=\"{v}\""));
        }
        let mut library = OsString::from("danger_rt=");
        library.push(&runtime.library);
        rustc.arg("--extern").arg(library).arg(source);
        rustc
    }

    fn forget_older(&self, dir: &Path) {
        let old = |file: &std::fs::DirEntry| file.metadata().and_then(|m| m.modified()).is_ok_and(|t| t.elapsed().is_ok_and(|age| age > KEPT));
        for file in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let name = file.file_name();
            if name.to_string_lossy().strip_prefix(self.name).is_some_and(|rest| rest.starts_with('-')) && old(&file) {
                let _ = std::fs::remove_file(file.path());
            }
        }
    }
}

/// A directory for the files that one build writes before they are whole.
struct Own(PathBuf);

impl Own {
    fn new(dir: &Path) -> Option<Own> {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let next = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let own = dir.join(format!("own-{}-{next}", std::process::id()));
        std::fs::create_dir_all(&own).ok()?;
        Some(Own(own))
    }
}

impl Drop for Own {
    fn drop(&mut self) {
        for file in std::fs::read_dir(&self.0).into_iter().flatten().flatten() {
            let _ = std::fs::remove_file(file.path());
        }
        let _ = std::fs::remove_dir(&self.0);
    }
}

impl Runtime {
    /// The library of this source and this choice of compiler, built if there is none.
    fn of(source: &Path, shared: &Path) -> Option<Runtime> {
        let compiler = crate::compiler::real(shared);
        let library = shared.join(format!("runtime-{}", key(source, &compiler)?)).join("libdanger_rt.rlib");
        let runtime = Runtime { library, compiler };
        if !runtime.library.is_file() {
            // Several commands that start at once need one library, and it takes every core for long.
            let _turn = runtime.turn();
            if !runtime.library.is_file() {
                runtime.compile(source)?;
            }
        }
        Some(runtime)
    }

    /// Held by the command that compiles this runtime. It is let go when that command ends, however
    /// it ends. None if there is no waiting for it.
    fn turn(&self) -> Option<std::fs::File> {
        let dir = self.library.parent()?;
        std::fs::create_dir_all(dir).ok()?;
        let file = std::fs::File::create(dir.join("turn")).ok()?;
        let until = Instant::now() + PATIENCE;
        while let Err(why) = file.try_lock() {
            if !matches!(why, std::fs::TryLockError::WouldBlock) || Instant::now() > until {
                return None;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        Some(file)
    }

    /// Two commands may still do this at once, so each writes a file of its own and moves it into
    /// place whole.
    fn compile(&self, source: &Path) -> Option<()> {
        let manifest = std::fs::read_to_string(source.join("Cargo.toml")).ok()?;
        let needs = manifest.split("[dependencies]").nth(1).unwrap_or_default();
        if needs.lines().take_while(|l| !l.starts_with('[')).any(|l| !l.trim().is_empty()) {
            return None;
        }
        let own = Own::new(self.library.parent()?)?;
        let built = own.0.join("libdanger_rt.rlib");
        let output = Command::new(&self.compiler)
            .args(["--edition", "2021", "--crate-name", "danger_rt", "--crate-type", "rlib", "--cap-lints", "allow"])
            .args(["-C", "opt-level=3", "-C", "overflow-checks=off", "-C", "strip=debuginfo", "-o"])
            .arg(&built)
            .arg(source.join("src").join("lib.rs"))
            .output();
        if !output.is_ok_and(|o| o.status.success()) {
            return None;
        }
        std::fs::rename(&built, &self.library).ok()
    }
}

/// Names the runtime's source and its compiler.
fn key(runtime: &Path, compiler: &Path) -> Option<String> {
    let mut files = vec![runtime.join("Cargo.toml")];
    let mut dirs = vec![runtime.join("src")];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(&dir).ok()? {
            let path = entry.ok()?.path();
            if path.is_dir() { dirs.push(path) } else { files.push(path) }
        }
    }
    files.sort();
    let mut all = Vec::new();
    let mut add = |bytes: &[u8]| {
        all.extend((bytes.len() as u64).to_le_bytes());
        all.extend(bytes);
    };
    for file in &files {
        add(file.strip_prefix(runtime).ok()?.as_os_str().as_encoded_bytes());
        add(&std::fs::read(file).ok()?);
    }
    add(compiler.as_os_str().as_encoded_bytes());
    Some(sha256_bytes(&all)[..16].to_owned())
}

/// Builds these checkers side by side.
pub(crate) fn all(quick: &[Quick<'_>]) -> Vec<Built> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done: Vec<std::sync::OnceLock<Built>> = quick.iter().map(|_| std::sync::OnceLock::new()).collect();
    let work = || {
        while let Some((k, one)) = Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).and_then(|k| Some((k, quick.get(k)?))) {
            let _ = done[k].set(one.build());
        }
    };
    let workers = std::thread::available_parallelism().map_or(2, |n| n.get().div_ceil(2)).min(quick.len());
    // Otherwise each worker would build the runtime.
    if let Some(first) = quick.first() {
        let _ = Runtime::of(first.runtime, first.shared);
    }
    std::thread::scope(|scope| (0..workers).for_each(|_| drop(scope.spawn(work))));
    done.into_iter().map(|d| d.into_inner().unwrap_or(Built::Unknown)).collect()
}
