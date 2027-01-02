//! Builds a checker in the time that `rustc` takes for the model alone.
//!
//! The runtime is compiled once, optimized, into a library that every checker links to. It holds an
//! explorer of its own, so that a [`Made::Draft`] is only the unoptimized model and a table that the
//! explorer calls it through. Nothing here is an error to
//! the user: whatever fails and has no line in the `.dg` file is built again with Cargo, which says
//! what is wrong.

use std::cell::RefCell;
use std::ffi::OsString;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use crate::cli::toolchain::sha256_bytes;

/// What rustc says of a library that another rustc built.
const OTHER_COMPILER: [&str; 4] = ["E0460", "E0463", "E0514", "E0786"];
/// How long a checker of older text is kept, for an edit that is taken back.
const KEPT: Duration = Duration::from_secs(600);

/// How long a command waits for the runtime that another one compiles, before it compiles its own.
const PATIENCE: Duration = Duration::from_secs(120);
/// How many bytes of checkers all target directories may share.
const SHARED: u64 = 1 << 30;

thread_local! {
    /// Set once nobody waits any longer for what this thread builds.
    static STOP: RefCell<Option<Arc<AtomicBool>>> = const { RefCell::new(None) };
}

/// Builds a checker, and gives up once `stop` is set.
pub(crate) fn until<T>(stop: &Arc<AtomicBool>, build: impl FnOnce() -> T) -> T {
    let before = STOP.replace(Some(Arc::clone(stop)));
    let built = build();
    STOP.set(before);
    built
}

/// Starts a program whose file this command may just have written. A process that another thread starts
/// at that moment holds the file open for a while, and until then the system says that it is busy.
pub(crate) fn started<T>(mut start: impl FnMut() -> std::io::Result<T>) -> std::io::Result<T> {
    for _ in 0..200 {
        match start() {
            Err(why) if why.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::sleep(std::time::Duration::from_millis(5)),
            done => return done,
        }
    }
    start()
}

/// Builds one checker at a time in this process. One that nobody waits for any more is not built.
pub(crate) fn in_turn<T>(build: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    static TURN: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let stop = STOP.with_borrow(Clone::clone);
    let _turn = loop {
        match TURN.try_lock() {
            Ok(turn) => break turn,
            Err(std::sync::TryLockError::Poisoned(turn)) => break turn.into_inner(),
            Err(std::sync::TryLockError::WouldBlock) if stop.as_ref().is_some_and(|stop| stop.load(Ordering::Relaxed)) => return Err("nobody waits for it".into()),
            Err(std::sync::TryLockError::WouldBlock) => std::thread::sleep(std::time::Duration::from_millis(1)),
        }
    };
    build()
}

/// What the compiler says, unless this build is to stop.
pub(crate) fn output(command: &mut Command) -> std::io::Result<Output> {
    let Some(stop) = STOP.with_borrow(Clone::clone) else { return command.output() };
    let stopped = || std::io::Error::new(std::io::ErrorKind::Interrupted, "nobody waits for it");
    if stop.load(Ordering::Relaxed) {
        return Err(stopped());
    }
    let mut child = command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let (mut out, mut err) = (child.stdout.take(), child.stderr.take());
    let all = |from: &mut dyn Read| {
        let mut all = Vec::new();
        from.read_to_end(&mut all).map(|_| all)
    };
    std::thread::scope(|scope| {
        let stdout = scope.spawn(move || out.as_mut().map_or_else(|| Ok(Vec::new()), |from| all(from)));
        let stderr = scope.spawn(move || err.as_mut().map_or_else(|| Ok(Vec::new()), |from| all(from)));
        let status = loop {
            if let Some(status) = child.try_wait()? {
                break status;
            }
            if stop.load(Ordering::Relaxed) {
                child.kill()?;
                child.wait()?;
                return Err(stopped());
            }
            std::thread::sleep(Duration::from_millis(1));
        };
        let text = |read: std::thread::ScopedJoinHandle<'_, std::io::Result<Vec<u8>>>| read.join().unwrap_or_else(|_| Ok(Vec::new()));
        Ok(Output { status, stdout: text(stdout)?, stderr: text(stderr)? })
    })
}

/// How well a checker is compiled. What it answers is the same.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Made {
    /// Unoptimized, with the explorer that the runtime holds.
    Draft,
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

    /// Whether [`Quick::build`] would find the checker of `text` and compile nothing.
    pub(crate) fn is_built(&self, text: &str) -> bool {
        let find = || {
            crate::native_cache::says_all(text).then_some(())?;
            let built_with = self.built_with(&Runtime::named(self.runtime, self.shared)?);
            let common = Common::of(self.shared).map(|kept| kept.checker(&self.key(&built_with, text)));
            Some(self.named(&built_with, text).is_file() || common.is_some_and(|c| c.is_file()))
        };
        find().unwrap_or(false)
    }

    /// Whether rustc takes the checker `text`: its types and its borrows are right. It generates no
    /// code, and it checks again only what changed since the last time. Text that it takes with a
    /// warning is not taken here, because only a build says the warning.
    pub(crate) fn is_sound(&self, text: &str) -> bool {
        let check = || {
            let runtime = Runtime::named(self.runtime, self.shared)?;
            let dir = self.target.join("typed");
            let known = dir.join(format!("{}-{}", self.name, self.key(&runtime.library.display().to_string(), text)));
            if crate::native_cache::says_all(text) && young(&known) {
                return Some(());
            }
            // What the compiler remembers of a program it finds by the name of its file, so that is always
            // the same, and one command at a time writes it.
            let kept = dir.join(format!("{}.{}", self.name, self.variants.join("+")));
            std::fs::create_dir_all(&kept).ok()?;
            let turn = std::fs::File::create(kept.join("turn")).ok()?;
            let own = Own::new(&dir)?;
            let alone = turn.try_lock().is_ok();
            let source = if alone { kept.join("checker.rs") } else { own.0.join("checker.rs") };
            std::fs::write(&source, text).ok()?;
            let mut rustc = self.rustc(&runtime.compiler, &runtime.types(self.runtime)?, &source);
            if alone {
                let mut incremental = OsString::from("incremental=");
                incremental.push(kept.join("known"));
                rustc.arg("-C").arg(incremental);
            }
            let said = output(rustc.args(["--emit=metadata", "-o"]).arg(own.0.join("checker"))).ok()?;
            if !said.status.success() || !said.stderr.is_empty() {
                return None;
            }
            self.forget_older(&dir);
            std::fs::write(&known, "").ok()
        };
        check().is_some()
    }

    /// What checkers of this build are keyed by: the runtime, and the backend where the
    /// optimized tier rides Rattle, so one backend's build never reuses the other's checker.
    fn built_with(&self, runtime: &Runtime) -> String {
        let rustc = runtime.library.display().to_string();
        if self.rattle_wanted() { format!("{rustc}+rattle-o3") } else { rustc }
    }

    /// Whether the optimized tier is asked to ride Rattle for this build.
    fn rattle_wanted(&self) -> bool {
        self.made == Made::Fast && std::env::var_os("DANGER_CHECKER_BACKEND").is_some_and(|how| how == "rattle")
    }

    fn checker(&self) -> Option<Built> {
        let text = std::fs::read_to_string(self.source).ok()?;
        let runtime = Runtime::named(self.runtime, self.shared)?;
        let dir = self.dir();
        let binary = self.named(&self.built_with(&runtime), &text);
        let whole = crate::native_cache::says_all(&text);
        if whole && young(&binary) {
            return Some(Built::Checker(binary, String::new()));
        }
        if let Some(said) = self.refused(&runtime) {
            return Some(Built::Refused(said));
        }
        let runtime = Runtime::of(self.runtime, self.shared)?;
        if let Some(kept) = Common::of(self.shared).filter(|_| whole) {
            return self.common(&kept, &runtime, &text, &dir, binary);
        }
        let own = Own::new(&dir)?;
        let made = own.0.join("checker");
        let said = match self.compile(&runtime, self.source, &made)? {
            Ok(said) => said,
            Err(said) => return Some(Built::Refused(said)),
        };
        self.forget_older(&dir);
        std::fs::rename(&made, &binary).ok()?;
        Some(Built::Checker(binary, said))
    }

    /// What rustc says of a program that it refuses, where the types of the runtime are known and its
    /// library is not compiled yet. That takes so much longer that a wrong program should not wait for it.
    fn refused(&self, runtime: &Runtime) -> Option<String> {
        let types = runtime.library.with_extension("rmeta");
        if runtime.library.is_file() || !types.is_file() {
            return None;
        }
        let own = Own::new(&self.dir())?;
        let said = output(self.rustc(&runtime.compiler, &types, self.source).args(["--emit=metadata", "-o"]).arg(own.0.join("checker"))).ok()?;
        let text = String::from_utf8_lossy(&said.stderr).into_owned();
        (!said.status.success() && !OTHER_COMPILER.iter().any(|code| text.contains(code))).then_some(text)
    }

    /// Compiles `source` into `made`. What the compiler said, as an error if it refused.
    fn compile(&self, runtime: &Runtime, source: &Path, made: &Path) -> Option<Result<String, String>> {
        if self.made == Made::Fast {
            // The optimized tier rides Rattle where a toolchain is; rustc builds it otherwise.
            if let Some(said) = self.rattle(source, made) {
                return said;
            }
        }
        let build = || output(self.rustc(&runtime.compiler, &runtime.library, source).arg("-C").arg("strip=debuginfo").arg("-o").arg(made)).ok();
        let mut output = build()?;
        let mut said = String::from_utf8_lossy(&output.stderr).into_owned();
        if !output.status.success() && OTHER_COMPILER.iter().any(|code| said.contains(code)) {
            runtime.compile(self.runtime)?;
            output = build()?;
            said = String::from_utf8_lossy(&output.stderr).into_owned();
        }
        Some(if output.status.success() { Ok(said) } else { Err(said) })
    }

    /// The checker that all target directories share, compiled if there is none, under the name
    /// `binary` in this one. It is compiled from a copy of its source beside it, because a program
    /// says where its source is when it panics, and that must not be some other project.
    fn common(&self, kept: &Common, runtime: &Runtime, text: &str, dir: &Path, binary: PathBuf) -> Option<Built> {
        let key = self.key(&self.built_with(runtime), text);
        let checker = kept.checker(&key);
        if !young(&checker) {
            let own = Own::new(&kept.0)?;
            let (copy, source, made) = (own.0.join("source"), kept.0.join(format!("{}.rs", &key[..32])), own.0.join("checker"));
            std::fs::write(&copy, text).and_then(|()| std::fs::rename(&copy, &source)).ok()?;
            match self.compile(runtime, &source, &made)? {
                Ok(said) if said.is_empty() => {}
                // The next target directory should hear it too.
                Ok(said) => {
                    std::fs::create_dir_all(dir).and_then(|()| std::fs::rename(&made, &binary).or_else(|_| std::fs::copy(&made, &binary).map(drop))).ok()?;
                    return Some(Built::Checker(binary, said));
                }
                Err(said) => return Some(Built::Refused(said)),
            }
            kept.make_room();
            std::fs::rename(&made, &checker).ok()?;
        }
        self.forget_older(dir);
        let linked = std::fs::create_dir_all(dir)
            .and_then(|()| {
                std::fs::hard_link(&checker, &binary).or_else(|_| {
                    let own = Own::new(dir).ok_or_else(|| std::io::Error::other("cannot stage shared checker copy"))?;
                    let tmp = own.0.join("checker");
                    std::fs::copy(&checker, &tmp)?;
                    std::fs::rename(&tmp, &binary)
                })
            })
            .is_ok()
            || binary.is_file();
        if !linked && !checker.is_file() {
            return None;
        }
        Some(Built::Checker(if linked { binary } else { checker }, String::new()))
    }

    /// The name says all that went into the file, so two commands never disagree about it.
    /// The checker `source` compiled by Rattle with -O3 against a Rattle-built runtime. None when
    /// there is no toolchain or it cannot take the source, so rustc builds what it builds; the
    /// message of a refusal is then rustc's, as it always was.
    fn rattle(&self, source: &Path, made: &Path) -> Option<Option<Result<String, String>>> {
        // The optimized tier rides Rattle when asked: its search is today slower than rustc's
        // build of the same explorer on this target, so it is on only where it is asked for.
        if !self.rattle_wanted() {
            return None;
        }
        let dbg = std::env::var_os("DANGER_DEBUG_QUICK").is_some();
        let tc = rattle_toolchain().or_else(|| {
            if dbg { eprintln!("quick::rattle: no toolchain"); }
            None
        })?;
        let rti = rattle_runtime(&tc, self.runtime, self.shared).or_else(|| {
            if dbg { eprintln!("quick::rattle: no rattle runtime"); }
            None
        })?;
        let target = crate::backend::Target::host();
        let (_key, stdlib_specs) = crate::daemon::ensure_stdlib_built(&tc, target, true, crate::cargo::panic::Panics::Abort).ok().or_else(|| {
            if dbg { eprintln!("quick::rattle: stdlib not built"); }
            None
        })?;
        let mut rattle = Command::new(&tc.rattle);
        rattle.arg("build").arg("--unproved").arg("-O3");
        if let Some(flag) = crate::daemon::rattle_target_flag(target) {
            rattle.arg("--target").arg(flag);
        }
        rattle.args(["--crate-name", "checker", "--edition", "checker/2021", "--output"])
            .arg(made)
            .args(["--library-crates", "core,os,access,heap,global,alloc,std", "--max-macro-steps", "67108864"]);
        for v in self.variants {
            rattle.arg("--feature").arg(format!("checker/{v}"));
        }
        rattle.args(stdlib_specs)
            .arg(format!("danger_rt={}", rti.display()))
            .arg(format!("checker={},danger_rt,core,std", source.display()));
        let said = output(&mut rattle).ok()?;
        if said.status.success() {
            Some(Some(Ok(String::from_utf8_lossy(&said.stderr).into_owned())))
        } else {
            None
        }
    }

    fn named(&self, built_with: &str, text: &str) -> PathBuf {
        self.dir().join(format!("{}-{}{}", self.name, &self.key(built_with, text)[..16], std::env::consts::EXE_SUFFIX))
    }

    fn key(&self, built_with: &str, text: &str) -> String {
        sha256_bytes(format!("{built_with}\n{:?}\n{}\n{text}", self.options(), self.variants.join("\n")).as_bytes())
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
            Made::Fast => &["-C", "opt-level=3"],
        }
    }

    /// The compiler's messages about `source`, as JSON.
    pub(crate) fn messages(&self, source: &Path) -> Option<Output> {
        let runtime = Runtime::named(self.runtime, self.shared)?;
        let own = Own::new(&self.dir())?;
        self.rustc(&runtime.compiler, &runtime.types(self.runtime)?, source).args(["--error-format=json", "--emit=metadata", "-o"]).arg(own.0.join("checker")).output().ok()
    }

    /// `compiler` on `source`, which uses the runtime in the file `library`.
    fn rustc(&self, compiler: &Path, library: &Path, source: &Path) -> Command {
        let mut rustc = Command::new(compiler);
        rustc.args(["--edition", "2021", "--crate-name", "checker", "-C", "overflow-checks=on", "-C", "debug-assertions=off"]).args(self.options());
        for v in self.variants {
            rustc.arg("--cfg").arg(format!("feature=\"{v}\""));
        }
        let mut runtime = OsString::from("danger_rt=");
        runtime.push(library);
        rustc.arg("--extern").arg(runtime).arg(source);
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

/// Whether this file is there. If so it is young again, so that nobody forgets it before it starts.
fn young(file: &Path) -> bool {
    std::fs::File::open(file).map(|f| f.set_modified(std::time::SystemTime::now())).is_ok()
}

/// Where the checkers are that several target directories share, each named by all that went into it.
struct Common(PathBuf);

impl Common {
    /// None unless the user named a place to share, since nobody else would find them.
    fn of(shared: &Path) -> Option<Common> {
        std::env::var_os("DANGER_SHARED_DIR").is_some_and(|d| !d.is_empty()).then(|| Common(shared.join("checkers")))
    }

    fn checker(&self, key: &str) -> PathBuf {
        self.0.join(format!("{}{}", &key[..32], std::env::consts::EXE_SUFFIX))
    }

    /// Forgets those that were not used for longest, once there are too many, but none that some
    /// command may be about to start.
    fn make_room(&self) {
        let mut all: Vec<(Duration, u64, PathBuf)> = std::fs::read_dir(&self.0)
            .into_iter()
            .flatten()
            .flatten()
            .filter_map(|file| {
                let data = file.metadata().ok().filter(std::fs::Metadata::is_file)?;
                Some((data.modified().ok()?.elapsed().unwrap_or_default(), data.len(), file.path()))
            })
            .collect();
        let mut bytes: u64 = all.iter().map(|(_, n, _)| n).sum();
        if bytes <= SHARED {
            return;
        }
        all.sort_unstable_by(|a, b| b.cmp(a));
        for (age, size, file) in all {
            if bytes <= SHARED / 4 * 3 || age <= KEPT {
                break;
            }
            let still = file.metadata().and_then(|m| m.modified()).is_ok_and(|t| t.elapsed().is_ok_and(|age| age > KEPT));
            if still && std::fs::remove_file(file).is_ok() {
                bytes -= size;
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
        let runtime = Runtime::named(source, shared)?;
        if !runtime.library.is_file() {
            // Several commands that start at once need one library, and it takes every core for long.
            let _turn = runtime.turn("turn");
            if !runtime.library.is_file() {
                runtime.compile(source)?;
            }
        }
        Some(runtime)
    }

    /// Where that library is, or would be.
    fn named(source: &Path, shared: &Path) -> Option<Runtime> {
        let compiler = crate::compiler::real(shared);
        let library = shared.join(format!("runtime-{}", known(source, &compiler)?)).join("libdanger_rt.rlib");
        Some(Runtime { library, compiler })
    }

    /// A file that tells rustc the types of the runtime, for a command that generates no code. It takes a
    /// fraction of the time that the library takes, and a model that is interpreted needs nothing else.
    fn types(&self, source: &Path) -> Option<PathBuf> {
        if self.library.is_file() {
            return Some(self.library.clone());
        }
        let types = self.library.with_extension("rmeta");
        if !types.is_file() {
            let _turn = self.turn("types-turn");
            if !types.is_file() {
                self.emit(source, &types, &["--emit=metadata"])?;
            }
        }
        Some(types)
    }

    /// Held by the command that compiles this runtime, in the file `name`. It is let go when that command
    /// ends, however it ends. None if there is no waiting for it.
    fn turn(&self, name: &str) -> Option<std::fs::File> {
        let dir = self.library.parent()?;
        std::fs::create_dir_all(dir).ok()?;
        let file = std::fs::File::create(dir.join(name)).ok()?;
        let until = Instant::now() + PATIENCE;
        while let Err(why) = file.try_lock() {
            let unwanted = STOP.with_borrow(|stop| stop.as_ref().is_some_and(|stop| stop.load(Ordering::Relaxed)));
            if unwanted || !matches!(why, std::fs::TryLockError::WouldBlock) || Instant::now() > until {
                return None;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        Some(file)
    }

    fn compile(&self, source: &Path) -> Option<()> {
        self.emit(source, &self.library, &["-C", "opt-level=3"])
    }

    /// Two commands may still do this at once, so each writes a file of its own and moves it into
    /// place whole.
    fn emit(&self, source: &Path, file: &Path, how: &[&str]) -> Option<()> {
        let manifest = std::fs::read_to_string(source.join("Cargo.toml")).ok()?;
        let needs = manifest.split("[dependencies]").nth(1).unwrap_or_default();
        if needs.lines().take_while(|l| !l.starts_with('[')).any(|l| !l.trim().is_empty()) {
            return None;
        }
        let own = Own::new(self.library.parent()?)?;
        let built = own.0.join(file.file_name()?);
        let mut rustc = Command::new(&self.compiler);
        rustc
            .args(["--edition", "2021", "--crate-name", "danger_rt", "--crate-type", "rlib", "--cap-lints", "allow"])
            .args(how)
            .args(["-C", "overflow-checks=off", "-C", "strip=debuginfo", "-o"])
            .arg(&built)
            .arg(source.join("src").join("lib.rs"));
        if !output(&mut rustc).is_ok_and(|o| o.status.success()) {
            return None;
        }
        std::fs::rename(&built, file).ok()
    }
}

/// Tells a compiler from another that took its place under the same name.
fn stamp(compiler: &Path) -> Option<String> {
    let file = if compiler.components().count() > 1 {
        compiler.to_owned()
    } else {
        std::env::split_paths(&std::env::var_os("PATH")?).map(|dir| dir.join(compiler)).find(|f| f.is_file())?
    };
    let about = file.canonicalize().ok()?.metadata().ok()?;
    let age = about.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?;
    Some(format!("{} {}", about.len(), age.as_nanos()))
}

/// [`key`], which reads all of the source once for this command.
fn known(runtime: &Path, compiler: &Path) -> Option<String> {
    static KNOWN: std::sync::Mutex<Vec<(PathBuf, PathBuf, String)>> = std::sync::Mutex::new(Vec::new());
    let mut all = KNOWN.lock().ok()?;
    if let Some((_, _, key)) = all.iter().find(|(r, c, _)| r == runtime && c == compiler) {
        return Some(key.clone());
    }
    let key = key(runtime, compiler)?;
    all.push((runtime.to_owned(), compiler.to_owned(), key.clone()));
    Some(key)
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
    add(stamp(compiler).unwrap_or_default().as_bytes());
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

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn a_program_starts_once_nobody_writes_its_file() {
        let path = std::env::temp_dir().join(format!("danger-busy-{}", std::process::id()));
        std::fs::write(&path, "#!/bin/sh\necho ready\n").unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        let open = std::fs::OpenOptions::new().append(true).open(&path).unwrap();
        let busy = Command::new(&path).output().unwrap_err();
        assert_eq!(busy.kind(), std::io::ErrorKind::ExecutableFileBusy);
        let closes = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(50));
            drop(open);
        });
        let output = started(|| Command::new(&path).output()).unwrap();
        closes.join().unwrap();
        assert_eq!(output.stdout, b"ready\n");
        std::fs::remove_file(&path).unwrap();
        let gone = started(|| Command::new(&path).output()).unwrap_err();
        assert_eq!(gone.kind(), std::io::ErrorKind::NotFound, "any other failure is said at once");
    }
}

/// A Rattle toolchain on this machine, as the environment names one or the checkout builds one.
fn rattle_toolchain() -> Option<crate::backend::LocalToolchain> {
    if let Some(tc) = crate::backend::BuildHost::choose().ok()?.local_toolchain() {
        return Some(tc);
    }
    let home = crate::home::Home::find().ok()?;
    let sources = home.root.join("rattle/rattle");
    let rattle = crate::backend::BuildHost::built_compiler(&sources)?;
    Some(crate::backend::LocalToolchain { rattle, sources, mir_cache: home.work.join("mir") })
}

/// The runtime as a Rattle library, built once for this source and compiler, beside the rustc one.
fn rattle_runtime(tc: &crate::backend::LocalToolchain, source: &Path, shared: &Path) -> Option<PathBuf> {
    let dir = shared.join(format!("runtime-rattle-{}", known(source, &tc.rattle)?));
    let rti = dir.join("danger_rt.rti");
    if rti.is_file() {
        return Some(rti);
    }
    let _turn = std::fs::File::create({
        std::fs::create_dir_all(&dir).ok()?;
        dir.join("turn")
    })
    .ok()?;
    if rti.is_file() {
        return Some(rti);
    }
    let (key, _) = crate::daemon::ensure_stdlib_built(tc, crate::backend::Target::host(), true, crate::cargo::panic::Panics::Abort).ok()?;
    let stdlib = tc.mir_cache.join("stdlib-built").join(key);
    let mut flags: Vec<std::ffi::OsString> = vec![
        "--library-crates".into(),
        crate::daemon::STDLIB_LIST.into(),
        "--crate-name".into(),
        "danger_rt".into(),
        "--edition".into(),
        "danger_rt/2021".into(),
    ];
    for name in ["core", "os", "access", "heap", "global", "alloc", "std"] {
        flags.push("--interface".into());
        flags.push(stdlib.join(format!("{name}.rti")).into_os_string());
        flags.push("--codegen-interface".into());
        flags.push(stdlib.join(format!("{name}.rtc")).into_os_string());
    }
    let own = Own::new(&dir)?;
    let (out_rti, out_rtb) = (own.0.join("danger_rt.rti"), own.0.join("danger_rt.rtb"));
    let lib = source.join("src").join("lib.rs");
    let mut interface = Command::new(&tc.rattle);
    interface
        .arg("interface")
        .args(&flags)
        .arg("--output")
        .arg(&out_rti)
        .arg("--codegen-output")
        .arg(own.0.join("danger_rt.rtc"))
        .arg(&lib);
    if !output(&mut interface).ok()?.status.success() {
        return None;
    }
    let mut bodies = Command::new(&tc.rattle);
    bodies.arg("bodies").args(&flags).arg("--output").arg(&out_rtb).arg(&lib);
    if !output(&mut bodies).ok()?.status.success() {
        return None;
    }
    std::fs::rename(&out_rti, &rti).ok()?;
    let _ = std::fs::rename(out_rti.with_extension("rtc"), dir.join("danger_rt.rtc"));
    let _ = std::fs::rename(&out_rtb, dir.join("danger_rt.rtb"));
    Some(rti)
}
