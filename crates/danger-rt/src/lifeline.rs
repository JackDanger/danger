//! A checker lives no longer than the `danger` that started it.
//!
//! `danger` opens a pipe when it starts and keeps its only write end, which is closed on exec, so
//! no child holds it. Its read end is inherited by every child, and [`VAR`] names it. A checker
//! follows it with a thread that blocks on a read: the read returns end-of-file when the write end
//! closes, which the kernel does however `danger` ends, by SIGKILL too. The checker then exits.
//! Nothing is polled, and a checker run by hand, without [`VAR`], is not affected.
//!
//! [`VAR`] holds `FD:DEV:INODE`. A checker follows the descriptor only if it is still that pipe, so
//! a program in between that closed it and opened something else at the same number is never
//! mistaken for the pipe.
//!
//! Z3 and the checker for Go know nothing of the pipe. For them `danger` starts a second copy of
//! itself, the guard, at the first call of [`watch`], and tells it through its standard input which
//! children run. That input ends with `danger` too, and the guard then kills those that are left. A
//! child is missed only if `danger` is killed in the microseconds between starting and naming it.
//!
//! On Windows `danger` puts itself into a job object that ends with its last handle, which only
//! `danger` has. All that it starts is in the job, so [`follow`] and [`watch`] have nothing to do.

use std::io;
use std::process::{Child, Command, ExitStatus, Output};

/// The environment variable that names the pipe.
pub const VAR: &str = "DANGER_LIFELINE";

/// The exit status of a checker whose `danger` is gone, as if a SIGTERM had stopped it.
#[cfg(unix)]
const ORPHANED: i32 = 128 + 15;

/// Opens the pipe and names it in this process's environment, for every child to inherit. Call it
/// once, from `danger`'s `main`, before any thread starts.
#[cfg(unix)]
pub fn hold() {
    use std::os::unix::fs::MetadataExt;
    use std::os::unix::io::{AsRawFd, IntoRawFd, OwnedFd};

    let Ok((reader, writer)) = std::io::pipe() else { return };
    let reader = std::fs::File::from(OwnedFd::from(reader));
    let fd = reader.as_raw_fd();
    let Ok(meta) = reader.metadata() else { return };
    // SAFETY: fcntl on a descriptor this process owns. F_GETFD = 1, F_SETFD = 2 and FD_CLOEXEC = 1
    // on Linux, macOS and the BSDs.
    let inherited = unsafe {
        let flags = fcntl(fd, 1);
        flags >= 0 && fcntl(fd, 2, flags & !1) == 0
    };
    if !inherited {
        return;
    }
    // Both ends stay open until this process ends.
    let _ = reader.into_raw_fd();
    let _ = writer.into_raw_fd();
    unsafe { std::env::set_var(VAR, format!("{fd}:{}:{}", meta.dev(), meta.ino())) };
    let _ = guard::HELD.set(());
}

#[cfg(windows)]
pub fn hold() {
    job::enter();
}

#[cfg(not(any(unix, windows)))]
pub fn hold() {}

/// Makes this process the guard if `danger` started it as one, and does not return then. Call it
/// first in `danger`'s `main`.
pub fn stand_guard() {
    #[cfg(unix)]
    if std::env::var_os(guard::VAR).is_some() {
        guard::stand();
    }
}

/// Has `child` killed when this process ends, until the value is dropped. Does nothing in a process
/// that never called [`hold`].
#[must_use]
pub fn watch(child: &Child) -> Watched {
    #[cfg(unix)]
    guard::tell('+', child.id());
    Watched(child.id())
}

pub struct Watched(u32);

impl Drop for Watched {
    fn drop(&mut self) {
        #[cfg(unix)]
        guard::tell('-', self.0);
        #[cfg(not(unix))]
        let _ = self.0;
    }
}

/// [`Command::status`] for a child that must end with this process.
pub fn status(command: &mut Command) -> io::Result<ExitStatus> {
    let mut child = command.spawn()?;
    let _watched = watch(&child);
    child.wait()
}

/// [`Command::output`] for a child that must end with this process.
pub fn output(command: &mut Command) -> io::Result<Output> {
    use std::process::Stdio;
    let child = command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let _watched = watch(&child);
    child.wait_with_output()
}

#[cfg(unix)]
mod guard {
    use std::io::{BufRead, Write};
    use std::process::{ChildStdin, Command, Stdio};
    use std::sync::{Mutex, OnceLock, PoisonError};

    pub const VAR: &str = "DANGER_GUARD";

    /// Set in a `danger` process alone, since only that program can stand guard.
    pub static HELD: OnceLock<()> = OnceLock::new();

    pub fn tell(sign: char, pid: u32) {
        static GUARD: OnceLock<Option<Mutex<ChildStdin>>> = OnceLock::new();
        if HELD.get().is_none() {
            return;
        }
        if let Some(input) = GUARD.get_or_init(start) {
            let mut input = input.lock().unwrap_or_else(PoisonError::into_inner);
            let _ = input.write_all(format!("{sign}{pid}\n").as_bytes());
        }
    }

    fn start() -> Option<Mutex<ChildStdin>> {
        let mut command = Command::new(std::env::current_exe().ok()?);
        command.env(VAR, "1").env_remove(super::VAR).current_dir("/");
        let mut child = command.stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::null()).spawn().ok()?;
        child.stdin.take().map(Mutex::new)
    }

    pub fn stand() -> ! {
        // SAFETY: SIG_IGN is 1 and SIGKILL is 9, and SIGHUP, SIGINT, SIGQUIT and SIGTERM have these
        // numbers, on every Unix. A Ctrl-C reaches the guard too, which must outlive `danger`.
        unsafe {
            [1, 2, 3, 15].into_iter().for_each(|number| {
                signal(number, 1);
            });
        }
        let mut watched: Vec<i32> = Vec::new();
        for line in std::io::stdin().lock().lines().map_while(Result::ok) {
            let Some(pid) = line.get(1..).and_then(|pid| pid.parse().ok()).filter(|&pid| pid > 1) else { continue };
            watched.retain(|&other| other != pid);
            if line.starts_with('+') {
                watched.push(pid);
            }
        }
        for pid in watched {
            // SAFETY: each is a child that `danger` had not seen the end of.
            unsafe { kill(pid, 9) };
        }
        std::process::exit(0)
    }

    unsafe extern "C" {
        fn signal(number: i32, handler: usize) -> usize;
        fn kill(pid: i32, number: i32) -> i32;
    }
}

#[cfg(windows)]
mod job {
    use std::ffi::c_void;

    /// `JOBOBJECT_EXTENDED_LIMIT_INFORMATION`.
    #[repr(C)]
    #[derive(Default)]
    struct Limits {
        process_time: i64,
        job_time: i64,
        flags: u32,
        least_memory: usize,
        most_memory: usize,
        processes: u32,
        affinity: usize,
        priority: u32,
        scheduling: u32,
        transfers: [u64; 6],
        process_memory: usize,
        job_memory: usize,
        peak_process_memory: usize,
        peak_job_memory: usize,
    }

    const KILL_ON_JOB_CLOSE: u32 = 0x2000;
    const EXTENDED_LIMITS: i32 = 9;

    pub fn enter() {
        let limits = Limits { flags: KILL_ON_JOB_CLOSE, ..Limits::default() };
        // SAFETY: the calls get a job that this process just made and a structure of the size they
        // are told. The handle is never closed, so it closes when this process ends.
        unsafe {
            let job = CreateJobObjectW(std::ptr::null(), std::ptr::null());
            if !job.is_null() && SetInformationJobObject(job, EXTENDED_LIMITS, (&raw const limits).cast(), size_of::<Limits>() as u32) != 0 {
                AssignProcessToJobObject(job, GetCurrentProcess());
            }
        }
    }

    #[link(name = "kernel32")]
    extern "system" {
        fn CreateJobObjectW(attributes: *const c_void, name: *const u16) -> *mut c_void;
        fn SetInformationJobObject(job: *mut c_void, class: i32, limits: *const c_void, size: u32) -> i32;
        fn AssignProcessToJobObject(job: *mut c_void, process: *mut c_void) -> i32;
        fn GetCurrentProcess() -> *mut c_void;
    }
}

/// Exits this process when the `danger` that started it ends. Does nothing without [`VAR`], or
/// when it names a descriptor that is no longer the pipe.
#[cfg(unix)]
pub fn follow() {
    use std::io::Read;
    use std::os::unix::fs::{FileTypeExt, MetadataExt};
    use std::os::unix::io::FromRawFd;

    static FOLLOWING: std::sync::Once = std::sync::Once::new();
    FOLLOWING.call_once(|| {
        let Some(named) = std::env::var(VAR).ok() else { return };
        let mut parts = named.split(':').map(str::parse::<u64>);
        let (Some(Ok(fd)), Some(Ok(dev)), Some(Ok(ino)), None) = (parts.next(), parts.next(), parts.next(), parts.next()) else { return };
        let Ok(fd) = i32::try_from(fd) else { return };
        // SAFETY: the descriptor is never closed, and is used only once it is shown to be the pipe.
        let pipe = std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(fd) });
        let Ok(meta) = pipe.metadata() else { return };
        if !meta.file_type().is_fifo() || meta.dev() != dev || meta.ino() != ino {
            return;
        }
        let spawned = std::thread::Builder::new().name("lifeline".into()).spawn(move || {
            let mut pipe = &*pipe;
            let mut buf = [0u8; 64];
            loop {
                match pipe.read(&mut buf) {
                    Ok(0) => break,
                    Ok(_) => {}
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                    Err(_) => return,
                }
            }
            // SAFETY: _exit ends the process at once. Spilled states are in files that were
            // unlinked when they were opened, so nothing is left behind.
            unsafe { _exit(ORPHANED) }
        });
        drop(spawned);
    });
}

#[cfg(not(unix))]
pub fn follow() {}

#[cfg(unix)]
unsafe extern "C" {
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    fn _exit(status: i32) -> !;
}
