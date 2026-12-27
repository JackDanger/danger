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
    std::env::set_var(VAR, format!("{fd}:{}:{}", meta.dev(), meta.ino()));
}

#[cfg(not(unix))]
pub fn hold() {}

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
extern "C" {
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    fn _exit(status: i32) -> !;
}
