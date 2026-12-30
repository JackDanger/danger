//! The sockets of the daemons, at paths of any length. An address holds about 100 bytes, and a project's
//! folder can be longer than that. Without its daemon each build is a whole one.

use std::io;
use std::os::fd::AsRawFd;
use std::os::unix::net::{SocketAddr, UnixListener, UnixStream};
use std::path::Path;

pub(super) fn connect(path: &Path) -> io::Result<UnixStream> {
    with_address(path, |path| UnixStream::connect(path))
}

pub(super) fn bind(path: &Path) -> io::Result<UnixListener> {
    with_address(path, |path| UnixListener::bind(path))
}

/// Whether a daemon can have its socket there.
pub(super) fn can_hold(path: &Path) -> bool {
    cfg!(target_os = "linux") || SocketAddr::from_pathname(path).is_ok()
}

/// Linux also leads to a file through its open folder, whose path is short.
fn with_address<T>(path: &Path, then: impl Fn(&Path) -> io::Result<T>) -> io::Result<T> {
    if !cfg!(target_os = "linux") || SocketAddr::from_pathname(path).is_ok() {
        return then(path);
    }
    let (Some(folder), Some(name)) = (path.parent(), path.file_name()) else { return then(path) };
    let folder = std::fs::File::open(folder)?;
    then(&Path::new("/proc/self/fd").join(folder.as_raw_fd().to_string()).join(name))
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::io::{Read, Write};

    #[test]
    fn a_long_path_holds_a_socket() {
        let root = std::env::temp_dir().join(format!("danger-socket-{}", std::process::id()));
        let folder = root.join("long".repeat(30)).join("er".repeat(40));
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join("it.sock");
        assert!(SocketAddr::from_pathname(&path).is_err() && can_hold(&path));
        assert!(connect(&path).is_err(), "there is none");
        let listener = bind(&path).unwrap();
        assert!(path.exists() && bind(&path).is_err());
        connect(&path).unwrap().write_all(b"hi").unwrap();
        let mut said = String::new();
        listener.accept().unwrap().0.read_to_string(&mut said).unwrap();
        assert_eq!(said, "hi");
        std::fs::remove_dir_all(root).unwrap();
    }
}
