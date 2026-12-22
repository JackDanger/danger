// Modified by Anthropic, 2026-12-14

use crate::ffi::RefOsStr;
use crate::fmt::{self, Debug, Formatter};
use crate::fs::AsPath;
use crate::io::{self, Error, message};
use crate::net::socket::{AF_UNIX, RawAddress};
use crate::path::{RefPath, split_at_first};
use crate::write;

/// This counts the zero at the end.
const MAX_PATH_BYTES: usize = 108;

#[derive(Clone)]
pub struct SocketAddr {
    /// Linux's `sockaddr_un`, with no zero at the end of a path. An unnamed one may have no bytes at all.
    raw: RawAddress,
}

impl SocketAddr {
    #[partial]
    #[never_panics]
    pub fn from_pathname<P: AsPath>(path: P) -> io::Result<SocketAddr> {
        let name = path.as_ref().bytes();
        if split_at_first(name, 0).is_some() {
            return Err(Error::with_message(message!(InvalidInput, "paths must not contain interior null bytes")));
        }
        if name.len() >= MAX_PATH_BYTES {
            return Err(Error::with_message(message!(InvalidInput, "path must be shorter than SUN_LEN")));
        }
        let mut raw = RawAddress::new(AF_UNIX);
        raw.push(name);
        Ok(SocketAddr { raw })
    }

    pub fn is_unnamed(&self) -> bool {
        self.name().is_empty()
    }

    #[partial]
    #[never_panics]
    pub fn as_pathname(&self) -> Option<RefPath<'_>> {
        match self.name() {
            [] | [0, ..] => None,
            path => Some(RefPath::new(RefOsStr::from_bytes(path))),
        }
    }

    /// A path, or nothing for an unnamed socket. If it starts with a zero, it is an abstract name, which is no file's.
    fn name(&self) -> &[u8] {
        match self.raw.as_slice() {
            [_, _, name @ ..] => name,
            _ => &[],
        }
    }

    pub(super) fn encode(&self) -> &[u8] {
        match self.raw.as_slice() {
            [] => &[AF_UNIX, 0],
            bytes => bytes,
        }
    }
}

/// An abstract name is any bytes, and no file has it.
pub trait SocketAddrExt {
    fn from_abstract_name<N: AsRef<[u8]>>(name: N) -> io::Result<SocketAddr>;
    fn as_abstract_name(&self) -> Option<&[u8]>;
}

impl SocketAddrExt for SocketAddr {
    #[partial]
    #[never_panics]
    fn from_abstract_name<N: AsRef<[u8]>>(name: N) -> io::Result<SocketAddr> {
        let bytes = name.as_ref();
        if bytes.len() >= MAX_PATH_BYTES {
            let message = message!(InvalidInput, "abstract socket name must be shorter than SUN_LEN");
            return Err(Error::with_message(message));
        }
        let mut raw = RawAddress::new(AF_UNIX);
        raw.push(&[0]);
        raw.push(bytes);
        Ok(SocketAddr { raw })
    }

    fn as_abstract_name(&self) -> Option<&[u8]> {
        match self.name() {
            [0, name @ ..] => Some(name),
            _ => None,
        }
    }
}

/// Linux gives no bytes at all for a datagram's unnamed sender.
#[partial]
#[never_panics]
pub(super) fn decode(mut raw: RawAddress) -> io::Result<SocketAddr> {
    let bytes = raw.as_slice();
    match bytes {
        [AF_UNIX, 0, 1..=255, .., 0] => raw.truncate(bytes.len() - 1),
        [] | [AF_UNIX, 0, ..] => {}
        _ => {
            let message = message!(InvalidInput, "file descriptor did not correspond to a Unix socket");
            return Err(Error::with_message(message));
        }
    }
    Ok(SocketAddr { raw })
}

impl Debug for SocketAddr {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.name() {
            [] => f.write_str("(unnamed)"),
            [0, name @ ..] => write!(f, "{:?} (abstract)", RefOsStr::from_bytes(name)),
            path => write!(f, "{:?} (pathname)", RefOsStr::from_bytes(path)),
        }
    }
}
