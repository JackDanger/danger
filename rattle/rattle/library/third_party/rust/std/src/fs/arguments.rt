// Modified by Anthropic, 2026-12-14

//! What can be passed as a path, or as a file's contents.

use crate::borrow::Cow;
use crate::ffi::{OsString, RefOsStr};
use crate::path::{Component, CowPath, PathBuf, RefPath};
use crate::string::String;
use crate::vec::Vec;

/// What can be passed as a path.
pub trait AsPath {
    ghost text: { Self → List ℕ };

    fn to_path(&self) -> Vec<u8>
        ensures { result ≡ text self.now }
    {
        copied(self.as_ref().bytes)
    }

    fn as_ref(&self) -> RefPath<'_>
        ensures { result.bytes.now ≡ text self.now };
}

impl AsPath for &str {
    ghost text = { λ path. path.now };

    fn to_path(&self) -> Vec<u8> {
        copied((*self).as_bytes())
    }

    fn as_ref(&self) -> RefPath<'_> {
        RefPath::of((*self).as_bytes())
    }
}

impl AsPath for String {
    ghost text = { λ path. path };

    fn to_path(&self) -> Vec<u8> {
        self.as_str().to_path()
    }

    fn as_ref(&self) -> RefPath<'_> {
        RefPath::of(self.as_str().as_bytes())
    }
}

impl<P: AsPath> AsPath for &P {
    ghost text = { λ path. P-AsPath.text path.now };

    fn to_path(&self) -> Vec<u8> {
        P::to_path(*self)
    }

    fn as_ref(&self) -> RefPath<'_> {
        P::as_ref(*self)
    }
}

impl AsPath for RefPath<'_> {
    ghost text = { λ path. path.bytes.now };

    fn to_path(&self) -> Vec<u8> {
        copied(self.bytes)
    }

    fn as_ref(&self) -> RefPath<'_> {
        RefPath::of(self.bytes)
    }
}

impl AsPath for PathBuf {
    ghost text = { λ path. path.bytes };

    fn to_path(&self) -> Vec<u8> {
        copied(self.bytes.as_slice())
    }

    fn as_ref(&self) -> RefPath<'_> {
        RefPath::of(self.bytes.as_slice())
    }
}

impl AsPath for RefOsStr<'_> {
    ghost text = { λ path. path.bytes.now };

    fn to_path(&self) -> Vec<u8> {
        copied(self.bytes)
    }

    fn as_ref(&self) -> RefPath<'_> {
        RefPath::of(self.bytes)
    }
}

impl AsPath for OsString {
    ghost text = { λ path. path };

    fn to_path(&self) -> Vec<u8> {
        copied(self.bytes.as_slice())
    }

    fn as_ref(&self) -> RefPath<'_> {
        RefPath::of(self.bytes.as_slice())
    }
}

impl AsPath for CowPath<'_> {
    ghost text = { λ path. elim path [ types.Borrowed it ↦ it.bytes.now | types.Owned it ↦ it.bytes ] };

    fn to_path(&self) -> Vec<u8> {
        match self {
            Cow::Borrowed(path) => path.to_path(),
            Cow::Owned(path) => path.to_path(),
        }
    }

    fn as_ref(&self) -> RefPath<'_> {
        match self {
            Cow::Borrowed(path) => *path,
            Cow::Owned(path) => path.as_path(),
        }
    }
}

impl AsPath for Component<'_> {
    ghost text = {
        λ component. elim component [
          | types.Prefix prefix ↦ prefix.field-0.bytes.now
          | types.RootDir ↦ [ 47 ]
          | types.CurDir ↦ [ 46 ]
          | types.ParentDir ↦ [ 46, 46 ]
          | types.Normal name ↦ name.bytes.now
        ]
    };

    fn to_path(&self) -> Vec<u8> {
        match *self {
            Component::Prefix(prefix) => copied(prefix.0.bytes),
            Component::RootDir => copied(&[b'/']),
            Component::CurDir => copied(&[b'.']),
            Component::ParentDir => copied(&[b'.', b'.']),
            Component::Normal(name) => copied(name.bytes),
        }
    }

    fn as_ref(&self) -> RefPath<'_> {
        RefPath::of(self.as_os_str().as_bytes())
    }
}

fn copied(bytes: &[u8]) -> Vec<u8>
    ensures { result ≡ bytes.now }
{
    let mut copy = Vec::new();
    Vec::extend_from_bytes(&mut copy, bytes);
    copy
}

/// What can be passed as bytes.
pub trait AsBytes {
    fn as_bytes(&self) -> &[u8];
}

impl AsBytes for &[u8] {
    fn as_bytes(&self) -> &[u8] {
        *self
    }
}

impl<const N: usize> AsBytes for [u8; N] {
    fn as_bytes(&self) -> &[u8] {
        self
    }
}

impl AsBytes for Vec<u8> {
    fn as_bytes(&self) -> &[u8] {
        self.as_slice()
    }
}

impl AsBytes for &str {
    fn as_bytes(&self) -> &[u8] {
        (*self).as_bytes()
    }
}

impl AsBytes for String {
    fn as_bytes(&self) -> &[u8] {
        self.as_str().as_bytes()
    }
}

// One impl for every `&C` would return a borrow from a bound, for which no proof is generated yet.
impl<const N: usize> AsBytes for &[u8; N] {
    fn as_bytes(&self) -> &[u8] {
        *self
    }
}

impl AsBytes for &Vec<u8> {
    fn as_bytes(&self) -> &[u8] {
        (*self).as_slice()
    }
}

impl AsBytes for &String {
    fn as_bytes(&self) -> &[u8] {
        (*self).as_str().as_bytes()
    }
}
