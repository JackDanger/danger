// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fs::file::AT_FDCWD;
use crate::fs::path::{self, Terminated};
use crate::fs::{AsPath, File};
use crate::intrinsics;
use crate::io;

#[partial]
#[unconfined]
pub fn rename<P: AsPath + Drop, Q: AsPath + Drop>(from: P, to: Q) -> io::Result<()>
    panics_only_if {
        (P-AsPath.to_path-allows this-call (record { now = from }) panic ⊎ P-Drop.drop-allows this-call from panic)
        ⊎ (Q-AsPath.to_path-allows this-call (record { now = to }) panic ⊎ Q-Drop.drop-allows this-call to panic)
    }
{
    let old = Terminated::of(from.to_path().as_slice());
    let new = Terminated::of(to.to_path().as_slice());
    let answer = File::call_rename(old.string(), new.string());
    old.or(new).outcome(path::done(answer))
}

impl File {
    /// Unlike `fs::rename`, this keeps a claim.
    #[partial]
    pub fn rename<P: AsPath + Drop, Q: AsPath + Drop>(from: P, to: Q) -> io::Result<()>
        panics_only_if {
            (P-AsPath.to_path-allows this-call (record { now = from }) panic ⊎ P-Drop.drop-allows this-call from panic)
            ⊎ (Q-AsPath.to_path-allows this-call (record { now = to }) panic ⊎ Q-Drop.drop-allows this-call to panic)
        }
        requires io {
            specs.fs.IsPath (P-AsPath.text from)
            × specs.fs.IsPath (Q-AsPath.text to)
            × specs.fs.MayOpen File-ghosts.allows this-call.ends io.old
                (specs.paths.IsRename (P-AsPath.text from ++ [ 0 ]) (Q-AsPath.text to ++ [ 0 ]))
        }
        always io { specs.fs.Follows File-ghosts.allows io.log }
        ensures io {
            specs.paths.Answers this-call.ends io.old io.new
              (specs.paths.IsRename (P-AsPath.text from ++ [ 0 ]) (Q-AsPath.text to ++ [ 0 ]))
              λ call. result ≡ specs.paths.done (λ error. error) call.result
        }
    {
        let old = Terminated::new(from);
        let new = Terminated::new(to);
        let answer = File::call_rename(old.string(), new.string());
        old.or(new).outcome(path::done(answer))
    }

    #[partial]
    #[unconfined]
    fn call_rename<'a>(from: &'a [u8], to: &'a [u8]) -> isize
        requires { specs.fs.IsString from.now × specs.fs.IsString to.now }
        ensures { specs.io.IsAnswer result }
        panics_only_if { ⊥ }
        requires io { specs.fs.MayOpen File-ghosts.allows this-call.ends io.old (specs.paths.IsRename from.now to.now) }
        always io { specs.fs.Follows File-ghosts.allows io.log }
        ensures io {
            specs.paths.Answers this-call.ends io.old io.new (specs.paths.IsRename from.now to.now)
              λ call. result ≡ call.result
        }
    {
        let from_len = from.len();
        let from_start = from.as_ptr();
        let to_len = to.len();
        let to_start = to.as_ptr();
        unsafe {
            intrinsics::renameat2(
                AT_FDCWD, from_start, AT_FDCWD, to_start, 0, from_len, to_len,
            )
        }
    }
}
