// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fs::file::AT_FDCWD;
use crate::fs::path::{Terminated, done};
use crate::fs::{AsPath, File};
use crate::intrinsics;
use crate::io;

pub(super) const AT_REMOVEDIR: u32 = 0x200;

#[partial]
#[unconfined]
pub fn remove_file<P: AsPath + Drop>(path: P) -> io::Result<()>
    panics_only_if {
        P-AsPath.to_path-allows this-call (record { now = path }) panic ⊎ P-Drop.drop-allows this-call path panic
    }
{
    let name = Terminated::of(path.to_path().as_slice());
    let answer = File::call_remove(name.string(), 0);
    name.outcome(done(answer))
}

impl File {
    /// Unlike `fs::remove_file`, this keeps a claim.
    #[partial]
    pub fn remove<P: AsPath + Drop>(path: P) -> io::Result<()>
        panics_only_if {
            P-AsPath.to_path-allows this-call (record { now = path }) panic ⊎ P-Drop.drop-allows this-call path panic
        }
        requires io {
            specs.fs.IsPath (P-AsPath.text path)
            × specs.fs.MayOpen File-ghosts.allows this-call.ends io.old
                (specs.paths.IsRemoval (P-AsPath.text path ++ [ 0 ]))
        }
        always io { specs.fs.Follows File-ghosts.allows io.log }
        ensures io {
            specs.paths.Answers this-call.ends io.old io.new (specs.paths.IsRemoval (P-AsPath.text path ++ [ 0 ]))
              λ call. result ≡ specs.paths.done (λ error. error) call.result
        }
    {
        let name = Terminated::new(path);
        let answer = File::call_remove(name.string(), 0);
        name.outcome(done(answer))
    }

    /// Unlike `fs::remove_dir`, this keeps a claim.
    #[partial]
    pub fn remove_dir<P: AsPath + Drop>(path: P) -> io::Result<()>
        panics_only_if {
            P-AsPath.to_path-allows this-call (record { now = path }) panic ⊎ P-Drop.drop-allows this-call path panic
        }
        requires io {
            specs.fs.IsPath (P-AsPath.text path)
            × specs.fs.MayOpen File-ghosts.allows this-call.ends io.old
                (specs.paths.IsDirRemoval (P-AsPath.text path ++ [ 0 ]))
        }
        always io { specs.fs.Follows File-ghosts.allows io.log }
        ensures io {
            specs.paths.Answers this-call.ends io.old io.new (specs.paths.IsDirRemoval (P-AsPath.text path ++ [ 0 ]))
              λ call. result ≡ specs.paths.done (λ error. error) call.result
        }
    {
        let name = Terminated::new(path);
        let answer = File::call_remove(name.string(), AT_REMOVEDIR);
        name.outcome(done(answer))
    }

    #[partial]
    #[unconfined]
    fn call_remove(path: &[u8], flags: u32) -> isize
        requires { specs.fs.IsString path.now }
        ensures { specs.io.IsAnswer result }
        panics_only_if { ⊥ }
        requires io {
            specs.fs.MayOpen File-ghosts.allows this-call.ends io.old (specs.paths.IsRemovalWith flags path.now)
        }
        always io { specs.fs.Follows File-ghosts.allows io.log }
        ensures io {
            specs.paths.Answers this-call.ends io.old io.new (specs.paths.IsRemovalWith flags path.now)
              λ call. result ≡ call.result
        }
    {
        let len = path.len();
        let start = path.as_ptr();
        unsafe { intrinsics::unlinkat(AT_FDCWD, start, flags, len) }
    }
}
