// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fs::file::AT_FDCWD;
use crate::fs::path::{Terminated, done};
use crate::fs::{AsPath, File};
use crate::intrinsics;
use crate::io;

impl File {
    /// Unlike `fs::create_dir`, this keeps a claim.
    #[partial]
    pub fn create_dir<P: AsPath + Drop>(path: P) -> io::Result<()>
        panics_only_if {
            P-AsPath.to_path-allows this-call (record { now = path }) panic ⊎ P-Drop.drop-allows this-call path panic
        }
        requires io {
            specs.fs.IsPath (P-AsPath.text path)
            × specs.fs.MayOpen File-ghosts.allows this-call.ends io.old
                (specs.paths.IsDirCreation (P-AsPath.text path ++ [ 0 ]))
        }
        always io { specs.fs.Follows File-ghosts.allows io.log }
        ensures io {
            specs.paths.Answers this-call.ends io.old io.new (specs.paths.IsDirCreation (P-AsPath.text path ++ [ 0 ]))
              λ call. result ≡ specs.paths.done (λ error. error) call.result
        }
    {
        let name = Terminated::new(path);
        let answer = File::call_create_dir(name.string());
        name.outcome(done(answer))
    }

    #[partial]
    fn call_create_dir(path: &[u8]) -> isize
        requires { specs.fs.IsString path.now }
        ensures { specs.io.IsAnswer result }
        panics_only_if { ⊥ }
        requires io { specs.fs.MayOpen File-ghosts.allows this-call.ends io.old (specs.paths.IsDirCreation path.now) }
        always io { specs.fs.Follows File-ghosts.allows io.log }
        ensures io {
            specs.paths.Answers this-call.ends io.old io.new (specs.paths.IsDirCreation path.now)
              λ call. result ≡ call.result
        }
    {
        let len = path.len();
        let start = path.as_ptr();
        unsafe { intrinsics::mkdirat(AT_FDCWD, start, 0o777, len) }
    }
}
