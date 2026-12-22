// Modified by Anthropic, 2026-12-14

use crate::fs::file::AT_FDCWD;
use crate::fs::path::Terminated;
use crate::fs::status::STATUS_BYTES;
use crate::fs::{AsPath, File, Metadata, extended};
use crate::intrinsics;
use crate::io::{self, Errno};

/// Follows symbolic links.
#[partial]
#[unconfined]
pub fn metadata<P: AsPath + Drop>(path: P) -> io::Result<Metadata>
    panics_only_if {
        P-AsPath.to_path-allows this-call (record { now = path }) panic ⊎ P-Drop.drop-allows this-call path panic
    }
{
    let name = Terminated::of(path.to_path().as_slice());
    if let Some(answer) = extended::status(AT_FDCWD, name.string_for_linux(), 0) {
        return name.outcome(answer);
    }
    let mut status = [0; STATUS_BYTES];
    let answer = File::call_status_of(name.string(), &mut status);
    name.outcome(found(answer, &status))
}

impl File {
    /// Unlike `fs::metadata`, this keeps a claim.
    #[partial]
    pub fn metadata_of<P: AsPath + Drop>(path: P) -> io::Result<Metadata>
        panics_only_if {
            P-AsPath.to_path-allows this-call (record { now = path }) panic ⊎ P-Drop.drop-allows this-call path panic
        }
        requires io {
            specs.fs.IsPath (P-AsPath.text path)
            × specs.fs.MayOpen File-ghosts.allows this-call.ends io.old
                (specs.paths.IsStatusOf (P-AsPath.text path ++ [ 0 ]))
        }
        always io { specs.fs.Follows File-ghosts.allows io.log }
        ensures io {
            specs.paths.Answers this-call.ends io.old io.new (specs.paths.IsStatusOf (P-AsPath.text path ++ [ 0 ]))
              λ call. result ≡ specs.status.answer call
        }
    {
        let name = Terminated::new(path);
        let mut status = [0; STATUS_BYTES];
        let answer = File::call_status_of(name.string(), &mut status);
        name.outcome(found(answer, &status))
    }

    #[partial]
    #[unconfined]
    fn call_status_of(path: &[u8], status: &mut [u8]) -> isize
        requires { specs.fs.IsString path.now × (length status.old ≡ 144) }
        ensures { specs.io.IsAnswer result × (length status.new ≡ length status.old) }
        panics_only_if { ⊥ }
        requires io { specs.fs.MayOpen File-ghosts.allows this-call.ends io.old (specs.paths.IsStatusOf path.now) }
        always io { specs.fs.Follows File-ghosts.allows io.log }
        ensures io {
            specs.paths.Answers this-call.ends io.old io.new (specs.paths.IsStatusOf path.now)
              λ call. (result ≡ call.result) × specs.status.Fills status.new call
        }
    {
        let len = path.len();
        let start = path.as_ptr();
        let buffer = status.as_mut_ptr();
        unsafe { intrinsics::newfstatat(AT_FDCWD, start, buffer, 0, len) }
    }
}

fn found(answer: isize, status: &[u8]) -> Result<Metadata, Errno>
    requires { specs.io.IsAnswer answer × (length status.now ≡ 144) }
    ensures {
        result
        ≡ specs.io.decode (λ _. Ok (specs.status.status_of status.now)) (λ error. Err (record { field-0 = error })) answer
    }
{
    match io::decode(answer) {
        Ok(_) => return Ok(Metadata::of(status)),
        Err(errno) => return Err(errno),
    }
}
