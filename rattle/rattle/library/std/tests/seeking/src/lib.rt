// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A claim that rests on what `Seek` does to a file.

use std::fs::File;
use std::fs::logged::Accessor;
use std::io::{self, Seek, SeekFrom};

/// It makes one call, which asks for the end of the file, and gives Linux's answer.
pub fn size(file: File) -> (io::Result<u64>, File)
    requires { specs.MayGoOn File-ghosts.allows file.session (specs.IsAnyAccess file.descriptor) }
    ensures { specs.Did file result.1 (specs.IsSeek file.descriptor 0 2) λ call. result.0 ≡ specs.position call.result }
{
    let mut stream = Accessor::new(file);
    let answer = stream.seek(SeekFrom::End(0));
    (answer, stream.into_inner())
}
