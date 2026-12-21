// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.base.specs.Text use Bytes, Text };
ghost { from Rattle.files.specs.Memory use files_in };
ghost {
  from Rattle.std.specs.Collections.Hashed use entries as entries_of, referent as option_copied
};
ghost { from Rattle.std_lemmas.specs.Comparisons use bytes_eq };
ghost { from RattleLemmas.Tests use if◌then◌else◌ };
ghost { from std.List use map };

use crate::Files;
use std::collections::HashMap;
use std::io;
use std::marker::Model;

/// Files in memory.
///
/// Paths are compared as they are written, so `a` and `./a` are different files.
#[derive(Drop)]
pub struct Memory {
    files: HashMap<String, Vec<u8>>,
}

impl Model for Memory {
    ghost Value = { List (Text × Bytes) };

    ghost Memory = {
        λ files. map (λ (path, contents). (path, contents)) (entries_of files)
    };
}

impl Memory {
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        Memory {
            files: HashMap::new(),
        }
    }

    pub fn insert(&mut self, path: &str, contents: Vec<u8>)
        ensures {
            (other : Text)
            → files_in self.new other
              ≡ (if bytes_eq path.now other then Some contents else files_in self.old other)
        }
    {
        self.files.insert(String::from(path), contents);
    }

    pub fn remove(&mut self, path: &str)
        ensures {
            (other : Text)
            → files_in self.new other
              ≡ (if bytes_eq path.now other then None else files_in self.old other)
        }
    {
        self.files.remove(path);
    }

    fn get(&self, path: &str) -> Option<&[u8]>
        ensures { option_copied result ≡ files_in self.now path.now }
    {
        Some(self.files.get(path)?.as_slice())
    }
}

impl Files for Memory {
    ghost files = { files_in };

    ghost is_complete = { λ _. ⊤ };

    fn read(&self, path: &str) -> io::Result<Vec<u8>> {
        match self.get(path) {
            Some(contents) => Ok(contents.to_vec()),
            None => Err(io::ErrorKind::NotFound.into()),
        }
    }
}
