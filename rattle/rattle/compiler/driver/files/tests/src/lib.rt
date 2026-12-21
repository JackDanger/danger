// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No contract says what `Disk` returns, so this compares it with `Memory`, which is proved.

#![targets("x86_64-linux")]
#![dialect(Rust)]

#[cfg(test)]
mod tests {
    use files::{Disk, Files, Memory};
    use std::io::{Error, ErrorKind};
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};
    use std::{env, fs, process};

    // Each test has a process, and so a working directory, of its own.
    #[unconfined]
    fn enter_new_directory() -> Result<PathBuf, Error> {
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("the clock is set");
        let name = format!("files-test-{}-{}", process::id(), now.as_nanos());
        let directory = env::temp_dir().join(name);
        fs::create_dir(&directory)?;
        env::set_current_dir(&directory)?;
        Ok(directory)
    }

    #[test]
    #[unconfined]
    fn disk_agrees_with_memory() -> Result<(), Error> {
        let directory = enter_new_directory()?;
        fs::create_dir_all("src/lexer")?;

        let mut memory = Memory::new();
        for path in ["top.rt", "src/lib.rt", "src/lexer/token.rt"] {
            fs::write(path, path)?;
            memory.insert(path, path.as_bytes().to_vec());
            assert_eq!(Disk.read(path)?, memory.read(path)?);
        }

        Ok(fs::remove_dir_all(directory)?)
    }

    #[test]
    #[unconfined]
    fn only_a_file_is_found() -> Result<(), Error> {
        let directory = enter_new_directory()?;
        fs::create_dir("src")?;
        fs::write("top.rt", "")?;

        for path in ["missing.rt", "src", "top.rt/lib.rt"] {
            assert!(
                Disk.read(path)
                    .is_err_and(|error| error.kind() == ErrorKind::NotFound)
            );
        }

        Ok(fs::remove_dir_all(directory)?)
    }
}
