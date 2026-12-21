// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::env;
use std::ffi::OsStr;
use std::fs::{self, DirBuilder, File};
use std::io::{self, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{DirBuilderExt, FileExt, MetadataExt, PermissionsExt, symlink};
use std::path::{self, Path, PathBuf};

fn failure<T>(result: io::Result<T>) -> Option<io::ErrorKind> {
    result.err().map(|error| error.kind())
}

fn list(root: PathBuf) -> io::Result<()> {
    let (mut pending, mut found) = (vec![root], Vec::new());
    while let Some(directory) = pending.pop() {
        for entry in directory.read_dir()? {
            let entry = entry?;
            if entry.file_type()?.is_dir() {
                pending.push(entry.path());
            }
            found.push((entry.path(), entry.metadata()?.is_symlink()));
        }
    }
    found.sort();
    println!("{found:?}");
    Ok(())
}

fn directories() -> io::Result<()> {
    fs::create_dir_all("a/b/c")?;
    fs::create_dir_all("a/b")?;
    DirBuilder::new().mode(0o700).create("kept")?;
    fs::write("kept/file", "text")?;
    fs::write(Path::new("a").join(OsStr::from_bytes(b"\xff")), "")?;

    println!("{:?} {:?}", failure(fs::create_dir("a")), failure(fs::create_dir("x/y")));
    println!("{:?} {:?}", failure(fs::create_dir_all("kept/file/y")), failure(fs::remove_dir("a")));

    // A new folder inherits its parent's setgid bit.
    println!("{:o}", fs::metadata("kept")?.permissions().mode() & !0o2000);
    fs::remove_dir("a/b/c")
}

fn links() -> io::Result<()> {
    symlink("../../kept", "a/b/up")?;
    symlink("loop", "a/loop")?;
    symlink("nothing", "a/broken")?;
    fs::hard_link("kept/file", "a/same")?;

    let here = env::current_dir()?;
    println!("{:?}", fs::canonicalize("a/./b/up/../a/b/up/file")?.strip_prefix(&here));
    println!("{:?}", path::absolute("./a/../b")?.strip_prefix(&here));
    println!("{:?} {}", fs::read_link("a/b/up")?, fs::metadata("a/same")?.nlink());
    println!("{:?} {}", fs::exists("a/broken").ok(), Path::new("a/broken").is_symlink());
    println!("{:?}", fs::canonicalize("a/loop").map_err(|error| error.raw_os_error()));
    Ok(())
}

fn contents() -> io::Result<()> {
    println!("{}", fs::copy("kept/file", "a/copy")?);
    println!("{:?} {:?}", failure(fs::copy("kept", "x")), failure(File::create_new("a/copy")));
    File::options().append(true).open("a/copy")?.write_all(b" and more")?;

    let file = File::options().read(true).write(true).open("a/copy")?;
    file.set_len(8)?;
    file.write_all_at(b"n", 0)?;
    file.sync_all()?;
    let mut part = [0; 6];
    file.read_exact_at(&mut part, 0)?;
    println!("{part:?} {:?}", failure(file.read_exact_at(&mut [0; 6], 3)));

    file.lock()?;
    println!("{}", File::open("a/copy")?.try_lock_shared().is_ok());
    file.unlock()?;
    println!("{}", File::open("a/copy")?.try_lock().is_ok());
    Ok(())
}

fn run() -> io::Result<()> {
    directories()?;
    links()?;
    contents()?;
    list(PathBuf::from("a"))?;
    fs::remove_dir_all("a")?;
    println!("{} {:?}", Path::new("a").exists(), failure(fs::remove_dir_all("kept/file")));
    list(PathBuf::from("kept"))
}

fn main() -> io::Result<()> {
    env::set_current_dir(env::args().nth(1).unwrap())?;
    run()
}
