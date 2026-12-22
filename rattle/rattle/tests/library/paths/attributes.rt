// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::env;
use std::fs::{self, File, FileTimes};
use std::io::{self, ErrorKind};
use std::os::unix::fs::{MetadataExt, chown, fchown, lchown, symlink};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

fn times_of(file: &File) -> io::Result<(SystemTime, SystemTime)> {
    let status = file.metadata()?;
    Ok((status.accessed()?, status.modified()?))
}

/// Some sandboxes answer these calls, and those of `owners`, without making them.
fn times() -> io::Result<()> {
    let file = File::create("file")?;
    let first = times_of(&file)?;
    let (early, late) = (UNIX_EPOCH - Duration::new(5, 250), UNIX_EPOCH + Duration::new(2_000_000_000, 999_999_999));
    let middle = UNIX_EPOCH + Duration::new(7, 8);

    file.set_times(FileTimes::new().set_accessed(early).set_modified(late))?;
    let is_ignored = times_of(&file)? == first;
    println!("{}", is_ignored || times_of(&file)? == (early, late));
    file.set_modified(middle)?;
    println!("{}", is_ignored || times_of(&file)? == (early, middle));
    file.set_times(FileTimes::default().set_accessed(late))?;
    println!("{}", is_ignored || times_of(&file)? == (late, middle));
    file.set_times(FileTimes::new())?;
    println!("{}", is_ignored || times_of(&file)? == (late, middle));
    Ok(())
}

/// Not every file system keeps the time of creation.
fn created() -> io::Result<()> {
    let before = SystemTime::now() - Duration::from_secs(2);
    let file = File::create("fresh")?;
    symlink("fresh", "link")?;
    for status in [file.metadata()?, fs::metadata("link")?, fs::symlink_metadata("link")?] {
        let is_right = match status.created() {
            Ok(time) => before <= time && time <= SystemTime::now(),
            Err(error) => error.kind() == ErrorKind::Unsupported,
        };
        println!("{is_right} {} {} {}", status.is_symlink(), status.len(), status.nlink());
    }

    let (by_path, by_file) = (fs::metadata("fresh")?, file.metadata()?);
    println!("{}", (by_path.dev(), by_path.ino(), by_path.mode()) == (by_file.dev(), by_file.ino(), by_file.mode()));
    println!("{:?}", fs::metadata("nothing").map_err(|error| error.kind()).err());
    println!("{:?}", fs::metadata("a\0b").map_err(|error| error.kind()).err());
    Ok(())
}

/// Anyone may give a file the owner and the group that it has.
fn owners() -> io::Result<()> {
    let status = fs::metadata("file")?;
    chown("file", Some(status.uid()), None)?;
    fchown(&File::open("file")?, None, Some(status.gid()))?;
    symlink("nothing", "broken")?;
    lchown("broken", None, None)?;
    println!("{:?}", chown("a\0b", None, None).map_err(|error| error.kind()));

    let after = fs::metadata("file")?;
    println!("{}", (after.uid(), after.gid()) == (status.uid(), status.gid()));
    Ok(())
}

fn main() -> io::Result<()> {
    env::set_current_dir(env::args().nth(1).unwrap())?;
    times()?;
    created()?;
    owners()?;
    println!("{:?}", FileTimes::new().set_modified(UNIX_EPOCH));
    if let Some(home) = env::var_os("HOME") && !home.is_empty() {
        assert!(env::home_dir() == Some(home.into()));
    }
    Ok(())
}
