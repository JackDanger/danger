// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Works on files in the directory that its argument names. Don't regenerate `output` with this library.

#![dialect(Rust)]

use std::fmt::Debug;
use std::fs::{self, File, OpenOptions};
use std::io::{self, ErrorKind, Write};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};

fn show<T: Debug>(outcome: io::Result<T>) {
    match outcome {
        Ok(value) => println!("{value:?}"),
        Err(error) => println!("{}: {error}: {error:?}", error.kind()),
    }
}

fn count_entries(directory: &str) -> io::Result<usize> {
    let mut count = 0;
    for entry in fs::read_dir(directory)? {
        if entry?.file_name().len() > 100 {
            count += 1;
        }
    }
    Ok(count)
}

fn contents(directory: &str) -> io::Result<()> {
    let (first, second) = (format!("{directory}/first"), format!("{directory}/second"));
    fs::write(&first, "a longer text")?;
    fs::write(&first, "shorter")?;
    fs::rename(&first, &second)?;
    show(fs::read(&first));
    show(fs::read_to_string(&second));

    let large = vec![0xff; 100_000];
    fs::write(&second, &large)?;
    println!("{}", fs::read(&second)? == large);
    show(fs::read_to_string(&second));

    let file = File::create(&second)?;
    file.write_all_at(&[3], 4)?;
    file.write_all_at(&[1, 2], 1)?;
    show(fs::read(&second));
    fs::remove_file(second)
}

fn metadata(directory: &str) -> io::Result<()> {
    let path = format!("{directory}/program");
    OpenOptions::new().write(true).create(true).mode(0o700).open(&path)?.write_all(&[1, 2, 3])?;

    let (file, parent) = (fs::metadata(&path)?, fs::metadata(directory)?);
    println!("{} {} {} {:o}", file.is_file(), file.is_dir(), file.len(), file.mode());
    println!("{} {} {}", parent.is_dir(), parent.dev() == file.dev(), parent.ino() == file.ino());
    println!("{} {}", file.mtime() > 1_700_000_000, file.ctime_nsec() < 1_000_000_000);

    show(File::open(&path)?.write(&[4]));
    show(count_entries(&path));
    fs::remove_file(path)
}

/// These take several calls to list.
fn many_files(directory: &str) -> io::Result<()> {
    for index in 0..2000 {
        File::create(format!("{directory}/{index:0200}"))?;
    }
    show(count_entries(directory));
    for index in 0..2000 {
        fs::remove_file(format!("{directory}/{index:0200}"))?;
    }
    show(count_entries(directory));
    Ok(())
}

fn main() -> io::Result<()> {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let directory = arguments[0].as_str();

    contents(directory)?;
    metadata(directory)?;
    many_files(directory)?;

    show(fs::read(directory));
    show(fs::read(""));
    show(fs::read("a\0b"));
    show::<()>(Err(ErrorKind::NotFound.into()));
    io::stdout().write_all("done\n".as_bytes())
}
