// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fs::{DirEntry, File, Metadata, OpenOptions, ReadDir};
use std::io::{
    self, BufReader, BufWriter, IoSlice, IoSliceMut, PipeReader, PipeWriter, Read, Seek, SeekFrom,
    Write,
};
use std::net::{TcpListener, TcpStream, UdpSocket};
use std::os::fd::{BorrowedFd, OwnedFd};
use std::os::unix::fs::FileExt;
use std::os::unix::net::{UnixDatagram, UnixListener, UnixStream};
use std::sync::Arc;
use std::{env, thread};

fn crosses<T: Send + Sync>() {}

fn main() -> io::Result<()> {
    crosses::<
        (
            File,
            &File,
            Arc<File>,
            ReadDir,
            DirEntry,
            Metadata,
            OpenOptions,
        ),
    >();
    crosses::<
        (
            TcpStream,
            TcpListener,
            UdpSocket,
            UnixStream,
            UnixListener,
            UnixDatagram,
        ),
    >();
    crosses::<
        (
            OwnedFd,
            BorrowedFd<'_>,
            PipeReader,
            PipeWriter,
            BufReader<File>,
            BufWriter<File>,
        ),
    >();
    crosses::<
        (
            io::Stdin,
            io::Stdout,
            io::Stderr,
            io::Error,
            IoSlice<'_>,
            IoSliceMut<'_>,
        ),
    >();

    env::set_current_dir(env::args().nth(1).unwrap())?;
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .open("file")?;
    thread::scope(|scope| {
        for index in 0..4 {
            let file = &file;
            scope.spawn(move || file.write_all_at(&[b'a' + index], index as u64).unwrap());
        }
    });

    let file = Arc::new(file);
    let readers: Vec<_> = (0..4)
        .map(|index| {
            let file = file.clone();
            thread::spawn(move || {
                let mut byte = [0];
                file.read_exact_at(&mut byte, index)
                    .map(|()| byte[0] as char)
            })
        })
        .collect();
    for reader in readers {
        println!("{}", reader.join().unwrap()?);
    }

    // The position is shared too.
    let other = file.clone();
    thread::spawn(move || (&*other).seek(SeekFrom::Start(2)))
        .join()
        .unwrap()?;
    let mut rest = String::new();
    (&*file).read_to_string(&mut rest)?;
    println!("{rest}");

    let (mut reader, writer) = io::pipe()?;
    thread::scope(|scope| {
        for _ in 0..2 {
            scope.spawn(|| (&writer).write_all(b"x").unwrap());
        }
    });
    drop(writer);
    let mut sent = String::new();
    reader.read_to_string(&mut sent)?;
    println!("{sent}");
    Ok(())
}
