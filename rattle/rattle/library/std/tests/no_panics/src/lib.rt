// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No answer from Linux can make a use of files or sockets panic.

#![never_panics]

pub mod dialect;
pub mod threads;
pub mod values;
pub mod vectors;

use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, BufWriter, LineWriter, Read, Seek, Write};
use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream, UdpSocket};
use std::os::unix::fs::FileExt;
use std::path::{self, PathBuf};
use std::time::Duration;

#[unconfined]
pub fn files() -> io::Result<Vec<u8>> {
    fs::create_dir("a")?;
    fs::create_dir_all("a/b/c")?;
    fs::write("a/b/file", "text")?;
    let bytes = fs::read(fs::canonicalize("a/b/file")?)?;
    fs::remove_dir_all("a")?;
    Ok(bytes)
}

#[unconfined]
pub fn standard_streams(text: &str) -> io::Result<usize> {
    io::stdout().write_all(text.as_bytes())?;
    io::stdout().lock().flush()?;
    io::stderr().write(text.as_bytes())
}

#[unconfined]
pub fn formatted(text: &str) -> io::Result<()> {
    writeln!(io::stdout(), "{text} has {:>4} bytes", text.len())?;
    write!(io::stderr().lock(), "done")
}

pub fn decoded(bytes: &[u8], units: &[u16]) -> bool {
    String::from_utf8_lossy(bytes).is_empty() && String::from_utf16_lossy(units).is_empty()
}

#[unconfined]
pub fn sockets(address: SocketAddr, buffer: &mut [u8]) -> io::Result<usize> {
    let listener = TcpListener::bind(address)?;
    TcpStream::connect(listener.local_addr()?)?.write_all("text".as_bytes())?;
    let (mut stream, _) = listener.accept()?;
    stream.read(buffer)
}

#[unconfined]
pub fn connecting(address: &SocketAddr, buffer: &mut [u8]) -> io::Result<()> {
    TcpStream::connect_timeout(address, Duration::from_secs(1))?.read_exact(buffer)
}

#[unconfined]
pub fn by_name(address: &String) -> io::Result<u32> {
    TcpListener::bind(address)?.set_ttl(1)?;
    UdpSocket::bind(("localhost", 0))?.join_multicast_v4(&Ipv4Addr::new(224, 0, 0, 1), &Ipv4Addr::UNSPECIFIED)?;
    TcpStream::connect("127.0.0.1:80")?.ttl()
}

#[unconfined]
pub fn from_the_root() -> io::Result<PathBuf> {
    path::absolute("a")
}

pub fn missing() -> io::Result<Vec<u8>>
    ensures { result ≡ Err 2 }
{
    Err(io::ErrorKind::NotFound.into())
}

#[total]
pub fn with_a_message() -> io::Error
    ensures { result ≡ 4 }
{
    io::Error::new(io::ErrorKind::Interrupted, "again")
}

#[total]
pub fn bad_version(version: u8) -> io::Error
    ensures { result ≡ 0 }
{
    io::Error::other(format!("bad version: {version}"))
}

pub fn keeps_the_number() -> io::Result<()>
    ensures { result ≡ Err 9 }
{
    Err(io::Errno(9))?
}

#[unconfined]
pub fn copying() -> io::Result<u64> {
    fs::copy("a", "b")
}

pub fn is_missing(error: &io::Error) -> bool
    ensures { result ≡ true ↔ (error.now ≡ 2) }
{
    matches!(error.kind(), io::ErrorKind::NotFound)
}

#[unconfined]
pub fn provided(file: &mut File, buffer: &mut [u8], text: &mut String) -> io::Result<u64> {
    file.read_exact(buffer)?;
    file.read_to_string(text)?;
    file.rewind()?;
    Read::by_ref(file).take(4).read_exact(buffer)?;
    file.stream_position()
}

#[unconfined]
pub fn at_an_offset(file: &File, buffer: &mut [u8]) -> io::Result<()> {
    file.read_exact_at(buffer, 1)
}

#[unconfined]
pub fn buffered(from: File, to: File, text: &mut String) -> io::Result<u64> {
    let (mut reader, mut writer) = (BufReader::new(from), BufWriter::new(to));
    reader.read_line(text)?;
    writer.write_all(text.as_bytes())?;
    let copied = io::copy(&mut reader, &mut writer)?;
    reader.read_to_string(text)?;
    writeln!(writer, "{copied:>8} {text}")?;
    writeln!(writer, "done")?;
    writer.flush()?;
    Ok(copied)
}

#[unconfined]
pub fn processors() -> io::Result<usize> {
    Ok(std::thread::available_parallelism()?.get())
}

#[unconfined]
pub fn parts(from: File) -> io::Result<usize> {
    match io::stdin().lock().split(0).next() {
        Some(part) => Ok(part?.len()),
        None => BufReader::new(from).split(0).next().map_or(Ok(0), |part| Ok(part?.len())),
    }
}

#[unconfined]
pub fn lines(to: File) -> io::Result<()> {
    let (mut lines, mut writer) = (io::stdin().lines(), LineWriter::new(to));
    while let Some(line) = lines.next() {
        writer.write_all(line?.as_bytes())?;
    }
    Ok(())
}

#[unconfined]
pub fn clocks() -> io::Result<Duration> {
    std::thread::try_sleep(Duration::from_millis(1))?;
    std::time::UNIX_EPOCH.try_elapsed()
}
