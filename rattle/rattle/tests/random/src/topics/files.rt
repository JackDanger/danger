// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Files, directories, writers and their errors. Each case starts in a folder with the same few files.

pub const RULES: &str = "
part:
    pub use std::{fs::{self, File, OpenOptions}, io::{self, Error, ErrorKind, Read, Write}}; $nothing*0 pub use std::os::unix::fs::{MetadataExt, OpenOptionsExt}; $outcome*1 $listing*1 $writer*1
outcome:
    pub fn outcome<T: Show>(r: io::Result<T>) { show(&r.map_err(|e| match (e.raw_os_error(), e.raw_os_error().map_or(String::new(), |_| format!(\"{e:>70} {e:?}\"))) { (Some(code @ (24 | 40)), _) => code.to_string(), (code, text) => format!(\"$favorite_description\", e.kind(), code) })) }
favorite_description: {:?}{:?} {}{:?}{text} {:>30}{:?}
listing:
    pub fn name(e: fs::DirEntry) -> String { e.file_name().into_string().unwrap() } $nothing*0 pub fn list(path: &str) -> io::Result<Vec<String>> { let mut v = Vec::new(); for e in fs::read_dir(path)? { v.push(name(e?)); } v.sort(); Ok(v) }
writer:
    pub struct W(pub u8); impl Write for W { fn write(&mut self, b: &[u8]) -> io::Result<usize> { show(&b.len()); self.0 += 1; match self.0 { 1 => $answer, 2 => $answer, _ => Ok(b.len()) } } fn flush(&mut self) -> io::Result<()> { say($N); Ok(()) } }
answer: Ok(b.len()) Ok(b.len()/2) Ok(b.len().min(1)) Ok(b.len()+1) Err(ErrorKind::Interrupted.into()) Err($error)
error: Error::from_raw_os_error($code) Error::from(ErrorKind::$kind)
code: 1 2 4 9 11 12 13 16 17 18 20 21 22 26 27 28 30 32 36 39 116 122
kind: NotFound PermissionDenied BrokenPipe AlreadyExists WouldBlock NotADirectory IsADirectory DirectoryNotEmpty ReadOnlyFilesystem InvalidInput InvalidData WriteZero StorageFull QuotaExceeded CrossesDevices InvalidFilename Interrupted OutOfMemory Other
run:
    $step*7 outcome(list(\".\")); $nothing*0 outcome(fs::read($favorite_path).map(|v| v.len()));
path: $favorite_path $favorite_path $favorite_path $any_path $any_path String::from($any_path) &String::from($any_path) &$any_path \"n\".repeat($length) \"./\".repeat($length)+\"text\"
favorite_path: \"text\" \"text\" \"new\" \"new\" \"folder/long\" \"link\" \"dangling\"
any_path: \"text\" \"new\" \"binary\" \"folder\" \"folder/\" \"folder/long\" \"folder/new\" \"empty\" \"link\" \"dangling\" \"loop\" \"missing\" \"missing/new\" \"text/\" \"text/new\" \"folder/../text\" \"\" \"a\\0b\" \"é\"
length: 255 256 2045 2046 4095 4096
contents: \"\" \"abc\" String::from(\"é\\n\") b\"\\xff\" [1u8,2] vec![b'x';$size] &vec![b'y';$size][..]
bytes: b\"abc\" \"é\\n\".as_bytes() &vec![b'z';$size]
size: 1 4096 16384 16385 70000
flag: true true false
step: outcome(fs::write($path,$contents)); outcome(fs::read($path).map(|v|(v.len(),v.last().copied()))); outcome(fs::read_to_string($path).map(|s|s.len())); outcome(fs::remove_file($path)); outcome(fs::rename($path,$favorite_path)); outcome(fs::rename($any_path,$any_path)); outcome(fs::metadata($path).map(|m|(m.is_file(),m.is_dir(),m.is_file().then_some((m.len(),m.mode()))))); outcome(list($any_path)); outcome::<()>(Err($error)); $session $session $session
    outcome((|| Ok(fs::metadata($path)?.ino() == fs::metadata($path)?.ino()))());
    outcome((|| { for _ in 0..40 { $closing } Ok(()) })());
    outcome((|| { let mut v = Vec::new(); for _ in 0..40 { v.push($opening?); } Ok(()) })());
    if $size == 1 { for i in 0..60 { outcome(fs::write(format!(\"empty/{i:0>60}\"), \"\")); } outcome(list(\"empty\").map(|v| v.len())); }
    { let mut f = W(0); $writing*2 }
    { let mut f = io::stdout(); print!(\"a\"); outcome(f.write_all(b\"b\\n\")); outcome(writeln!(f, \"{}\", 1)); outcome(f.flush()); }
closing: $opening?; fs::read($path)?; fs::read_dir($path)?.next(); list($any_path)?; fs::read_to_string($path).ok(); fs::write($path,\"\")?;
    let _v = (Box::new($opening?), vec![$opening?]);
session:
    outcome((|| { let mut f = $opening?; $using*4 Ok(()) })());
opening: File::open($path) File::create($path) OpenOptions::new().read($flag).write($flag)$option$option.open($path) OpenOptions::new()$option$option$option.open($path)
option: $nothing .read($flag) .write($flag) .create($flag) .truncate($flag) .mode(0o$mode)
mode: 600 644 777 1640
using: $writing $writing $step
    { let mut b = vec![0; $size]; outcome(f.read(&mut b).map(|n| (n, b[..n].last().copied()))); }
    { let mut b = [0; 2]; outcome(f.read(&mut b).map(|n| b[..n].to_vec())); }
writing: outcome(f.write($bytes)); outcome(f.write_all($bytes)); outcome(f.flush()); outcome(write!(f,\"{}\",\"abc\"));
    outcome(Write::write(&mut f, $bytes));
";
