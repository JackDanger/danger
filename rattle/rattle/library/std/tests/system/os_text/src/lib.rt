// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what OS strings, the edits of paths and addresses promise.

use std::env;
use std::ffi::{AsOsStr, OsStr, OsString};
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::path::{Component, Path, PathBuf};

pub fn twice(text: &str) -> usize
    ensures { result ≡ 2 * length text.now }
{
    let mut all = OsString::from(text);
    all.push(text);
    all.as_os_str().len()
}

pub fn keeps_nameless(path: &mut PathBuf) -> bool
    ensures { result ≡ false → path.new.bytes ≡ path.old.bytes }
{
    path.set_extension("rt")
}

pub struct Name(OsString);

impl AsOsStr for Name {
    ghost as_ref_gives = { λ it bytes. bytes ≡ it.field-0 };

    fn as_ref(&self) -> &OsStr {
        OsStr::new(&self.0)
    }
}

pub fn both_lengths(name: &Name) -> (usize, usize)
    ensures { result ≡ (length name.now.field-0, length name.now.field-0) }
{
    (Path::new(name).as_os_str().len(), PathBuf::from(name).into_os_string().as_os_str().len())
}

pub fn named(text: &mut OsString, name: &Name)
    ensures { text.new ≡ text.old ++ name.now.field-0 }
{
    text.push(name);
}

pub fn is_blank(name: &Name) -> bool
    ensures { result ≡ true → length name.now.field-0 ≡ 0 }
{
    OsStr::new("").eq_ignore_ascii_case(name)
}

pub fn same_variable(name: &Name) -> bool
    ensures { result ≡ true }
{
    env::var_os(name).is_some() || env::var(name).is_err()
}

pub fn root_len() -> usize
    ensures { result ≡ 1 }
{
    Path::new(&Component::RootDir).as_os_str().len()
}

pub fn is_local(last: u8) -> bool
    ensures { result ≡ true }
{
    let ip = Ipv4Addr::new(127, 0, 0, last);
    ip.is_loopback() && !ip.is_private()
}

pub fn unmapped(ip: Ipv4Addr) -> IpAddr
    ensures { result ≡ inl ip }
{
    ip.to_ipv6_mapped().to_canonical()
}

pub fn moved(address: &mut SocketAddr, ip: IpAddr) -> u16
    ensures { result ≡ 80 }
{
    address.set_port(80);
    address.set_ip(ip);
    address.port()
}
