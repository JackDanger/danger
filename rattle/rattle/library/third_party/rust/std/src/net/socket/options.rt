// Modified by Anthropic, 2026-12-14

//! A socket's options. The logic allows each one as a call of its own.

use core::time::Duration;
use crate::io::{self, Error};
use crate::net::socket::{Socket, done, zero_timeout};
use crate::os::linux;
use crate::time::encoded;

const BAD_DESCRIPTOR: i32 = 9;

const FIONBIO: u32 = 0x5421;

const SOL_SOCKET: u32 = 1;
const SO_REUSEADDR: u32 = 2;
const SO_ERROR: u32 = 4;
const SO_BROADCAST: u32 = 6;
const SO_RCVTIMEO: u32 = 20;
const SO_SNDTIMEO: u32 = 21;

const SOL_TCP: u32 = 6;
const TCP_NODELAY: u32 = 1;

const SOL_IP: u32 = 0;
const IP_TTL: u32 = 2;
const IP_MULTICAST_TTL: u32 = 33;
const IP_MULTICAST_LOOP: u32 = 34;
const IP_ADD_MEMBERSHIP: u32 = 35;
const IP_DROP_MEMBERSHIP: u32 = 36;

const SOL_IPV6: u32 = 41;
const IPV6_MULTICAST_LOOP: u32 = 19;
const IPV6_ADD_MEMBERSHIP: u32 = 20;
const IPV6_DROP_MEMBERSHIP: u32 = 21;

impl Socket {
    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn set_nonblocking(&self, is_on: bool) -> io::Result<()> {
        let descriptor = self.0.descriptor;
        if descriptor > 0x7fff_ffff {
            return Err(Error::from_raw_os_error(BAD_DESCRIPTOR));
        }
        done(linux::ioctl_fionbio(descriptor, FIONBIO, Some(&flag(is_on))))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn reuse_address(&self) -> io::Result<()> {
        done(linux::setsockopt_reuseaddr(self.0.descriptor, SOL_SOCKET, SO_REUSEADDR, Some(&flag(true)), 4))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn nodelay(&self) -> io::Result<bool> {
        let mut value = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getsockopt_nodelay(self.0.descriptor, SOL_TCP, TCP_NODELAY, &mut value, &mut size))?;
        Ok(value[0] != 0)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn set_nodelay(&self, is_on: bool) -> io::Result<()> {
        done(linux::setsockopt_nodelay(self.0.descriptor, SOL_TCP, TCP_NODELAY, Some(&flag(is_on)), 4))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn broadcast(&self) -> io::Result<bool> {
        let mut value = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getsockopt_broadcast(self.0.descriptor, SOL_SOCKET, SO_BROADCAST, &mut value, &mut size))?;
        Ok(value[0] != 0)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn set_broadcast(&self, is_on: bool) -> io::Result<()> {
        done(linux::setsockopt_broadcast(self.0.descriptor, SOL_SOCKET, SO_BROADCAST, Some(&flag(is_on)), 4))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn read_timeout(&self) -> io::Result<Option<Duration>> {
        let mut value = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getsockopt_rcvtimeo(self.0.descriptor, SOL_SOCKET, SO_RCVTIMEO, &mut value, &mut size))?;
        Ok(decode_timeout(value))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn set_read_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
        done(linux::setsockopt_rcvtimeo(self.0.descriptor, SOL_SOCKET, SO_RCVTIMEO, Some(&encode_timeout(timeout)?), 16))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn write_timeout(&self) -> io::Result<Option<Duration>> {
        let mut value = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getsockopt_sndtimeo(self.0.descriptor, SOL_SOCKET, SO_SNDTIMEO, &mut value, &mut size))?;
        Ok(decode_timeout(value))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn set_write_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
        done(linux::setsockopt_sndtimeo(self.0.descriptor, SOL_SOCKET, SO_SNDTIMEO, Some(&encode_timeout(timeout)?), 16))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn ttl(&self) -> io::Result<u32> {
        let mut value = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getsockopt_ip_ttl(self.0.descriptor, SOL_IP, IP_TTL, &mut value, &mut size))?;
        Ok(u32::from_le_bytes([value[0], value[1], value[2], value[3]]))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn set_ttl(&self, ttl: u32) -> io::Result<()> {
        done(linux::setsockopt_ip_ttl(self.0.descriptor, SOL_IP, IP_TTL, Some(&ttl.to_le_bytes()), 4))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn multicast_ttl_v4(&self) -> io::Result<u32> {
        let mut value = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getsockopt_ip_multicast_ttl(self.0.descriptor, SOL_IP, IP_MULTICAST_TTL, &mut value, &mut size))?;
        Ok(u32::from_le_bytes([value[0], value[1], value[2], value[3]]))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn set_multicast_ttl_v4(&self, ttl: u32) -> io::Result<()> {
        done(linux::setsockopt_ip_multicast_ttl(self.0.descriptor, SOL_IP, IP_MULTICAST_TTL, Some(&ttl.to_le_bytes()), 4))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn multicast_loop_v4(&self) -> io::Result<bool> {
        let mut value = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getsockopt_ip_multicast_loop(self.0.descriptor, SOL_IP, IP_MULTICAST_LOOP, &mut value, &mut size))?;
        Ok(value[0] != 0)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn set_multicast_loop_v4(&self, is_on: bool) -> io::Result<()> {
        done(linux::setsockopt_ip_multicast_loop(self.0.descriptor, SOL_IP, IP_MULTICAST_LOOP, Some(&flag(is_on)), 4))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn multicast_loop_v6(&self) -> io::Result<bool> {
        let mut value = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getsockopt_ipv6_multicast_loop(self.0.descriptor, SOL_IPV6, IPV6_MULTICAST_LOOP, &mut value, &mut size))?;
        Ok(value[0] != 0)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn set_multicast_loop_v6(&self, is_on: bool) -> io::Result<()> {
        done(linux::setsockopt_ipv6_multicast_loop(self.0.descriptor, SOL_IPV6, IPV6_MULTICAST_LOOP, Some(&flag(is_on)), 4))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn join_v4(&self, membership: [u8; 8]) -> io::Result<()> {
        done(linux::setsockopt_ip_add_membership(self.0.descriptor, SOL_IP, IP_ADD_MEMBERSHIP, Some(&membership), 8))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn leave_v4(&self, membership: [u8; 8]) -> io::Result<()> {
        done(linux::setsockopt_ip_drop_membership(self.0.descriptor, SOL_IP, IP_DROP_MEMBERSHIP, Some(&membership), 8))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn join_v6(&self, membership: [u8; 20]) -> io::Result<()> {
        done(linux::setsockopt_ipv6_add_membership(self.0.descriptor, SOL_IPV6, IPV6_ADD_MEMBERSHIP, Some(&membership), 20))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn leave_v6(&self, membership: [u8; 20]) -> io::Result<()> {
        done(linux::setsockopt_ipv6_drop_membership(self.0.descriptor, SOL_IPV6, IPV6_DROP_MEMBERSHIP, Some(&membership), 20))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn take_error(&self) -> io::Result<Option<Error>> {
        let mut value = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getsockopt_error(self.0.descriptor, SOL_SOCKET, SO_ERROR, &mut value, &mut size))?;
        match i32::from_le_bytes([value[0], value[1], value[2], value[3]]) {
            0 => Ok(None),
            code => Ok(Some(Error::from_raw_os_error(code))),
        }
    }
}

fn flag(is_on: bool) -> [u8; 4] {
    [is_on as u8, 0, 0, 0]
}

/// Linux takes zero to mean no timeout, so one below a microsecond is rounded up.
fn encode_timeout(timeout: Option<Duration>) -> io::Result<[u8; 16]> {
    match timeout {
        None => Ok(encoded(0, 0)),
        Some(timeout) if timeout.is_zero() => Err(zero_timeout()),
        Some(timeout) if timeout.as_micros() == 0 => Ok(encoded(0, 1)),
        Some(timeout) => Ok(encoded(timeout.as_secs(), timeout.subsec_micros())),
    }
}

fn decode_timeout(value: [u8; 128]) -> Option<Duration> {
    let secs = u64::from_le_bytes([value[0], value[1], value[2], value[3], value[4], value[5], value[6], value[7]]);
    let micros = u32::from_le_bytes([value[8], value[9], value[10], value[11]]);
    let timeout = Duration::from_secs(secs).saturating_add(Duration::from_micros(micros as u64));
    if timeout.is_zero() { None } else { Some(timeout) }
}
