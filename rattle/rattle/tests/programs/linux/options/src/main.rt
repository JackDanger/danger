//! The options that only `std::os::linux` has. Their defaults and least values tell them apart.

#![dialect(Rust)]

use std::os::linux;

/// It gives the answer, the value's size, and its first two bytes as a number.
macro_rules! get {
    ($socket:expr, $call:ident, $level:expr, $option:expr) => {{
        let mut value = [0; 128];
        let mut size = [128, 0, 0, 0];
        let answer = linux::$call($socket, $level, $option, &mut value, &mut size);
        (answer, size[0], u16::from_le_bytes([value[0], value[1]]))
    }};
}

macro_rules! test {
    ($name:ident, $get:ident, $set:ident, $level:expr, $option:expr) => {
        fn $name(socket: u32) {
            let before = get!(socket, $get, $level, $option);
            let answer = linux::$set(socket, $level, $option, Some(&[3, 0, 0, 0]), 4);
            println!("{before:?} {answer} {:?}", get!(socket, $get, $level, $option));
        }
    };
}

test!(reuse_port, getsockopt_reuseport, setsockopt_reuseport, 1, 15);
test!(idle_time, getsockopt_keepidle, setsockopt_keepidle, 6, 4);
test!(probe_interval, getsockopt_keepintvl, setsockopt_keepintvl, 6, 5);
test!(probe_count, getsockopt_keepcnt, setsockopt_keepcnt, 6, 6);
test!(hops, getsockopt_ipv6_unicast_hops, setsockopt_ipv6_unicast_hops, 41, 16);
test!(group_hops, getsockopt_ipv6_multicast_hops, setsockopt_ipv6_multicast_hops, 41, 18);
test!(only_v6, getsockopt_ipv6_v6only, setsockopt_ipv6_v6only, 41, 26);

fn least_buffers(socket: u32) {
    linux::setsockopt_sndbuf(socket, 1, 7, Some(&[0, 0, 0, 0]), 4);
    linux::setsockopt_rcvbuf(socket, 1, 8, Some(&[0, 0, 0, 0]), 4);
    let sending = get!(socket, getsockopt_sndbuf, 1, 7);
    let receiving = get!(socket, getsockopt_rcvbuf, 1, 8);
    println!("{sending:?} {receiving:?}");
}

fn descriptor(answer: isize) -> u32 {
    u32::try_from(answer).unwrap_or(u32::MAX)
}

/// It binds port 4000 on every address.
fn bind_v6(socket: u32) -> isize {
    let mut address = [0; 28];
    address[0] = 10;
    address[2] = 0x0f;
    address[3] = 0xa0;
    linux::bind(socket, Some(&address), 28)
}

/// Two sockets share a port, and leave it free for IPv4.
fn share_a_port() {
    let first = descriptor(linux::socket(10, 2, 0));
    let second = descriptor(linux::socket(10, 2, 0));
    reuse_port(first);
    only_v6(first);
    only_v6(second);
    println!("{} {}", bind_v6(first), bind_v6(second));

    reuse_port(second);
    println!("{} {}", bind_v6(second), std::net::UdpSocket::bind("0.0.0.0:4000").is_ok());
}

fn main() {
    let stream = descriptor(linux::socket(10, 1, 0));
    println!("{:?}", get!(stream, getsockopt_linger, 1, 13));
    idle_time(stream);
    probe_interval(stream);
    probe_count(stream);
    hops(stream);
    least_buffers(stream);

    group_hops(descriptor(linux::socket(10, 2, 0)));
    share_a_port();
}
