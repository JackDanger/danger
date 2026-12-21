//! Raw calls on a connection, and a thread's name. Their defaults and effects tell them apart.

#![dialect(Rust)]

use std::io::{self, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::fd::AsRawFd;
use std::os::linux;

const SOL_SOCKET: u32 = 1;
const SO_LINGER: u32 = 13;
const SOL_TCP: u32 = 6;
const TCP_INFO: u32 = 11;
const TIOCOUTQ: u32 = 0x5411;
const PR_SET_NAME: u32 = 15;
const PR_GET_NAME: u32 = 16;

macro_rules! get {
    ($socket:expr, $call:ident, $option:expr) => {{
        let mut value = [0; 128];
        let answer = linux::$call($socket, SOL_TCP, $option, &mut value, &mut [128, 0, 0, 0]);
        (answer, u32::from_le_bytes([value[0], value[1], value[2], value[3]]))
    }};
}

macro_rules! setter {
    ($name:ident, $get:ident, $set:ident, $option:expr) => {
        fn $name(stream: &TcpStream, value: u32) {
            let socket = descriptor(stream);
            let before = get!(socket, $get, $option);
            let answer = linux::$set(socket, SOL_TCP, $option, Some(&value.to_le_bytes()), 4);
            println!("{before:?} {answer} {:?}", get!(socket, $get, $option));
        }
    };
}

setter!(set_quick_ack, getsockopt_quickack, setsockopt_quickack, 12);
setter!(set_user_timeout, getsockopt_user_timeout, setsockopt_user_timeout, 18);
setter!(set_rto_max_ms, getsockopt_rto_max_ms, setsockopt_rto_max_ms, 44);
setter!(set_rto_min_us, getsockopt_rto_min_us, setsockopt_rto_min_us, 45);

fn descriptor(stream: &TcpStream) -> u32 {
    u32::try_from(stream.as_raw_fd()).unwrap_or(u32::MAX)
}

fn connect() -> io::Result<(TcpStream, TcpStream)> {
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let client = TcpStream::connect(listener.local_addr()?)?;
    let (server, _) = listener.accept()?;
    Ok((client, server))
}

fn tune() -> io::Result<()> {
    let (client, _server) = connect()?;
    set_quick_ack(&client, 0);
    set_user_timeout(&client, 100_000);
    set_user_timeout(&client, u32::MAX);
    set_rto_max_ms(&client, 1000);
    set_rto_min_us(&client, 100_000);
    Ok(())
}

/// The state is the first byte, and the count of bytes received starts at byte 128.
fn inspect() -> io::Result<()> {
    let (mut client, mut server) = connect()?;
    client.write_all(b"hello")?;
    server.read_exact(&mut [0; 5])?;

    let mut info = [0; 512];
    let mut size = [0, 2, 0, 0];
    let answer =
        linux::getsockopt_tcp_info(descriptor(&server), SOL_TCP, TCP_INFO, &mut info, &mut size);
    let is_whole = u32::from_le_bytes(size) < 512;
    println!("{answer} state {}, received {}, whole {is_whole}", info[0], info[128]);
    Ok(())
}

fn has_queued_bytes(stream: &TcpStream) -> bool {
    let socket = descriptor(stream);
    let mut count = [0; 4];
    socket <= 0x7fff_ffff
        && linux::ioctl_tiocoutq(socket, TIOCOUTQ, &mut count) == 0
        && u32::from_le_bytes(count) > 0
}

fn write_until_error(stream: &mut TcpStream) -> io::ErrorKind {
    loop {
        if let Err(error) = stream.write(&[0; 4096]) {
            return error.kind();
        }
    }
}

/// The server never reads.
fn stall() -> io::Result<()> {
    let (mut client, _server) = connect()?;
    println!("{}", has_queued_bytes(&client));

    client.set_nonblocking(true)?;
    println!("{:?} {}", write_until_error(&mut client), has_queued_bytes(&client));
    Ok(())
}

fn close(abruptly: bool) -> io::Result<()> {
    let (client, mut server) = connect()?;
    let socket = descriptor(&client);
    let mut answer =
        linux::setsockopt_linger(socket, SOL_SOCKET, SO_LINGER, &[1, 0, 0, 0, 0, 0, 0, 0], 8);
    if !abruptly {
        answer =
            linux::setsockopt_linger(socket, SOL_SOCKET, SO_LINGER, &[0, 0, 0, 0, 9, 0, 0, 0], 8);
    }

    drop(client);
    match server.read(&mut [0]) {
        Ok(count) => println!("{answer} {count}"),
        Err(error) => println!("{answer} {:?}", error.kind()),
    }
    Ok(())
}

fn rename() {
    let mut name = [0; 16];
    let answer = linux::prctl_set_name(PR_SET_NAME, b"fifteen letters\0");
    print!("{answer} {} ", linux::prctl_get_name(PR_GET_NAME, &mut name));
    println!("{}", &name == b"fifteen letters\0");
}

fn main() -> io::Result<()> {
    tune()?;
    inspect()?;
    stall()?;
    close(true)?;
    close(false)?;
    rename();
    Ok(())
}
