// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The environment, standard input, sockets and sleeping, under the limits in `specs/Allows.antt`.

/// This makes no system call.
mod quiet {
    pub fn is_asked() -> bool {
        std::env::args().len() > 1 && std::env::var("ALLOWING").is_ok()
    }
}

mod echoing {
    use std::io::{self, BufWriter, Write};

    #[unconfined]
    pub fn echo() -> io::Result<()> {
        let mut line = String::new();
        io::stdin().read_line(&mut line)?;
        BufWriter::new(io::stdout()).write_all(line.as_bytes())
    }
}

mod greeting {
    use std::io::{self, Write};
    use std::net::{SocketAddr, TcpStream};

    #[unconfined]
    pub fn greet(port: u16) -> io::Result<()> {
        TcpStream::connect(SocketAddr::from(([127, 0, 0, 1], port)))?.write_all("hello\n".as_bytes())
    }
}

mod resting {
    #[unconfined]
    pub fn rest() {
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
}

#[unconfined]
fn main() -> u8 {
    if quiet::is_asked() && echoing::echo().is_ok() && greeting::greet(7).is_ok() {
        resting::rest();
    }
    42
}
