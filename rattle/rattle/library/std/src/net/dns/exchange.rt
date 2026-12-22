// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sending the questions, over UDP and then over TCP if an answer is too long.

use core::time::Duration;
use crate::io::{self, ErrorKind, Read, Write};
use crate::net::dns::Resolver;
use crate::net::dns::message::{Answer, IPV4, IPV6, Name, answer_to};
use crate::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpStream, UdpSocket};
use crate::os::fd::checked;
use crate::os::linux;
use crate::slice::ToVec;
use crate::time::Instant;
use crate::vec;
use crate::vec::Vec;

/// A server sends no more in a datagram unless it is asked to.
const DATAGRAM_BYTES: usize = 512;

const LONGEST_WAIT: Duration = Duration::from_secs(3600);

const NO_SUCH_FAMILY: i32 = 97;
const NO_SUCH_ADDRESS: i32 = 99;

pub(super) enum Outcome {
    Found(Vec<IpAddr>),
    Absent,
    ServerFailure,
    Unanswered,
}

/// A question is settled by the first server that answers it.
struct Question {
    message: Vec<u8>,
    addresses: Option<Vec<IpAddr>>,
    had_server_failure: bool,
    /// For the server that is being asked.
    is_waiting: bool,
}

/// An error here is this machine's own. A server that refuses or can't be reached only counts as silent.
#[partial]
#[never_panics]
#[unconfined]
pub(super) fn ask(resolver: &Resolver, name: &Name) -> io::Result<Outcome> {
    let [a, b, c, d] = random_bytes()?;
    let mut questions = [Question::new(name, [a, b], IPV4), Question::new(name, [c, d], IPV6)];
    for _ in 0..resolver.attempts {
        ask_each(resolver, &mut questions)?;
    }
    let [first, second] = questions;
    Ok(outcome(first, second))
}

#[partial]
#[never_panics]
#[unconfined]
fn ask_each(resolver: &Resolver, questions: &mut [Question; 2]) -> io::Result<()> {
    for server in resolver.servers.iter() {
        if !is_answered(questions) && let Some(socket) = open(*server)? {
            let start = Instant::try_now()?;
            let deadline = start.checked_add(resolver.timeout.min(LONGEST_WAIT)).unwrap_or(start);
            ask_server(&socket, *server, deadline, questions);
        }
    }
    Ok(())
}

/// Some servers drop one of the two questions, so what one has found doesn't wait for the others.
#[partial]
#[never_panics]
fn is_answered(questions: &[Question; 2]) -> bool {
    questions.iter().all(|it| it.addresses.is_some()) || questions.iter().any(|it| it.has_found())
}

#[partial]
#[never_panics]
fn outcome(mut first: Question, mut second: Question) -> Outcome {
    let is_settled = first.addresses.is_some() && second.addresses.is_some();
    let mut found = first.addresses.take().unwrap_or_default();
    found.append(&mut second.addresses.take().unwrap_or_default());
    if !found.is_empty() {
        Outcome::Found(found)
    } else if is_settled {
        Outcome::Absent
    } else if first.had_server_failure || second.had_server_failure {
        Outcome::ServerFailure
    } else {
        Outcome::Unanswered
    }
}

/// An id that can't be guessed makes an answer hard to forge.
#[partial]
#[never_panics]
#[unconfined]
fn random_bytes() -> io::Result<[u8; 4]> {
    let mut bytes = [0; 4];
    loop {
        match checked(linux::getrandom(&mut bytes, 0)) {
            Ok(4) => return Ok(bytes),
            Ok(_) => {}
            Err(error) => error.unless_interrupted()?,
        }
    }
}

/// Linux picks the port at random. `None` if this machine lacks the server's version of IP.
#[partial]
#[never_panics]
#[unconfined]
fn open(server: SocketAddr) -> io::Result<Option<UdpSocket>> {
    let any = if server.is_ipv4() { IpAddr::V4(Ipv4Addr::UNSPECIFIED) } else { IpAddr::V6(Ipv6Addr::UNSPECIFIED) };
    match UdpSocket::bind(SocketAddr::new(any, 0)) {
        Ok(socket) => Ok(Some(socket)),
        Err(error) if matches!(error.raw_os_error(), Some(NO_SUCH_FAMILY | NO_SUCH_ADDRESS)) => Ok(None),
        Err(error) => Err(error),
    }
}

/// Sends each open question, and waits until this server has replied to them all or its time is up.
#[partial]
#[never_panics]
#[unconfined]
fn ask_server(socket: &UdpSocket, server: SocketAddr, deadline: Instant, questions: &mut [Question; 2]) {
    if socket.connect(server).is_err() {
        return;
    }
    for question in questions.iter_mut() {
        question.is_waiting = question.addresses.is_none() && socket.send(question.message.as_slice()).is_ok();
    }

    let mut buffer = [0; DATAGRAM_BYTES];
    while questions.iter().any(|question| question.is_waiting) {
        let Some(reply) = receive(socket, &mut buffer, deadline) else { return };
        for question in questions.iter_mut() {
            question.hear(reply, server, deadline);
        }
    }
}

#[partial]
#[never_panics]
#[unconfined]
fn receive<'a>(socket: &UdpSocket, buffer: &'a mut [u8], deadline: Instant) -> Option<&'a [u8]> {
    loop {
        socket.set_read_timeout(Some(time_left(deadline)?)).ok()?;
        match socket.recv(buffer) {
            Ok(count) => return buffer.get(..count),
            Err(error) if error.kind() == ErrorKind::Interrupted => {}
            Err(_) => return None,
        }
    }
}

#[partial]
#[never_panics]
#[unconfined]
fn time_left(deadline: Instant) -> Option<Duration> {
    deadline.checked_duration_since(Instant::try_now().ok()?).filter(|left| !left.is_zero())
}

impl Question {
    fn new(name: &Name, id: [u8; 2], kind: u16) -> Question {
        let message = name.question(u16::from_le_bytes(id), kind);
        Question { message, addresses: None, had_server_failure: false, is_waiting: false }
    }

    fn has_found(&self) -> bool {
        matches!(&self.addresses, Some(addresses) if !addresses.is_empty())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn hear(&mut self, reply: &[u8], server: SocketAddr, deadline: Instant) {
        if !self.is_waiting {
            return;
        }
        let Some(answer) = answer_to(self.message.as_slice(), reply) else { return };
        self.is_waiting = false;

        let answer = match answer {
            Answer::Truncated => over_stream(self.message.as_slice(), server, deadline),
            answer => Some(answer),
        };
        match answer {
            Some(Answer::Addresses(addresses)) => self.addresses = Some(addresses),
            Some(Answer::NoSuchName) => self.addresses = Some(Vec::new()),
            Some(Answer::ServerFailure) => self.had_server_failure = true,
            Some(Answer::Truncated | Answer::Failed) | None => {}
        }
    }
}

/// On a stream, each message comes after its length.
#[partial]
#[never_panics]
#[unconfined]
fn over_stream(question: &[u8], server: SocketAddr, deadline: Instant) -> Option<Answer> {
    let mut stream = TcpStream::connect_timeout(&server, time_left(deadline)?).ok()?;
    let mut request = (question.len() as u16).to_be_bytes().to_vec();
    request.extend_from_slice(question);
    stream.set_write_timeout(Some(time_left(deadline)?)).ok()?;
    stream.write_all(request.as_slice()).ok()?;

    let mut length = [0; 2];
    fill(&mut stream, &mut length, deadline)?;
    let mut message = vec![0; u16::from_be_bytes(length) as usize];
    fill(&mut stream, message.as_mut_slice(), deadline)?;
    answer_to(question, message.as_slice())
}

#[partial]
#[never_panics]
#[unconfined]
fn fill(stream: &mut TcpStream, buffer: &mut [u8], deadline: Instant) -> Option<()> {
    let mut filled = 0;
    while filled < buffer.len() {
        stream.set_read_timeout(Some(time_left(deadline)?)).ok()?;
        match stream.read(buffer.get_mut(filled..)?) {
            Ok(0) => return None,
            Ok(count) => filled = filled.saturating_add(count),
            Err(error) if error.kind() == ErrorKind::Interrupted => {}
            Err(_) => return None,
        }
    }
    Some(())
}
