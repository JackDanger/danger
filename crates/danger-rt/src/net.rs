use std::collections::BTreeSet;
use std::hash::{Hash, Hasher};

use crate::oracle::Oracle;

pub const MAX_MAILBOX: usize = 32;

/// Every process's mailbox, as part of the model state.
///
/// The default discipline is pairwise FIFO: messages from one sender arrive in the order sent, and
/// messages from different senders may interleave arbitrarily. Under it a send is a left mover,
/// which is what lets the model fold a send into the step that precedes it. A native mailbox (one
/// FIFO queue per receiver) only produces behaviors the pairwise model also has.
///
/// Unordered mailboxes model a network that reorders everything: they hold a sorted multiset, so
/// two states with the same messages hash equal, and a receive may take any distinct message.
#[derive(PartialEq, Eq, Debug)]
pub struct Net<M> {
    pub boxes: Vec<Vec<(usize, M)>>,
    /// What claims about past messages read. Most models make none.
    pub history: Option<Box<History<M>>>,
}

impl<M: Clone> Clone for Net<M> {
    fn clone(&self) -> Self {
        Net { boxes: self.boxes.clone(), history: self.history.clone() }
    }

    /// Keeps the room that the mailboxes have.
    fn clone_from(&mut self, from: &Self) {
        self.boxes.clone_from(&from.boxes);
        self.history.clone_from(&from.history);
    }
}

impl<M: Hash> Hash for Net<M> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.boxes.hash(state);
        if let Some(history) = &self.history {
            history.hash(state);
        }
    }
}

/// The messages ever sent and ever received, each with its receiver and its sender.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct History<M> {
    sent: BTreeSet<(usize, usize, M)>,
    received: BTreeSet<(usize, usize, M)>,
}

const ANY_SENDER: usize = usize::MAX;

impl<M: Ord + Clone> Net<M> {
    pub fn new(processes: usize) -> Self {
        Net { boxes: vec![Vec::new(); processes], history: None }
    }

    /// A network that remembers the messages it is told to.
    pub fn remembering(processes: usize) -> Self {
        let history = History { sent: BTreeSet::new(), received: BTreeSet::new() };
        Net { history: Some(Box::new(history)), ..Net::new(processes) }
    }

    /// Remembers that `from` ran a `send` of `message` to `to`, whatever the network does with it.
    pub fn note_sent(&mut self, to: usize, from: usize, message: &M) {
        if let Some(history) = &mut self.history {
            history.sent.insert((to, from, message.clone()));
        }
    }

    pub fn note_received(&mut self, to: usize, from: usize, message: &M) {
        if let Some(history) = &mut self.history {
            history.received.insert((to, from, message.clone()));
        }
    }

    /// Each remembered message that was sent, as its receiver, its sender and itself.
    pub fn sent(&self) -> impl Iterator<Item = (usize, usize, &M)> {
        self.history.iter().flat_map(|h| &h.sent).map(|(to, from, m)| (*to, *from, m))
    }

    pub fn received(&self) -> impl Iterator<Item = (usize, usize, &M)> {
        self.history.iter().flat_map(|h| &h.received).map(|(to, from, m)| (*to, *from, m))
    }

    pub fn send(&mut self, to: usize, from: usize, message: M, unordered: bool) {
        let mailbox = &mut self.boxes[to];
        if mailbox.len() >= MAX_MAILBOX {
            // The step is over: the search reports the fault, and what it did is not read.
            crate::check::fault(format_args!("the mailbox of process {to} grew past {MAX_MAILBOX} messages: the model is unbounded"));
            return;
        }
        let entry = (if unordered { ANY_SENDER } else { from }, message);
        let at = if unordered {
            mailbox.partition_point(|m| m <= &entry)
        } else {
            mailbox.partition_point(|(sender, _)| *sender <= from)
        };
        mailbox.insert(at, entry);
    }

    /// Whether `receive` can take a message: some sender's first message that `wanted` accepts.
    pub fn has_eligible(&self, me: usize, wanted: impl Fn(&M) -> bool) -> bool {
        !self.eligible(me, &wanted).is_empty()
    }

    /// A selective receive. From each sender it may take only the first message that `wanted`
    /// accepts; messages it doesn't accept stay queued. With `timeout`, giving up (`None`) is
    /// always one of the choices, so `after` arms are explored even when a message is waiting.
    pub fn receive(&mut self, me: usize, wanted: impl Fn(&M) -> bool, timeout: bool, oracle: &mut Oracle) -> Option<(usize, M)> {
        let candidates = self.eligible(me, &wanted);
        let choices = candidates.len() + usize::from(timeout);
        let pick = if choices == 1 { 0 } else { oracle.choose(choices) };
        let (sender, message) = self.boxes[me].remove(*candidates.get(pick)?);
        oracle.received_from = (sender != ANY_SENDER).then_some(sender);
        Some((sender, message))
    }

    pub fn messages(&self, pid: usize) -> Vec<&M> {
        self.boxes[pid].iter().map(|(_, m)| m).collect()
    }

    fn eligible(&self, me: usize, wanted: &dyn Fn(&M) -> bool) -> Vec<usize> {
        let mailbox = &self.boxes[me];
        let mut found: Vec<usize> = Vec::new();
        for (i, (sender, message)) in mailbox.iter().enumerate() {
            if !wanted(message) {
                continue;
            }
            let duplicate = found.iter().any(|&j| {
                let (other_sender, other) = &mailbox[j];
                if *sender == ANY_SENDER {
                    *other_sender == ANY_SENDER && other == message
                } else {
                    other_sender == sender
                }
            });
            if !duplicate {
                found.push(i);
            }
        }
        found
    }
}

/// An effect that `--fine` atomicity defers to its own transition: the process performs its pending
/// effects, in order, before its next step.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Pending<M> {
    Send(usize, M),
    Unlock(usize),
}

impl<M: crate::check::rows::Words + Ord> crate::check::rows::Words for Net<M> {
    fn put(&self, out: &mut Vec<u64>) {
        self.boxes.put(out);
        self.history.put(out);
    }
    fn take(input: &mut crate::check::rows::Take<'_>) -> Option<Self> {
        Some(Net { boxes: crate::check::rows::Words::take(input)?, history: crate::check::rows::Words::take(input)? })
    }
}

impl<M: crate::check::rows::Words + Ord> crate::check::rows::Words for History<M> {
    fn put(&self, out: &mut Vec<u64>) {
        self.sent.put(out);
        self.received.put(out);
    }
    fn take(input: &mut crate::check::rows::Take<'_>) -> Option<Self> {
        Some(History { sent: crate::check::rows::Words::take(input)?, received: crate::check::rows::Words::take(input)? })
    }
}

impl<M: crate::check::rows::Words> crate::check::rows::Words for Pending<M> {
    fn put(&self, out: &mut Vec<u64>) {
        match self {
            Pending::Send(to, message) => {
                out.push(0);
                to.put(out);
                message.put(out);
            }
            Pending::Unlock(lock) => {
                out.push(1);
                lock.put(out);
            }
        }
    }
    fn take(input: &mut crate::check::rows::Take<'_>) -> Option<Self> {
        match input.word()? {
            0 => Some(Pending::Send(crate::check::rows::Words::take(input)?, crate::check::rows::Words::take(input)?)),
            1 => Some(Pending::Unlock(crate::check::rows::Words::take(input)?)),
            _ => None,
        }
    }
}
