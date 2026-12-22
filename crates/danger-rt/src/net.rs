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
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Net<M> {
    pub boxes: Vec<Vec<(usize, M)>>,
}

const ANY_SENDER: usize = usize::MAX;

impl<M: Ord + Clone> Net<M> {
    pub fn new(processes: usize) -> Self {
        Net { boxes: vec![Vec::new(); processes] }
    }

    pub fn send(&mut self, to: usize, from: usize, message: M, unordered: bool) {
        let mailbox = &mut self.boxes[to];
        if mailbox.len() >= MAX_MAILBOX {
            panic!("the mailbox of process {to} grew past {MAX_MAILBOX} messages: the model is unbounded");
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
