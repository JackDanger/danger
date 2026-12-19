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

    pub fn has_message(&self, me: usize) -> bool {
        !self.boxes[me].is_empty()
    }

    pub fn receive(&mut self, me: usize, oracle: &mut Oracle) -> M {
        let candidates = self.candidates(me);
        let pick = if candidates.len() == 1 { 0 } else { oracle.choose(candidates.len()) };
        let (sender, message) = self.boxes[me].remove(candidates[pick]);
        oracle.received_from = (sender != ANY_SENDER).then_some(sender);
        message
    }

    pub fn receive_or_timeout(&mut self, me: usize, oracle: &mut Oracle) -> Option<M> {
        let candidates = self.candidates(me);
        let pick = oracle.choose(candidates.len() + 1);
        let (sender, message) = self.boxes[me].remove(*candidates.get(pick)?);
        oracle.received_from = (sender != ANY_SENDER).then_some(sender);
        Some(message)
    }

    pub fn messages(&self, pid: usize) -> Vec<&M> {
        self.boxes[pid].iter().map(|(_, m)| m).collect()
    }

    fn candidates(&self, me: usize) -> Vec<usize> {
        let mailbox = &self.boxes[me];
        (0..mailbox.len())
            .filter(|&i| {
                i == 0 || {
                    let (sender, message) = &mailbox[i];
                    let (previous_sender, previous) = &mailbox[i - 1];
                    if *sender == ANY_SENDER {
                        message != previous
                    } else {
                        sender != previous_sender
                    }
                }
            })
            .collect()
    }
}

/// An effect that `--fine` atomicity defers to its own transition: the process performs its pending
/// effects, in order, before its next step.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Pending<M> {
    Send(usize, M),
    Unlock(usize),
}
