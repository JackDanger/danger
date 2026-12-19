use crate::oracle::Oracle;

pub const MAX_MAILBOX: usize = 32;

/// Every process's mailbox, as part of the model state.
///
/// FIFO mailboxes keep send order. Unordered mailboxes model a network that reorders: they are kept
/// sorted so two states holding the same multiset of messages hash equal, and a receive may take
/// any distinct message.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Net<M> {
    pub boxes: Vec<Vec<M>>,
}

impl<M: Ord + Clone> Net<M> {
    pub fn new(processes: usize) -> Self {
        Net { boxes: vec![Vec::new(); processes] }
    }

    pub fn send(&mut self, to: usize, message: M, unordered: bool) {
        let mailbox = &mut self.boxes[to];
        if mailbox.len() >= MAX_MAILBOX {
            panic!("mailbox of process {to} grew past {MAX_MAILBOX} messages: the model is unbounded");
        }
        if unordered {
            let at = mailbox.partition_point(|m| m <= &message);
            mailbox.insert(at, message);
        } else {
            mailbox.push(message);
        }
    }

    pub fn has_message(&self, me: usize) -> bool {
        !self.boxes[me].is_empty()
    }

    pub fn receive(&mut self, me: usize, unordered: bool, oracle: &mut Oracle) -> M {
        let distinct = self.distinct_positions(me, unordered);
        let pick = if distinct.len() == 1 { 0 } else { oracle.choose(distinct.len()) };
        self.boxes[me].remove(distinct[pick])
    }

    pub fn receive_or_timeout(&mut self, me: usize, unordered: bool, oracle: &mut Oracle) -> Option<M> {
        let distinct = self.distinct_positions(me, unordered);
        let pick = oracle.choose(distinct.len() + 1);
        distinct.get(pick).map(|&at| self.boxes[me].remove(at))
    }

    fn distinct_positions(&self, me: usize, unordered: bool) -> Vec<usize> {
        let mailbox = &self.boxes[me];
        if mailbox.is_empty() {
            return Vec::new();
        }
        if !unordered {
            return vec![0];
        }
        (0..mailbox.len()).filter(|&i| i == 0 || mailbox[i] != mailbox[i - 1]).collect()
    }
}
