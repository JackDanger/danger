use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

/// A process that receives `M`: what `send to` takes, so a send is type-checked against the
/// receiver's mailbox.
pub struct Pid<M> {
    index: usize,
    message: PhantomData<fn() -> M>,
}

impl<M> Pid<M> {
    pub fn new(index: usize) -> Self {
        Pid { index, message: PhantomData }
    }

    pub fn index(self) -> usize {
        self.index
    }
}

impl<M> Clone for Pid<M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<M> Copy for Pid<M> {}

impl<M> PartialEq for Pid<M> {
    fn eq(&self, other: &Self) -> bool {
        self.index == other.index
    }
}

impl<M> Eq for Pid<M> {}

impl<M> PartialOrd for Pid<M> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<M> Ord for Pid<M> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.index.cmp(&other.index)
    }
}

impl<M> Hash for Pid<M> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.index.hash(state)
    }
}

impl<M> Default for Pid<M> {
    fn default() -> Self {
        Pid::new(0)
    }
}

impl<M> fmt::Debug for Pid<M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "pid {}", self.index)
    }
}

/// Who sent a message to a mailbox without `reply`: it compares and hashes, and cannot be sent to.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Sender(usize);

impl Sender {
    pub fn new(index: usize) -> Self {
        Sender(index)
    }
}

impl fmt::Debug for Sender {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "sender {}", self.0)
    }
}

/// The message type of a process without a mailbox: nothing can be sent to it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum NoMailbox {}

/// A `Result` held in a process's saved locals between steps, whose default is `Err` of the
/// default, so locals that hold a `cas` result can be taken and restored.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Outcome<T, E>(pub Result<T, E>);

impl<T, E: Default> Default for Outcome<T, E> {
    fn default() -> Self {
        Outcome(Err(E::default()))
    }
}
