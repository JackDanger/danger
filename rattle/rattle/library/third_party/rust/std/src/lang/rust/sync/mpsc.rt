// Modified by Anthropic, 2026-12-14

//! Channels with any number of senders and one receiver.

mod channel;
mod errors;
mod signal;

pub use errors::{RecvError, RecvTimeoutError, SendError, TryRecvError, TrySendError};

use core::cell::RefCell;
use core::time::Duration;
use crate::collections::VecDeque;
use crate::fmt::{self, Debug, Formatter};
use crate::sync::Arc;
use channel::{Channel, Missing, UNBOUNDED};

/// A channel whose senders never wait.
pub fn channel<T>() -> (Sender<T>, Receiver<T>) {
    let (sender, receiver) = sync_channel(UNBOUNDED);
    (Sender(sender), receiver)
}

/// A channel that holds at most `bound` messages. With 0, each sender waits for the receiver.
pub fn sync_channel<T>(bound: usize) -> (SyncSender<T>, Receiver<T>) {
    let channel = Arc::new(Channel::new(bound));
    (SyncSender(channel.clone()), Receiver { channel, batch: RefCell::new(VecDeque::new()) })
}

// ---- Sending

pub struct Sender<T>(SyncSender<T>);

impl<T: Drop> Drop for Sender<T> {
    #[partial]
    fn drop(&mut self);
}

impl<T: Drop> Sender<T> {
    /// The message comes back if the receiver is gone.
    #[partial]
    pub fn send(&self, message: T) -> Result<(), SendError<T>> {
        self.0.send(message)
    }
}

impl<T> Clone for Sender<T> {
    #[partial]
    fn clone(&self) -> Sender<T> {
        Sender(self.0.clone())
    }
}

pub struct SyncSender<T>(Arc<Channel<T>>);

impl<T: Drop> SyncSender<T> {
    /// Waits for room. The message comes back if the receiver goes first.
    #[partial]
    pub fn send(&self, message: T) -> Result<(), SendError<T>> {
        self.0.send(message)
    }

    #[partial]
    pub fn try_send(&self, message: T) -> Result<(), TrySendError<T>> {
        self.0.try_send(message)
    }
}

impl<T> Clone for SyncSender<T> {
    #[partial]
    fn clone(&self) -> SyncSender<T> {
        let channel = self.0.clone();
        channel.add_sender();
        SyncSender(channel)
    }
}

impl<T: Drop> Drop for SyncSender<T> {
    #[partial]
    fn drop(&mut self) {
        self.0.remove_sender();
    }
}

// ---- Receiving

pub struct Receiver<T> {
    channel: Arc<Channel<T>>,
    /// The oldest messages. It takes all that there are at once, so that it seldom needs the lock.
    batch: RefCell<VecDeque<T>>,
}

impl<T: Drop> Receiver<T> {
    /// Waits for a message. It fails once there is none and every sender is gone.
    #[partial]
    pub fn recv(&self) -> Result<T, RecvError> {
        loop {
            match self.take(true) {
                Ok(message) => return Ok(message),
                Err(Missing::ForNow(seen)) => self.channel.arrivals.wait(seen),
                Err(Missing::ForGood) => return Err(RecvError),
            }
        }
    }

    #[partial]
    pub fn try_recv(&self) -> Result<T, TryRecvError> {
        match self.take(false) {
            Ok(message) => Ok(message),
            Err(Missing::ForNow(_)) => Err(TryRecvError::Empty),
            Err(Missing::ForGood) => Err(TryRecvError::Disconnected),
        }
    }

    #[partial]
    #[unconfined]
    pub fn recv_timeout(&self, timeout: Duration) -> Result<T, RecvTimeoutError> {
        match self.take(true) {
            Ok(message) => return Ok(message),
            Err(Missing::ForNow(seen)) => self.channel.arrivals.wait_timeout(seen, timeout),
            Err(Missing::ForGood) => {}
        }
        match self.take(false) {
            Ok(message) => Ok(message),
            Err(Missing::ForNow(_)) => Err(RecvTimeoutError::Timeout),
            Err(Missing::ForGood) => Err(RecvTimeoutError::Disconnected),
        }
    }

    #[inline]
    #[partial]
    fn take(&self, will_wait: bool) -> Result<T, Missing> {
        self.channel.take(&mut *self.batch.borrow_mut(), will_wait)
    }
}

impl<T> Receiver<T> {
    /// It waits for each message, and ends when every sender is gone.
    pub fn iter(&self) -> Iter<'_, T> {
        Iter { rx: self }
    }

    /// The messages that need no wait.
    pub fn try_iter(&self) -> TryIter<'_, T> {
        TryIter { rx: self }
    }
}

/// This drops the messages that were never received, oldest first.
impl<T: Drop> Drop for Receiver<T> {
    #[partial]
    fn drop(&mut self) {
        let _later = self.channel.remove_receiver();
        self.batch.get_mut().clear();
    }
}

// ---- Iterators

#[derive(Drop)]
pub struct Iter<'a, T> {
    rx: &'a Receiver<T>,
}

impl<T: Drop> Iterator for Iter<'_, T> {
    type Item = T;

    #[partial]
    fn next(&mut self) -> Option<T> {
        self.rx.recv().ok()
    }
}

#[derive(Drop)]
pub struct TryIter<'a, T> {
    rx: &'a Receiver<T>,
}

impl<T: Drop> Iterator for TryIter<'_, T> {
    type Item = T;

    #[partial]
    fn next(&mut self) -> Option<T> {
        self.rx.try_recv().ok()
    }
}

pub struct IntoIter<T> {
    rx: Receiver<T>,
}

impl<T: Drop> Drop for IntoIter<T> {
    #[partial]
    fn drop(&mut self);
}

impl<T: Drop> Iterator for IntoIter<T> {
    type Item = T;

    #[partial]
    fn next(&mut self) -> Option<T> {
        self.rx.recv().ok()
    }
}

impl<'a, T: Drop> IntoIterator for &'a Receiver<T> {
    type Item = T;
    type IntoIter = Iter<'a, T>;

    fn into_iter(self) -> Iter<'a, T> {
        self.iter()
    }
}

impl<T: Drop> IntoIterator for Receiver<T> {
    type Item = T;
    type IntoIter = IntoIter<T>;

    fn into_iter(self) -> IntoIter<T> {
        IntoIter { rx: self }
    }
}

// ---- Debug

macro_rules! shown_by_name {
    ($($End:ident)*) => {$(
        impl<T> Debug for $End<T> {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                f.debug_struct(stringify!($End)).finish_non_exhaustive()
            }
        }
    )*};
}

shown_by_name!(Sender SyncSender Receiver);

macro_rules! shown_with_receiver {
    ($($Name:ident $type:ty),*) => {$(
        impl<T: Debug> Debug for $type {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                f.debug_struct(stringify!($Name)).field("rx", &self.rx).finish()
            }
        }
    )*};
}

shown_with_receiver!(Iter Iter<'_, T>, TryIter TryIter<'_, T>, IntoIter IntoIter<T>);
