// Modified by Anthropic, 2026-12-14

use core::lang::rust;
use crate::error::Error;
use crate::fmt::{self, Debug, Display, Formatter};

// ---- Sending

/// The receiver is gone, so here is the message.
#[derive(Clone, Copy, Drop, PartialEq, Eq, rust::LoosePartialEq, rust::LooseEq)]
pub struct SendError<T>(pub T);

impl<T> Debug for SendError<T> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("SendError").finish_non_exhaustive()
    }
}

impl<T> Display for SendError<T> {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad_message("sending on a closed channel")
    }
}

impl<T> Error for SendError<T> {}

#[derive(Clone, Copy, Drop, PartialEq, Eq, rust::LoosePartialEq, rust::LooseEq)]
pub enum TrySendError<T> {
    Full(T),
    Disconnected(T),
}

impl<T> Debug for TrySendError<T> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            TrySendError::Full(_) => "TrySendError::Full(..)",
            TrySendError::Disconnected(_) => "TrySendError::Disconnected(..)",
        })
    }
}

impl<T> Display for TrySendError<T> {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad_message(match self {
            TrySendError::Full(_) => "sending on a full channel",
            TrySendError::Disconnected(_) => "sending on a closed channel",
        })
    }
}

impl<T> Error for TrySendError<T> {}

impl<T> From<SendError<T>> for TrySendError<T> {
    fn from(error: SendError<T>) -> Self {
        TrySendError::Disconnected(error.0)
    }
}

// ---- Receiving

/// The channel is empty, and every sender is gone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecvError;

impl Display for RecvError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad_message("receiving on a closed channel")
    }
}

impl Error for RecvError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TryRecvError {
    Empty,
    Disconnected,
}

impl Display for TryRecvError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad_message(match self {
            TryRecvError::Empty => "receiving on an empty channel",
            TryRecvError::Disconnected => "receiving on a closed channel",
        })
    }
}

impl Error for TryRecvError {}

impl From<RecvError> for TryRecvError {
    fn from(_: RecvError) -> Self {
        TryRecvError::Disconnected
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecvTimeoutError {
    Timeout,
    Disconnected,
}

impl Display for RecvTimeoutError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad_message(match self {
            RecvTimeoutError::Timeout => "timed out waiting on channel",
            RecvTimeoutError::Disconnected => "channel is empty and sending half is closed",
        })
    }
}

impl Error for RecvTimeoutError {}

impl From<RecvError> for RecvTimeoutError {
    fn from(_: RecvError) -> Self {
        RecvTimeoutError::Disconnected
    }
}
