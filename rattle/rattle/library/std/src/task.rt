// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an executor and a future say to each other, and wakers that own their task.

mod raw;

pub use core::task::{Context, Poll, Task, Waker, ready};
pub use raw::{FromRawWaker, RawWaker, RawWakerVTable};

use crate::sync::Arc;

pub trait Wake {
    fn wake(self: Arc<Self>);

    #[partial]
    fn wake_by_ref(self: &Arc<Self>) {
        Arc::clone(self).wake();
    }
}

impl<W: Wake + Drop + Send + Sync + 'static> From<Arc<W>> for Waker {
    #[partial]
    fn from(task: Arc<W>) -> Waker {
        Waker::new(Shared(Some(task)))
    }
}

/// It is empty only between `wake` and its drop.
#[derive(Drop)]
struct Shared<W>(Option<Arc<W>>);

impl<W: Wake + Drop + Send + Sync + 'static> Task for Shared<W> {
    #[partial]
    fn wake_by_ref(&self) {
        if let Some(task) = &self.0 {
            task.wake_by_ref();
        }
    }

    #[partial]
    fn waker(&self) -> Waker {
        Waker::new(Shared(self.0.clone()))
    }

    #[partial]
    fn wake(&mut self) {
        if let Some(task) = self.0.take() {
            task.wake();
        }
    }

    /// The byte before the value is in this task's block, where nothing else can point. The value's own address
    /// is past the block if it has no size.
    fn id(&self) -> usize {
        match &self.0 {
            Some(task) => Arc::as_ptr(task).addr().wrapping_sub(1),
            None => 0,
        }
    }
}
