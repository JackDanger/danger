// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each poll of these ends, though their loops needn't.

use core::future::Future;
use core::task::{Context, Poll};

#[derive(Drop)]
pub struct Pause {
    pub waits: bool,
}

impl Future for Pause {
    type Output = ();

    ghost suspends = { λ it. it.waits };

    #[total]
    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
        if self.waits {
            self.waits = false;
            return Poll::Pending;
        }
        Poll::Ready(())
    }

    #[total]
    fn finish(pin self) {}
}

#[total]
pub async fn forever() {
    loop {
        Pause { waits: true }.await;
        Pause { waits: false }.await;
    }
}

/// Its measure falls only in the turns that don't suspend.
#[total]
pub async fn now_and_then(mut is_rested: bool) {
    loop {
        if is_rested {
            is_rested = false;
        } else {
            Pause { waits: true }.await;
            is_rested = true;
        }
    }
}

/// The inner loop still needs its own measure.
#[total]
pub async fn nested() {
    loop {
        Pause { waits: true }.await;
        let mut is_first = true;
        while is_first {
            Pause { waits: false }.await;
            is_first = false;
        }
    }
}
