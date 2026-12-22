// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The dialect's `finish` drops the future, so the future can't be linear.

pub struct Ticket(u8);

pub struct Holder {
    ticket: Ticket,
}

mod ported {
    #![dialect(Rust)]

    use super::{Holder, Ticket};
    use core::future::Future;
    use core::task::{Context, Poll};

    impl Future for Ticket {
        type Output = ();

        fn poll(&pin mut self, _: &mut Context<'_>) -> Poll<()> {
            Poll::Ready(())
        }
    }

    impl Future for Holder {
        type Output = ();

        fn poll(&pin mut self, _: &mut Context<'_>) -> Poll<()> {
            Poll::Ready(())
        }
    }
}
