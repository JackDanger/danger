// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reference to a future is a future, which polls the one that it borrows and leaves it with its owner.

use crate::future::{DynFuture, Future};
use crate::object::PinDyn;
use crate::task::{Context, Poll};

impl<'a, level m, F: Future<m> + Unpin> Future<m> for &'a mut F {
    type Output = F::Output;

    ghost reaches = {
        λ start now result. F-Future.reaches start.old now.old result × Lift {0, m} (now.new ≡ start.new)
    };
    ghost finished = { λ it. Lift {0, m} (it.new ≡ it.old) };
    ghost suspends = { λ it. F-Future.suspends it.old };

    #[inline]
    fn poll(&pin mut self, context: &mut Context<'_>) -> Poll<F::Output> {
        F::poll(&pin mut **self, context)
    }

    fn finish(pin self) {}
}

impl<'a, level m, F: Future<m>> Future<m> for &'a pin mut F {
    type Output = F::Output;

    ghost reaches = {
        λ start now result. F-Future.reaches start.old now.old result × Lift {0, m} (now.new ≡ start.new)
    };
    ghost finished = { λ it. Lift {0, m} (it.new ≡ it.old) };
    ghost suspends = { λ it. F-Future.suspends it.old };

    #[inline]
    fn poll(&pin mut self, context: &mut Context<'_>) -> Poll<F::Output> {
        F::poll(&pin mut **self, context)
    }

    fn finish(pin self) {}
}

impl<D: DynFuture> Future for PinDyn<'_, D> {
    type Output = D::Output;

    #[partial]
    #[inline]
    fn poll(&pin mut self, context: &mut Context<'_>) -> Poll<D::Output> {
        D::poll((*self).as_mut(), context)
    }

    fn finish(pin self) {}
}
