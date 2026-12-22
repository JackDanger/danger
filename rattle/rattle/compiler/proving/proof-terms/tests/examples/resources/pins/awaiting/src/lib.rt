// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pinned struct's fields, in a future that keeps the struct or its `&pin mut`.

pub trait Touch {
    fn touch(&pin mut self);
}

#[derive(Drop)]
pub struct Counted<T> {
    pin inner: T,
    count: u8,
}

async fn pause() {}

async fn touch_later<T: Touch>(inner: &pin mut T, count: &mut u8) {
    pause().await;
    inner.touch();
    *count = 0;
}

impl<T: Touch> Counted<T> {
    async fn set(&pin mut self) -> u8
        ensures { result ≡ 1 }
    {
        self.count = 1;
        pause().await;
        self.count
    }

    async fn reborrows(&pin mut self) {
        pause().await;
        let again = &pin mut *self;
        again.count = 1;
    }

    /// The frame still saves `self` once it is given up.
    async fn outlasts(&pin mut self) {
        pause().await;
        let inner = &pin mut self.inner;
        pause().await;
        inner.touch();
    }

    /// Both fields are lent while it waits.
    async fn lends(&pin mut self) {
        while self.count != 0 {
            touch_later(&pin mut self.inner, &mut self.count).await;
        }
    }
}

async fn of_a_local<T: Touch + Drop>(inner: T) -> u8 {
    let pin mut counted = Counted { inner, count: 0 };
    counted.set().await;
    touch_later(&pin mut counted.inner, &mut counted.count).await;
    counted.count
}

async fn through_a_reference() {
    let mut inner = pause();
    (&pin mut inner).await;
}

fn send<F: Send + Drop>(_: F) {}

fn sends<T: Touch + Drop + Send>(counted: &pin mut Counted<T>, inner: T) {
    send(counted.lends());
    send(of_a_local(inner));
}
