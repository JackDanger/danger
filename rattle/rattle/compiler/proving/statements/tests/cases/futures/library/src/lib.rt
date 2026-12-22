// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! As much of a core library as an `async fn` needs.

#[lang = "prelude"]
pub mod prelude {
    pub use crate::{Copy, Drop, Option};
}

#[lang = "copy"]
pub trait Copy {}

#[lang = "drop"]
pub trait Drop<level l> logic l {
    ghost dropped: { Self → Type l } = { λ _. Unit {l} };

    fn drop(&mut self)
        ensures { dropped self };
}

#[lang = "drop_for_copy"]
impl<T: Copy> Drop for T {
    fn drop(&mut self);
}

#[lang = "option"]
pub enum Option<T> {
    None,
    Some(T),
}

pub mod task {
    #[lang = "poll"]
    pub enum Poll<T> {
        Pending,
        Ready(T),
    }

    #[lang = "context"]
    pub struct Context<'a>(&'a Waker);

    pub struct Waker(u8);
}

pub mod future {
    use crate::task::{Context, Poll};

    #[lang = "future"]
    pub trait Future<level l> logic l {
        type Output;

        ghost reaches: { (start now : Self) → Poll Self-Output → Type l } = { λ _ _ _. Unit {l} };
        ghost finished: { Self → Type l } = { λ _. Unit {l} };

        fn poll(&pin mut self, context: &mut Context<'_>) -> Poll<Self::Output>
            ensures advances { (start : Self) → reaches start self.old Poll.Pending → reaches start self.new result }
            ensures can_finish { (output : Self-Output) → result ≡ Poll.Ready output → (start : Self) × reaches start self.new result };

        fn finish(pin self)
            requires { (start : Self) × (output : Self-Output) × reaches start self (Poll.Ready output) }
            ensures { finished self };
    }
}
