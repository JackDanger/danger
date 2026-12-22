// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module's task: what is done for one module, in order, and what it waits for. The checking loop ([`super::elaborate_graph`]) resumes a task when that has come, and
//! does the steps that need the import graph or the cache. The rest runs on the pool. A task that waits holds no thread.

use super::walks::{Closing, Reading, Tables, ToMake, ToRead, ToWrite, Turn, Walked, Written};
use std::cell::Cell;
use std::rc::Rc;
use std::task::{Context, Poll, Waker};

async fn module(it: Asks) {
    let (mut filed, mut read) = (false, None);
    let (turn, walked, its) = loop {
        it.ask(|r| Ask::Wait(Until::Imports { filed }, r)).await;
        match it.ask(|r| Ask::Begin(read.take(), r)).await {
            Begun::Over => return,
            Begun::Again => {}
            Begun::OnceTheyAreFiled => filed = true,
            Begun::ToRead(text) => read = Some(it.ask(|r| Ask::Read(text, r)).await),
            Begun::ToWalk(turn, all) => {
                let (walked, its) = it.ask(|r| Ask::Walk(all, r)).await;
                break (turn, walked, Some(its));
            }
            Begun::Walked(turn, walked) => break (turn, walked, None),
        }
    };
    let made = it.ask(|r| Ask::Close(turn, walked, its, r)).await;
    it.ask(|r| Ask::Wait(Until::Files, r)).await;
    let (made, written) = match it.ask(|r| Ask::Lines(made, r)).await {
        Lined::ToWrite(file) => {
            let (made, written) = it.ask(|r| Ask::Write(file, r)).await;
            (made, Some(written))
        }
        Lined::Written(made, written) => (made, written),
    };
    it.ask(|r| Ask::File(made, written, r)).await;
}

#[derive(Clone, Copy)]
pub(super) enum Until {
    /// All that it imports or names by a path is made. `filed`: and has its file and its report.
    Imports { filed: bool },
    /// All of that is filed.
    Files,
}

/// What comes of judging the cached file, and of going by the names of the text.
pub(super) enum Begun {
    /// the file was taken, or the module stopped
    Over,
    /// it needs other modules than was known, or another file, or its turn
    Again,
    OnceTheyAreFiled,
    ToRead(Box<ToRead>),
    ToWalk(Box<Turn>, Box<ToMake>),
    /// on the loop's own thread
    Walked(Box<Turn>, Box<Walked>),
}

pub(super) type Encoded = Result<crate::artifact::Written, crate::artifact::NotWritten>;

/// [`super::walks::Pool::write`]
type File = (
    Box<Closing>,
    ToWrite,
    Option<(std::path::PathBuf, Option<std::path::PathBuf>)>,
);

pub(super) enum Lined {
    ToWrite(Box<File>),
    /// `None`: it gets no file
    Written(Box<Closing>, Option<Encoded>),
}

pub(super) enum Ask {
    Wait(Until, Reply<()>),
    Begin(Option<Box<Reading>>, Reply<Begun>),
    Close(
        Box<Turn>,
        Box<Walked>,
        Option<Box<Tables>>,
        Reply<Box<Closing>>,
    ),
    Lines(Box<Closing>, Reply<Lined>),
    File(Box<Closing>, Option<Encoded>, Reply<()>),
    Read(Box<ToRead>, Reply<Box<Reading>>),
    Walk(Box<ToMake>, Reply<(Box<Walked>, Box<Tables>)>),
    Write(Box<File>, Reply<Written>),
}

pub(super) type Reply<T> = Rc<Cell<Option<T>>>;

struct Asks(Reply<Ask>);

impl Asks {
    async fn ask<T>(&self, what: impl FnOnce(Reply<T>) -> Ask) -> T {
        let reply = Reply::default();
        self.0.set(Some(what(Rc::clone(&reply))));
        std::future::poll_fn(|_| reply.take().map_or(Poll::Pending, Poll::Ready)).await
    }
}

/// What a task that has stopped is to be given.
pub(super) enum Awaits {
    Modules(Until, Reply<()>),
    Reading(Reply<Box<Reading>>),
    Walk(Reply<(Box<Walked>, Box<Tables>)>),
    File(Reply<Written>),
}

pub(super) struct Task {
    rest: std::pin::Pin<Box<dyn Future<Output = ()>>>,
    asks: Reply<Ask>,
    pub awaits: Option<Awaits>,
}

impl Task {
    /// It stands at its first wait.
    pub(super) fn new() -> Task {
        let asks = Reply::default();
        let mut task = Task {
            rest: Box::pin(module(Asks(Rc::clone(&asks)))),
            asks,
            awaits: None,
        };
        if let Some(Ask::Wait(until, reply)) = task.goes_on() {
            task.awaits = Some(Awaits::Modules(until, reply));
        }
        task
    }

    /// What it asks next. `None`: it has ended. If it waited for modules, the caller says that they have come.
    pub(super) fn goes_on(&mut self) -> Option<Ask> {
        if let Some(Awaits::Modules(_, reply)) = self.awaits.take() {
            reply.set(Some(()));
        }
        let stands = (self.rest.as_mut()).poll(&mut Context::from_waker(Waker::noop()));
        let ask = self.asks.take();
        assert_eq!(stands.is_pending(), ask.is_some(), "resumed with no reply");
        ask
    }

    pub(super) fn waits_until(&self) -> Option<Until> {
        match self.awaits {
            Some(Awaits::Modules(until, _)) => Some(until),
            _ => None,
        }
    }
}
