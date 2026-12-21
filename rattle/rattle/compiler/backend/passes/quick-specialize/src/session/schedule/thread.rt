// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One thread's part of the walk.

use super::progress::Progress;
use super::queue::{Queue, Task, Trail};
use base::ItemId;
use std::collections::VecDeque;

/// Exploring this many takes longer than asking whether to keep an item.
const CALLEES_PER_QUESTION: u32 = 32;

/// What became of an instance that waited.
#[derive(Clone, Copy)]
pub enum Taken {
    /// It was made, and this many others waited before its callees.
    Made(ItemId, u32),
    /// It is another thread's, and was set aside.
    Left,
}

/// Makes code, with a session of its own. Each method that makes some adds to `found` the items that
/// it names and no thread had claimed.
pub trait Visitor<level l>
where
    l >= 1,
    logic l
{
    type Item: Copy;

    /// What each step keeps true.
    ghost leads: { Self → Self → Type 1 };

    fn id(item: Self::Item) -> ItemId;

    fn visit(&mut self, item: Self::Item, found: &mut Vec<Self::Item>)
        ensures { leads self.old self.new };

    /// Makes up to `most` of the waiting instances and of these items, a stage at a time. Says
    /// whether it took any. What is left goes through the other methods.
    #[never_panics]
    fn make_run(
        &mut self,
        _turn: &mut VecDeque<Self::Item>,
        _most: usize,
        _found: &mut Vec<Self::Item>,
    ) -> bool
        ensures { leads self.old self.new }
    {
        false
    }

    /// `None` if no instance waits, or after a failure.
    fn take_instance(&mut self, found: &mut Vec<Self::Item>) -> Option<Taken>
        ensures { leads self.old self.new };

    /// Another thread makes this function's code. This only queues the instances that it calls.
    fn pass_function(&mut self, id: ItemId)
        ensures { leads self.old self.new };

    /// The same for an instance, if it was set aside.
    fn pass_instance(&mut self, id: ItemId)
        ensures { leads self.old self.new };

    /// How many instances wait.
    fn waiting(&self) -> u32;

    /// How many callees its session has looked at.
    fn explored(&self) -> u32;

    /// Whether many of those are below this item, so that it had better stay with this thread.
    #[never_panics]
    fn has_explored(&self, _id: ItemId) -> bool {
        false
    }

    fn has_failed(&self) -> bool;

    ghost stays: { (it : Self) → leads it it };

    ghost chains: { (a b c : Self) → leads a b → leads b c → leads a c };
}

/// Does this task and further ones, until no thread has anything left or the visitor fails.
#[never_panics]
pub fn take_tasks<level l, W: Visitor<l>>(
    visitor: &mut W,
    first: Task<W::Item>,
    queue: &Queue<W::Item>,
)
where
    l >= 1,
    logic l
    ensures { W-Visitor.leads visitor.old visitor.new }
{
    let mut thread = Thread {
        queue,
        progress: Progress::new(),
        found: Vec::new(),
        kept: Vec::new(),
        questions: 0,
    };
    let mut next = Some(first);
    while let Some(task) = next {
        thread.run(visitor, task);
        if visitor.has_failed() {
            return drop(queue.give_up());
        }
        queue.add(&mut thread.found);
        next = queue.next(thread.progress.function());
    }
}

#[derive(Drop)]
struct Thread<'q, T> {
    queue: &'q Queue<T>,
    progress: Progress,
    /// The items that it is yet to add to the queue.
    found: Vec<T>,
    /// Those that it found and makes itself, before any instance.
    kept: Vec<T>,
    /// How often it may still ask which to keep. Exploring pays for that, so a long chain moves on.
    questions: u32,
}

impl<'q, T: Copy> Thread<'q, T> {
    #[never_panics]
    fn run<level l, W: Visitor<l, Item = T>>(&mut self, visitor: &mut W, task: Task<T>)
    where
        l >= 1,
        logic l
        ensures { W-Visitor.leads visitor.old visitor.new }
    {
        match task {
            Task::Visit(mut turn) => self.visit_all(visitor, &mut turn),
            Task::Follow(trail) => {
                self.follow(visitor, &trail);
                self.visit_each(visitor, &mut VecDeque::new());
            }
        }
    }

    #[never_panics]
    fn visit_all<level l, W: Visitor<l, Item = T>>(
        &mut self,
        visitor: &mut W,
        turn: &mut VecDeque<T>,
    )
    where
        l >= 1,
        logic l
        ensures { W-Visitor.leads visitor.old visitor.new }
    {
        self.make_runs(visitor, turn);
        self.visit_each(visitor, turn);
    }

    #[never_panics]
    fn visit_each<level l, W: Visitor<l, Item = T>>(
        &mut self,
        visitor: &mut W,
        turn: &mut VecDeque<T>,
    )
    where
        l >= 1,
        logic l
        ensures { W-Visitor.leads visitor.old visitor.new }
    {
        while !visitor.has_failed()
            && let Some(item) = self.next_item(turn)
        {
            let before = visitor.explored();
            visitor.visit(item, &mut self.found);
            let explored = visitor.explored().saturating_sub(before);
            self.questions = self
                .questions
                .saturating_add(explored / CALLEES_PER_QUESTION);
            self.progress
                .start(W::id(item), explored, 0, visitor.waiting());
            if self.queue.has_idle_threads() {
                self.queue.give_back(turn);
                self.hand_over(&*visitor);
            }
            self.take_instances(visitor);
            self.keep_found(&*visitor, turn);
        }
    }

    /// If it is the only thread.
    #[never_panics]
    fn make_runs<level l, W: Visitor<l, Item = T>>(
        &mut self,
        visitor: &mut W,
        turn: &mut VecDeque<T>,
    )
    where
        l >= 1,
        logic l
        ensures { W-Visitor.leads visitor.old visitor.new }
    {
        while let Some(most) = self.queue.fill_run(turn)
            && visitor.make_run(turn, most, &mut self.found)
        {
            self.keep_found(&*visitor, turn);
        }
        self.progress.forget();
        self.take_instances(visitor);
    }

    /// Its session has looked at them already.
    #[never_panics]
    fn keep_found<level l, W: Visitor<l, Item = T>>(&mut self, visitor: &W, turn: &mut VecDeque<T>)
    where
        l >= 1,
        logic l
    {
        if self.queue.has_idle_threads() {
            return self.hand_over(visitor);
        }
        while let Some(item) = self.found.pop() {
            turn.push_back(item);
        }
    }

    #[never_panics]
    fn next_item(&mut self, turn: &mut VecDeque<T>) -> Option<T> {
        match self.kept.pop() {
            Some(item) => Some(item),
            None => turn.pop_front(),
        }
    }

    /// Gives idle threads what it found, but for what they would have to explore again.
    #[never_panics]
    fn hand_over<level l, W: Visitor<l, Item = T>>(&mut self, visitor: &W)
    where
        l >= 1,
        logic l
    {
        let mut others = Vec::new();
        for &item in &self.found {
            let asks = self.questions > 0;
            self.questions = self.questions.saturating_sub(1);
            if asks && visitor.has_explored(W::id(item)) {
                self.kept.push(item);
            } else {
                others.push(item);
            }
        }
        self.found.clear();
        self.queue.add(&mut others);
    }

    /// Takes the unclaimed instances nearest to the function first, as they lead to the most work.
    #[never_panics]
    fn follow<level l, W: Visitor<l, Item = T>>(&mut self, visitor: &mut W, trail: &Trail)
    where
        l >= 1,
        logic l
        ensures { W-Visitor.leads visitor.old visitor.new }
    {
        visitor.pass_function(trail.function);
        let (explored, followers) = (trail.explored, trail.followers);
        self.progress
            .start(trail.function, explored, followers, visitor.waiting());
        self.take_instances(visitor);
        for &id in &trail.instances {
            visitor.pass_instance(id);
            self.progress.pass(id, visitor.waiting());
            self.take_instances(visitor);
        }
    }

    #[never_panics]
    fn take_instances<level l, W: Visitor<l, Item = T>>(&mut self, visitor: &mut W)
    where
        l >= 1,
        logic l
        ensures { W-Visitor.leads visitor.old visitor.new }
    {
        while self.kept.is_empty()
            && let Some(taken) = visitor.take_instance(&mut self.found)
        {
            if let Taken::Made(id, earlier) = taken {
                self.progress.enter(id, earlier, visitor.waiting());
            }
            if self.queue.has_idle_threads() {
                self.hand_over(&*visitor);
                self.share(visitor.waiting());
            }
        }
    }

    #[never_panics]
    fn share(&mut self, waiting: u32) {
        if let Some(trail) = self.progress.trail(waiting, self.queue.idle_threads()) {
            self.queue.show(trail);
        }
    }
}
