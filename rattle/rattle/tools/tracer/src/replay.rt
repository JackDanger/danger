// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Goes through all the threads' events in order of time, and adds up what they did.

#![dialect(Rust)]

use crate::events::{Event, Events, NO_EVENTS, NO_NAME, Name, Names};
use crate::format::Kind;
use std::collections::{BinaryHeap, HashMap};

/// A share of a nanosecond is counted in this many parts.
pub const SHARE_PARTS: u64 = 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum State {
    Running,
    Kernel,
    /// Spinning or asleep, for a lock.
    Locked,
    Waiting,
}

impl State {
    pub fn is_busy(self) -> bool {
        self == State::Running || self == State::Kernel
    }
}

/// What a thread is working for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Context {
    pub phase: Name,
    pub label: Name,
}

#[derive(Clone, Copy)]
pub struct Stretch {
    pub start: u64,
    pub end: u64,
    pub context: Context,
    pub state: State,
}

#[derive(Clone, Copy)]
pub struct Zone {
    pub name: Name,
    pub stretch: Stretch,
}

#[derive(Clone, Copy)]
pub struct Signal {
    pub thread: usize,
    pub time: u64,
}

#[derive(Clone, Copy)]
pub struct Wakeup {
    pub time: u64,
    pub cause: Signal,
}

#[derive(Clone, Copy)]
pub struct Sample {
    pub time: u64,
    pub value: i64,
}

/// The sums for one name, as a phase, a zone or a counter.
#[derive(Clone, Copy, Default)]
pub struct Totals {
    /// The time on the clock, where each moment is split among the busy threads.
    pub share: u64,
    pub alone: u64,
    pub busy: u64,
    pub kernel: u64,
    pub locked: u64,
    pub processor: u64,
    pub faults: u64,
    pub allocations: u64,
    pub allocated: u64,
    pub freed: u64,
    pub most_live: i64,

    pub calls: u64,
    pub total: u64,
    pub own: u64,
    pub longest: u64,

    pub counted: u64,
    pub sum: u64,
}

#[derive(Clone, Default)]
pub struct Thread {
    pub stretches: Vec<Stretch>,
    pub zones: Vec<Zone>,
    /// Its start, and the ends of its waits, except for locks.
    pub wakeups: Vec<Wakeup>,
}

pub struct Run {
    pub names: Names,
    pub threads: Vec<Thread>,
    /// These two have a place for each name.
    pub totals: Vec<Totals>,
    pub sums: Vec<Vec<Sample>>,
    pub busy: Vec<Sample>,
    pub live: Vec<Sample>,
    pub events: u64,
    /// The time when no thread was busy.
    pub idle: u64,
    pub end: Signal,
}

#[derive(Clone, Copy)]
struct Frame {
    kind: Kind,
    name: Name,
    start: u64,
    /// The time of the zones in it.
    inner: u64,
    context: Context,
    state: State,
}

impl Frame {
    fn is_ended_by(&self, mark: Option<Name>) -> bool {
        mark == if self.kind == Kind::Begin {
            Some(self.name)
        } else {
            None
        }
    }
}

/// The time, and how much of it a thread that was always busy would have been charged.
#[derive(Clone, Copy, Default)]
struct Clock {
    time: u64,
    share: u64,
    alone: u64,
}

#[derive(Clone, Copy)]
struct Progress {
    top: Frame,
    clock: Clock,
    faults: u64,
    processor: u64,
    awaited: Option<u64>,
    /// The first signal that woke all that waited with it.
    woken: Option<Signal>,
    next: Option<Event>,
}

struct Replay {
    run: Run,
    progress: Vec<Progress>,
    /// For each thread, the frames below its top one.
    outer: Vec<Vec<Frame>>,
    offers: HashMap<u64, Context>,
    signals: HashMap<u64, Signal>,
    clock: Clock,
    busy: u64,
    live: i64,
    shortest: u64,
}

/// It keeps no zone that is shorter than `shortest`, and no samples that are closer together.
pub fn replay(trace: &[u8], shortest: u64) -> Result<Run, &'static str> {
    let mut names = Names::new();
    let mut events = Events::open(trace, &mut names)?;
    let mut replay = Replay::new(names, events.threads(), shortest);

    // The thread whose next event is earliest is the greatest here.
    let mut turns = BinaryHeap::new();
    for thread in 0..events.threads() {
        turns.push((u64::MAX, thread));
    }
    while let Some((_, thread)) = turns.pop() {
        if let Some(time) = replay.take_turn(&mut events, trace, thread) {
            turns.push((u64::MAX - time, thread));
        }
    }

    for thread in 0..events.threads() {
        while !replay.outer[thread].is_empty() {
            replay.charge(thread);
            replay.close(thread);
        }
    }
    if replay.run.end.time > 0 {
        Ok(replay.run)
    } else {
        Err(NO_EVENTS)
    }
}

impl Replay {
    fn new(names: Names, threads: usize, shortest: u64) -> Self {
        let context = Context {
            phase: NO_NAME,
            label: NO_NAME,
        };
        let top = Frame {
            kind: Kind::Zone,
            name: NO_NAME,
            start: 0,
            inner: 0,
            context,
            state: State::Waiting,
        };
        let progress = Progress {
            top,
            clock: Clock::default(),
            faults: 0,
            processor: 0,
            awaited: None,
            woken: None,
            next: None,
        };
        let run = Run {
            names,
            threads: vec![Thread::default(); threads],
            totals: Vec::new(),
            sums: Vec::new(),
            busy: Vec::new(),
            live: Vec::new(),
            events: 0,
            idle: 0,
            end: Signal { thread: 0, time: 0 },
        };
        Replay {
            run,
            progress: vec![progress; threads],
            outer: vec![Vec::new(); threads],
            offers: HashMap::new(),
            signals: HashMap::new(),
            clock: Clock::default(),
            busy: 0,
            live: 0,
            shortest,
        }
    }

    /// Applies a thread's next event, and those after it that have no time. It gives the next time.
    fn take_turn(&mut self, events: &mut Events, trace: &[u8], thread: usize) -> Option<u64> {
        if let Some(event) = self.progress[thread].next {
            self.advance(thread, event);
        }
        loop {
            let event = events.next(trace, &mut self.run.names, thread)?;
            self.run.events += 1;
            while self.run.totals.len() < self.run.names.len() {
                self.run.totals.push(Totals::default());
                self.run.sums.push(Vec::new());
            }
            if event.kind.is_timed() {
                self.progress[thread].next = Some(event);
                return Some(event.first);
            }
            self.note(thread, event);
        }
    }

    fn advance(&mut self, thread: usize, event: Event) {
        let passed = event.first.saturating_sub(self.clock.time);
        self.clock.time += passed;
        self.clock.share += (passed * SHARE_PARTS).checked_div(self.busy).unwrap_or(0);
        self.clock.alone += if self.busy == 1 { passed } else { 0 };
        self.run.idle += if self.busy == 0 { passed } else { 0 };
        self.run.end = Signal {
            thread,
            time: self.clock.time,
        };

        self.charge(thread);
        self.busy -= self.progress[thread].top.state.is_busy() as u64;
        match event.kind {
            Kind::Return => self.end(thread, None),
            Kind::End => self.end(thread, Some(event.second as Name)),
            Kind::Begin => self.open(thread, Kind::Begin, event.second as Name),
            kind => self.open(thread, kind, event.name),
        }
        self.busy += self.progress[thread].top.state.is_busy() as u64;
        sample(
            &mut self.run.busy,
            self.clock.time,
            self.busy as i64,
            self.shortest,
        );
    }

    /// Charges the time since the thread's last event to its phase.
    fn charge(&mut self, thread: usize) {
        let Progress { top, clock, .. } = self.progress[thread];
        self.progress[thread].clock = self.clock;
        if self.outer[thread].is_empty() {
            return;
        }

        let passed = self.clock.time - clock.time;
        let totals = &mut self.run.totals[top.context.phase];
        if top.state.is_busy() {
            totals.busy += passed;
            totals.share += self.clock.share - clock.share;
            totals.alone += self.clock.alone - clock.alone;
        }
        totals.kernel += if top.state == State::Kernel {
            passed
        } else {
            0
        };
        totals.locked += if top.state == State::Locked {
            passed
        } else {
            0
        };

        let stretches = &mut self.run.threads[thread].stretches;
        let count = stretches.len();
        if count > 0
            && stretches[count - 1].end == clock.time
            && stretches[count - 1].context == top.context
            && stretches[count - 1].state == top.state
        {
            stretches[count - 1].end = self.clock.time;
        } else {
            stretches.push(Stretch {
                start: clock.time,
                end: self.clock.time,
                context: top.context,
                state: top.state,
            });
        }
    }

    fn open(&mut self, thread: usize, kind: Kind, name: Name) {
        let outer = self.progress[thread].top;
        let mut context = outer.context;
        if matches!(kind, Kind::Phase | Kind::Thread | Kind::Begin) {
            context.phase = name;
        }
        let state = match kind {
            _ if outer.state == State::Locked => State::Locked,
            Kind::Lock => State::Locked,
            Kind::Kernel => State::Kernel,
            Kind::Wait => State::Waiting,
            _ => State::Running,
        };
        self.outer[thread].push(outer);
        self.progress[thread].top = Frame {
            kind,
            name,
            start: self.clock.time,
            inner: 0,
            context,
            state,
        };
    }

    /// Ends the innermost call, or mark of this name. Zones that began in it go on outside it.
    fn end(&mut self, thread: usize, mark: Option<Name>) {
        if !self.progress[thread].top.is_ended_by(mark)
            && !self.outer[thread].iter().any(|it| it.is_ended_by(mark))
        {
            return;
        }

        let mut cut = Vec::new();
        while !self.progress[thread].top.is_ended_by(mark) {
            cut.push(self.progress[thread].top);
            self.close(thread);
        }
        let mut was_in = self.progress[thread].top.context;
        self.close(thread);

        while let Some(frame) = cut.pop() {
            self.run.totals[frame.name].calls -= 1;
            self.open(thread, frame.kind, frame.name);
            if frame.context.phase != was_in.phase {
                self.progress[thread].top.context.phase = frame.context.phase;
            }
            if frame.context.label != was_in.label {
                self.progress[thread].top.context.label = frame.context.label;
            }
            was_in = frame.context;
        }
    }

    fn close(&mut self, thread: usize) {
        let Some(mut outer) = self.outer[thread].pop() else {
            return;
        };
        let Frame {
            name,
            start,
            inner,
            context,
            state,
            ..
        } = self.progress[thread].top;
        let length = self.clock.time - start;
        self.end_wait(thread, start);
        outer.inner += length;
        self.progress[thread].top = outer;

        let is_nested = self.outer[thread].iter().any(|it| it.name == name) || outer.name == name;
        let totals = &mut self.run.totals[name];
        totals.calls += 1;
        totals.total += if is_nested { 0 } else { length };
        totals.own += length - inner;
        totals.longest = totals.longest.max(length);
        if length >= self.shortest {
            let stretch = Stretch {
                start,
                end: self.clock.time,
                context,
                state,
            };
            self.run.threads[thread].zones.push(Zone { name, stretch });
        }
    }

    /// A signal for one thread doesn't say which it woke, so this takes the last since `start`.
    fn end_wait(&mut self, thread: usize, start: u64) {
        let Progress {
            top,
            awaited,
            woken,
            ..
        } = self.progress[thread];
        let Some(key) = awaited else {
            return;
        };
        self.progress[thread].awaited = None;
        self.progress[thread].woken = None;
        if let Some(cause) = woken.or(self.signals.get(&key).copied())
            && cause.time >= start
            && cause.time < self.clock.time
            && top.state != State::Locked
        {
            self.run.threads[thread].wakeups.push(Wakeup {
                time: self.clock.time,
                cause,
            });
        }
    }

    fn note(&mut self, thread: usize, event: Event) {
        let top = self.progress[thread].top;
        match event.kind {
            Kind::Usage => self.add_usage(thread, event.first, event.second),
            Kind::Label => self.progress[thread].top.context.label = event.first as Name,
            Kind::Offer => {
                self.offers.insert(event.first, top.context);
            }
            Kind::Join => self.join(thread, event.first),
            Kind::Await => {
                self.progress[thread].awaited = Some(event.first);
                if top.kind == Kind::Thread {
                    self.end_wait(thread, 0);
                }
            }
            Kind::Wake => self.wake(thread, event.first, event.second as u32),
            Kind::Count => self.count(event.name, 1),
            Kind::Sum => self.count(event.name, event.first),
            Kind::Counter => self.count(event.first as Name, event.second),
            Kind::Allocate => self.add_live(top.context.phase, event.first, 0),
            Kind::Free => self.add_live(top.context.phase, 0, event.first),
            _ => {}
        }
    }

    fn join(&mut self, thread: usize, key: u64) {
        let Some(offered) = self.offers.get(&key).copied() else {
            return;
        };
        let top = &mut self.progress[thread].top;
        top.context.label = offered.label;
        if top.kind == Kind::Task {
            top.context.phase = offered.phase;
        }
    }

    fn wake(&mut self, thread: usize, key: u64, count: u32) {
        let signal = Signal {
            thread,
            time: self.clock.time,
        };
        self.signals.insert(key, signal);
        for other in 0..self.progress.len() {
            if count > 1
                && self.progress[other].awaited == Some(key)
                && self.progress[other].woken.is_none()
            {
                self.progress[other].woken = Some(signal);
            }
        }
    }

    /// The counts start again if a new thread has an old one's stack.
    fn add_usage(&mut self, thread: usize, faults: u64, processor: u64) {
        let (mut frame, mut depth) = (self.progress[thread].top, self.outer[thread].len());
        while !frame.kind.has_usage() && depth > 0 {
            depth -= 1;
            frame = self.outer[thread][depth];
        }

        let progress = &mut self.progress[thread];
        let totals = &mut self.run.totals[frame.context.phase];
        totals.faults += faults.saturating_sub(progress.faults);
        totals.processor += processor.saturating_sub(progress.processor);
        progress.faults = faults;
        progress.processor = processor;
    }

    fn count(&mut self, name: Name, amount: u64) {
        let totals = &mut self.run.totals[name];
        totals.counted += 1;
        totals.sum = totals.sum.saturating_add(amount);
        sample(
            &mut self.run.sums[name],
            self.clock.time,
            totals.sum as i64,
            self.shortest,
        );
    }

    fn add_live(&mut self, phase: Name, allocated: u64, freed: u64) {
        self.live += allocated as i64 - freed as i64;
        let totals = &mut self.run.totals[phase];
        totals.allocations += (allocated > 0) as u64;
        totals.allocated += allocated;
        totals.freed += freed;
        totals.most_live = totals.most_live.max(self.live);
        sample(
            &mut self.run.live,
            self.clock.time,
            self.live,
            self.shortest,
        );
    }
}

fn sample(samples: &mut Vec<Sample>, time: u64, value: i64, shortest: u64) {
    let count = samples.len();
    if count > 0
        && (time - samples[count - 1].time < shortest || value == samples[count - 1].value)
    {
        samples[count - 1].value = value;
    } else {
        samples.push(Sample { time, value });
    }
}
