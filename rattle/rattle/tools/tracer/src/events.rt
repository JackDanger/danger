// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads each thread's events from a trace.

#![dialect(Rust)]

use crate::format::{
    self, CHUNK_BYTES, CHUNK_ENTRIES, CHUNK_NANOSECONDS, CHUNK_SECONDS, CHUNK_THREAD, CHUNK_TICKS,
    Field, Kind, read,
};
use std::collections::HashMap;

pub const NO_EVENTS: &str = "has no events";

const VALUE_BITS: u32 = 48;

const VALUE_MASK: u64 = (1 << VALUE_BITS) - 1;

/// A place in `Names`.
pub type Name = usize;

/// The empty text.
pub const NO_NAME: Name = 0;

pub struct Names {
    texts: Vec<String>,
    places: HashMap<String, Name>,
}

impl Names {
    pub fn new() -> Self {
        let mut names = Names {
            texts: Vec::new(),
            places: HashMap::new(),
        };
        names.add(String::new());
        names
    }

    fn add(&mut self, text: String) -> Name {
        if let Some(name) = self.places.get(&text) {
            return *name;
        }
        self.places.insert(text.clone(), self.texts.len());
        self.texts.push(text);
        self.texts.len() - 1
    }

    pub fn text(&self, name: Name) -> &str {
        &self.texts[name]
    }

    pub fn len(&self) -> usize {
        self.texts.len()
    }
}

/// A time is in nanoseconds since the program started, and a text is its `Name`.
#[derive(Clone, Copy)]
pub struct Event {
    pub kind: Kind,
    pub name: Name,
    pub first: u64,
    pub second: u64,
}

struct Cursor {
    /// Where the thread's chunks start.
    chunks: Vec<usize>,
    /// Which of them has the next entry, and where.
    chunk: usize,
    offset: usize,
}

/// Both clocks at one moment.
#[derive(Clone, Copy)]
struct Moment {
    ticks: u64,
    nanoseconds: u64,
}

pub struct Events {
    tags: Vec<(Kind, Name)>,
    cursors: Vec<Cursor>,
    first_tick: u64,
    /// The nanoseconds in 2³² ticks.
    scale: u128,
}

impl Events {
    pub fn open(trace: &[u8], names: &mut Names) -> Result<Events, &'static str> {
        let (listed, start) = format::read_header(trace).ok_or("isn't a trace")?;
        let mut tags = Vec::new();
        for tag in &listed {
            tags.push((tag.kind, names.add(tag.name.clone())));
        }
        Events::find_chunks(trace, start, tags).ok_or(NO_EVENTS)
    }

    fn find_chunks(trace: &[u8], start: usize, tags: Vec<(Kind, Name)>) -> Option<Events> {
        let first = moment(trace, start)?;
        let (mut cursors, mut last) = (Vec::new(), first);
        for index in 0..(trace.len() - start) / CHUNK_BYTES {
            let at = start + index * CHUNK_BYTES;
            // The first chunk is nobody's, and so is one that wasn't ready when the program ended.
            let thread = read(trace, at + CHUNK_THREAD, 2)? as usize;
            if thread == 0 {
                continue;
            }
            while cursors.len() < thread {
                cursors.push(Cursor {
                    chunks: Vec::new(),
                    chunk: 0,
                    offset: CHUNK_ENTRIES,
                });
            }
            cursors[thread - 1].chunks.push(at);
            last = moment(trace, at)?;
        }

        let nanoseconds = last.nanoseconds.checked_sub(first.nanoseconds)? as u128;
        let scale = (nanoseconds << 32).checked_div(last.ticks.checked_sub(first.ticks)? as u128)?;
        Some(Events {
            tags,
            cursors,
            first_tick: first.ticks,
            scale,
        })
    }

    pub fn threads(&self) -> usize {
        self.cursors.len()
    }

    pub fn next(&mut self, trace: &[u8], names: &mut Names, thread: usize) -> Option<Event> {
        let tag = self.next_tag(trace, thread)?;
        let (kind, name) = *self.tags.get(tag - 1)?;
        let (field, other) = kind.fields();
        let first = self.take(trace, names, thread, field)?;
        let second = match other {
            Some(field) => self.take(trace, names, thread, field)?,
            None => 0,
        };
        Some(Event {
            kind,
            name,
            first,
            second,
        })
    }

    fn next_tag(&mut self, trace: &[u8], thread: usize) -> Option<usize> {
        loop {
            let tag = read(trace, self.position(thread)?, 8)? >> VALUE_BITS;
            if tag != 0 {
                return Some(tag as usize);
            }
            self.cursors[thread].chunk += 1;
            self.cursors[thread].offset = CHUNK_ENTRIES;
        }
    }

    fn position(&self, thread: usize) -> Option<usize> {
        let cursor = &self.cursors[thread];
        Some(*cursor.chunks.get(cursor.chunk)? + cursor.offset)
    }

    fn take(
        &mut self,
        trace: &[u8],
        names: &mut Names,
        thread: usize,
        field: Field,
    ) -> Option<u64> {
        let at = self.position(thread)?;
        let entry = read(trace, at, 8)?;
        if entry >> VALUE_BITS == 0 {
            return None;
        }

        let value = entry & VALUE_MASK;
        self.cursors[thread].offset += 8;
        match field {
            Field::Ticks => {
                let ticks = value.wrapping_sub(self.first_tick) & VALUE_MASK;
                Some((ticks as u128 * self.scale >> 32) as u64)
            }
            Field::Text => {
                self.cursors[thread].offset += format::round_up(value as usize, 8);
                Some(names.add(format::read_text(trace, at + 8, value as usize)?) as u64)
            }
            _ => Some(value),
        }
    }
}

fn moment(trace: &[u8], chunk: usize) -> Option<Moment> {
    let seconds = read(trace, chunk + CHUNK_SECONDS, 4)?;
    Some(Moment {
        ticks: read(trace, chunk + CHUNK_TICKS, 8)?,
        nanoseconds: seconds * 1_000_000_000 + read(trace, chunk + CHUNK_NANOSECONDS, 4)?,
    })
}
