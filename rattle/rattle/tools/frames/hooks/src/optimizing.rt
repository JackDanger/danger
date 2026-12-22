// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Follows a function through the MIR optimizer, where its frames are made.

use crate::listing::{Frame, FrameId, Line, OUTERMOST};
use crate::matching::carry;
use crate::read;
use base::{ItemId, Name};
use mir::{AllStatements, Body, Statement};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

pub struct Optimized {
    /// The first is its own.
    pub frames: Vec<Frame>,
    pub lines: Vec<Line>,
}

/// A build of several crates may optimize one function for each, so it has several versions.
static FINISHED: Mutex<BTreeMap<u64, Vec<Arc<Optimized>>>> = Mutex::new(BTreeMap::new());

/// The version that these lines follow the furthest.
pub fn finished(id: ItemId, lines: &[Line]) -> Option<Arc<Optimized>> {
    let versions = FINISHED.lock().unwrap().get(&id.to_bits())?.clone();
    versions.into_iter().max_by_key(|version| {
        let pairs = version.lines.iter().zip(lines);
        let shared = pairs
            .take_while(|(own, other)| own.key == other.key)
            .count();
        (shared == version.lines.len(), shared)
    })
}

pub struct Optimizing {
    frames: Vec<Frame>,
    lines: Vec<Line>,
    is_inlining: bool,
}

impl Optimizing {
    pub fn new() -> Optimizing {
        Optimizing {
            frames: vec![Frame { function: "", caller: OUTERMOST }],
            lines: Vec::new(),
            is_inlining: false,
        }
    }

    pub fn expect_inlining(&mut self) {
        self.is_inlining = true;
    }

    pub fn follow_pass(&mut self, old: Body<'_>, new: Body<'_>) {
        // Specializing, devirtualizing and renumbering aren't shown, so `old` may have changed too.
        self.follow(read::mir::lines(old.clone()));

        let written = read::mir::lines(new);
        if std::mem::replace(&mut self.is_inlining, false) {
            self.lines = self.with_callees(old, &written);
        }
        self.follow(written);
    }

    pub fn finish(mut self, id: ItemId, name: &Name, body: Body<'_>) {
        self.follow(read::mir::lines(body));
        self.frames[OUTERMOST as usize].function = String::from(name.as_str()).leak();

        let optimized = Optimized {
            frames: self.frames,
            lines: self.lines,
        };
        let mut all = FINISHED.lock().unwrap();
        all.entry(id.to_bits())
            .or_default()
            .push(Arc::new(optimized));
    }

    fn follow(&mut self, mut lines: Vec<Line>) {
        if self.frames.len() > 1 {
            carry(&self.lines, &mut lines, None);
        }
        self.lines = lines;
    }

    /// Does to the lines what the inliner did to `old`. It has inlined a call if `written` has something else there.
    fn with_callees(&mut self, old: Body<'_>, written: &[Line]) -> Vec<Line> {
        let own = std::mem::take(&mut self.lines);
        let statements = AllStatements::new(old).filter(|it| read::mir::line(it).is_some());
        let mut lines = Vec::new();

        for (statement, line) in statements.zip(own) {
            let is_kept = written
                .get(lines.len())
                .is_some_and(|it| it.hash() == line.hash());
            if is_kept
                || self
                    .inline(&statement, line.frame, written, &mut lines)
                    .is_none()
            {
                lines.push(line);
            }
        }
        lines
    }

    fn inline(
        &mut self,
        call: &Statement<'_>,
        caller: FrameId,
        written: &[Line],
        lines: &mut Vec<Line>,
    ) -> Option<()> {
        let Statement::Call(_, name, arguments) = call else {
            return None;
        };
        let copy = written
            .get(lines.len() + arguments.len()..)
            .unwrap_or(&written[..0]);
        let callee = finished(read::mir::direct(name)?, copy)?;

        let first = self.frames.len() as FrameId;
        for frame in &callee.frames {
            self.frames.push(Frame {
                caller: first + frame.caller,
                ..*frame
            });
        }
        self.frames[first as usize].caller = caller;

        for argument in arguments.clone() {
            lines.push(read::mir::copy(argument).in_frame(caller));
        }
        for line in &callee.lines {
            lines.push(line.without_variables().in_frame(first + line.frame));
        }
        Some(())
    }
}
