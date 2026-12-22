// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What joining reads of our linker's output, which is none of its code or data.

use crate::elf::{Header, PAGE_BYTES, Section, Segment};
use object::Rope;

#[derive(Drop)]
pub struct Program {
    pub(crate) entry: u64,
    pub(crate) segments: Vec<Segment>,
    pub(crate) sections: Vec<Section>,
    /// The index of the section that has the sections' names.
    pub(crate) names: u64,
    /// The end of the file, which isn't loaded.
    pub(crate) rest: Vec<u8>,
    rest_offset: u64,
}

impl Program {
    pub fn read(file: &Rope) -> Option<Program> {
        let first_page = copy(file, 0, PAGE_BYTES as usize);
        let header = Header::read(&first_page)?;
        let segments = header.read_segments(&first_page)?;

        let mut rest_offset = 0;
        for segment in &segments {
            rest_offset = rest_offset.max(segment.offset.checked_add(segment.file_size)?);
        }
        let rest = copy(file, usize::try_from(rest_offset).ok()?, file.len());
        let in_rest = Header {
            sections: header.sections.checked_sub(rest_offset)?,
            ..header
        };

        Some(Program {
            entry: header.entry,
            segments,
            sections: in_rest.read_sections(&rest)?,
            names: header.names,
            rest,
            rest_offset,
        })
    }

    /// The sections, with offsets into `rest`. The loaded ones are out of its range.
    pub fn sections_in_rest(&self) -> Vec<Section> {
        let mut sections = Vec::new();
        for section in &self.sections {
            sections.push(Section {
                offset: section.offset.wrapping_sub(self.rest_offset),
                ..*section
            });
        }
        sections
    }
}

/// As much of this range as the file has.
fn copy(file: &Rope, start: usize, end: usize) -> Vec<u8> {
    let (mut out, mut offset) = (Vec::new(), 0usize);
    for run in file.runs() {
        let (bytes, zeros) = run.parts();
        let (from, to) = overlap(start, end, offset, bytes.len());
        out.extend_from_slice(bytes.get(from..to).unwrap_or(&[]));
        offset = offset.saturating_add(bytes.len());

        let (from, to) = overlap(start, end, offset, zeros);
        out.append(&mut vec![0; to.saturating_sub(from)]);
        offset = offset.saturating_add(zeros);
    }
    out
}

/// Which of the `len` bytes at `offset` are in the range.
fn overlap(start: usize, end: usize, offset: usize, len: usize) -> (usize, usize) {
    (
        start.saturating_sub(offset).min(len),
        end.saturating_sub(offset).min(len),
    )
}
