// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes inlined frames as DWARF 5, with a unit for each function. The constants have the standard's names.
//!
//! Readers want a file and a line for every address, and MIR has neither. So each function is line 1
//! of a file with its own name.

use crate::bytes::Out;
use frame_records::Record;
use std::collections::BTreeMap;

const VERSION: usize = 5;
const ADDRESS_SIZE: u8 = 8;
const DW_UT_COMPILE: u8 = 0x01;

const DW_TAG_COMPILE_UNIT: u8 = 0x11;
const DW_TAG_INLINED_SUBROUTINE: u8 = 0x1d;
const DW_TAG_SUBPROGRAM: u8 = 0x2e;

const DW_AT_NAME: u8 = 0x03;
const DW_AT_STMT_LIST: u8 = 0x10;
const DW_AT_LOW_PC: u8 = 0x11;
const DW_AT_HIGH_PC: u8 = 0x12;
const DW_AT_INLINE: u8 = 0x20;
const DW_AT_ABSTRACT_ORIGIN: u8 = 0x31;
const DW_AT_RANGES: u8 = 0x55;
const DW_AT_CALL_FILE: u8 = 0x58;
const DW_AT_CALL_LINE: u8 = 0x59;
const DW_AT_LINKAGE_NAME: u8 = 0x6e;

const DW_FORM_ADDR: u8 = 0x01;
const DW_FORM_DATA4: u8 = 0x06;
const DW_FORM_DATA1: u8 = 0x0b;
const DW_FORM_STRP: u8 = 0x0e;
const DW_FORM_UDATA: u8 = 0x0f;
const DW_FORM_REF4: u8 = 0x13;
const DW_FORM_SEC_OFFSET: u8 = 0x17;
const DW_FORM_LINE_STRP: u8 = 0x1f;

const DW_INL_INLINED: u8 = 0x01;
const DW_LNCT_PATH: u8 = 0x01;
const DW_LNCT_DIRECTORY_INDEX: u8 = 0x02;
const DW_LNS_COPY: u8 = 0x01;
const DW_LNS_ADVANCE_PC: u8 = 0x02;
const DW_LNS_SET_FILE: u8 = 0x04;
const DW_LNE_END_SEQUENCE: u8 = 0x01;
const DW_LNE_SET_ADDRESS: u8 = 0x02;
const DW_RLE_END_OF_LIST: u8 = 0x00;
const DW_RLE_OFFSET_PAIR: u8 = 0x04;

/// How many operands each standard opcode of a line program has.
const OPERAND_COUNTS: [u8; 12] = [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1];

// The kinds of entry that are written here.
const END_OF_CHILDREN: u8 = 0;
const UNIT: u8 = 1;
const ORIGIN: u8 = 2;
const FUNCTION: u8 = 3;
const INLINED: u8 = 4;
const INLINED_LEAF: u8 = 5;

pub struct Dwarf<'a> {
    abbreviations: Out,
    entries: Out,
    lines: Out,
    ranges: Out,
    unit_ranges: Out,
    strings: Out,
    paths: Out,
    names: BTreeMap<&'a str, Name>,
}

/// Where a function's name is among the strings, and its file's among the paths.
#[derive(Clone, Copy)]
struct Name {
    string: usize,
    path: usize,
}

/// One function's frames.
struct Unit<'r> {
    address: usize,
    length: usize,
    record: &'r Record,
    /// Each function in it, once.
    files: Vec<Name>,
    /// For each frame, its place in `files`.
    file_of: Vec<usize>,
}

impl<'a> Dwarf<'a> {
    pub fn new() -> Dwarf<'a> {
        Dwarf {
            abbreviations: abbreviations(),
            entries: Out::default(),
            lines: Out::default(),
            ranges: Out::default(),
            unit_ranges: Out::default(),
            strings: Out::default(),
            paths: Out::copy_of(&[0]),
            names: BTreeMap::new(),
        }
    }

    pub fn sections(&self) -> [(&str, &[u8]); 7] {
        [
            (".debug_abbrev", &self.abbreviations.bytes[..]),
            (".debug_info", &self.entries.bytes[..]),
            (".debug_line", &self.lines.bytes[..]),
            (".debug_rnglists", &self.ranges.bytes[..]),
            (".debug_aranges", &self.unit_ranges.bytes[..]),
            (".debug_str", &self.strings.bytes[..]),
            (".debug_line_str", &self.paths.bytes[..]),
        ]
    }

    /// A function with no inlined code needs only its symbol.
    pub fn add(&mut self, address: usize, record: &'a Record) {
        if record.frames.len() == 1 {
            return;
        }

        let length = record.runs.iter().map(|run| run.length as usize).sum();
        let mut unit = Unit {
            address,
            length,
            record,
            files: Vec::new(),
            file_of: Vec::new(),
        };

        let mut places = BTreeMap::new();
        for frame in &record.frames {
            let name = self.name(without_instance(frame.function.as_str()));
            let place = *places.entry(name.string).or_insert(unit.files.len());
            if place == unit.files.len() {
                unit.files.push(name);
            }
            unit.file_of.push(place);
        }

        self.write_unit_range(&unit);
        self.write_entries(&unit);
        self.write_lines(&unit);
    }

    fn name(&mut self, text: &'a str) -> Name {
        let (strings, paths) = (&mut self.strings, &mut self.paths);
        *self.names.entry(text).or_insert_with(|| Name {
            string: strings.string(text),
            // `perf` ends a path at its first colon.
            path: paths.string(&text.replace("::", ".")),
        })
    }

    fn write_unit_range(&mut self, unit: &Unit<'_>) {
        let out = &mut self.unit_ranges;
        let start = open(out);
        // This table's version is still 2.
        out.number(2, 2);
        out.number(4, self.entries.len());
        out.raw(&[ADDRESS_SIZE, 0, 0, 0, 0, 0]);

        for number in [unit.address, unit.length, 0, 0] {
            out.number(8, number);
        }
        close(out, start);
    }

    fn write_entries(&mut self, unit: &Unit<'_>) {
        let lists = self.write_ranges(unit.record);
        let out = &mut self.entries;
        let start = open(out);
        out.number(2, VERSION);
        out.raw(&[DW_UT_COMPILE, ADDRESS_SIZE]);
        out.number(4, 0);

        write_extent(out, UNIT, unit);
        out.number(4, self.lines.len());

        let mut origins = Vec::new();
        for name in &unit.files {
            origins.push(out.len() - start);
            out.raw(&[ORIGIN, DW_INL_INLINED]);
            out.number(4, name.string);
            out.number(4, name.string);
        }

        write_extent(out, FUNCTION, unit);
        let mut callees = callees_by_frame(unit.record);
        let mut callers = vec![0];
        while let Some(&caller) = callers.last() {
            let Some(callee) = callees[caller].pop() else {
                callers.pop();
                out.raw(&[END_OF_CHILDREN]);
                continue;
            };

            if callees[callee].is_empty() {
                out.raw(&[INLINED_LEAF]);
            } else {
                out.raw(&[INLINED]);
                callers.push(callee);
            }
            out.number(4, origins[unit.file_of[callee]]);
            out.number(4, lists[callee]);
            out.varying(unit.file_of[caller] + 1);
            out.varying(1);
        }
        out.raw(&[END_OF_CHILDREN]);
        close(out, start);
    }

    /// Gives where each frame's list is.
    fn write_ranges(&mut self, record: &Record) -> Vec<usize> {
        let out = &mut self.ranges;
        let start = open(out);
        out.number(2, VERSION);
        out.raw(&[ADDRESS_SIZE, 0]);
        out.number(4, 0);

        let mut lists = Vec::new();
        for ranges in ranges_by_frame(record) {
            lists.push(out.len());
            for (from, to) in ranges {
                out.raw(&[DW_RLE_OFFSET_PAIR]);
                out.varying(from);
                out.varying(to);
            }
            out.raw(&[DW_RLE_END_OF_LIST]);
        }
        close(out, start);
        lists
    }

    fn write_lines(&mut self, unit: &Unit<'_>) {
        let out = &mut self.lines;
        let start = open(out);
        out.number(2, VERSION);
        out.raw(&[ADDRESS_SIZE, 0]);
        write_lines_header(out, &unit.files);

        out.raw(&[0, 1 + ADDRESS_SIZE, DW_LNE_SET_ADDRESS]);
        out.number(8, unit.address);
        for run in &unit.record.runs {
            out.raw(&[DW_LNS_SET_FILE]);
            out.varying(unit.file_of[run.frame as usize] + 1);
            out.raw(&[DW_LNS_COPY, DW_LNS_ADVANCE_PC]);
            out.varying(run.length as usize);
        }
        out.raw(&[0, 1, DW_LNE_END_SEQUENCE]);
        close(out, start);
    }
}

/// All instances of a generic function count as that function.
fn without_instance(name: &str) -> &str {
    name.rsplit_once('#')
        .filter(|(_, hash)| hash.len() == 16)
        .map_or(name, |(function, _)| function)
}

fn callees_by_frame(record: &Record) -> Vec<Vec<usize>> {
    let mut callees = vec![Vec::new(); record.frames.len()];
    for frame in (1..record.frames.len()).rev() {
        callees[record.frames[frame].caller as usize].push(frame);
    }
    callees
}

/// A frame's ranges take in those of its callees.
fn ranges_by_frame(record: &Record) -> Vec<Vec<(usize, usize)>> {
    let mut ranges: Vec<Vec<(usize, usize)>> = vec![Vec::new(); record.frames.len()];
    let mut start = 0;

    for run in &record.runs {
        let (mut frame, end) = (run.frame as usize, start + run.length as usize);
        while frame != 0 {
            match ranges[frame].last_mut() {
                Some(last) if last.1 == start => last.1 = end,
                _ => ranges[frame].push((start, end)),
            }
            frame = record.frames[frame].caller as usize;
        }
        start = end;
    }
    ranges
}

fn write_extent(out: &mut Out, kind: u8, unit: &Unit<'_>) {
    out.raw(&[kind]);
    out.number(4, unit.files[0].string);
    out.number(8, unit.address);
    out.number(4, unit.length);
}

fn write_lines_header(out: &mut Out, files: &[Name]) {
    let start = open(out);
    let (instruction_size, operations, is_statement, line_base, line_range) = (1, 1, 1, 0, 1);
    out.raw(&[
        instruction_size,
        operations,
        is_statement,
        line_base,
        line_range,
        OPERAND_COUNTS.len() as u8 + 1,
    ]);
    out.raw(&OPERAND_COUNTS);

    // One folder, whose name is the empty string.
    out.raw(&[1, DW_LNCT_PATH, DW_FORM_LINE_STRP, 1]);
    out.number(4, 0);

    // Some readers take file 0 for none, so the files count from 1.
    out.raw(&[
        2,
        DW_LNCT_PATH,
        DW_FORM_LINE_STRP,
        DW_LNCT_DIRECTORY_INDEX,
        DW_FORM_UDATA,
    ]);
    out.varying(files.len() + 1);
    for name in files[..1].iter().chain(files) {
        out.number(4, name.path);
        out.varying(0);
    }
    close(out, start);
}

fn abbreviations() -> Out {
    let mut out = Out::default();
    let extent = [
        DW_AT_NAME,
        DW_FORM_STRP,
        DW_AT_LOW_PC,
        DW_FORM_ADDR,
        DW_AT_HIGH_PC,
        DW_FORM_DATA4,
    ];
    let (no_children, children, end) = (0, 1, [0, 0]);

    out.raw(&[UNIT, DW_TAG_COMPILE_UNIT, children]);
    out.raw(&extent);
    out.raw(&[DW_AT_STMT_LIST, DW_FORM_SEC_OFFSET]);
    out.raw(&end);

    out.raw(&[ORIGIN, DW_TAG_SUBPROGRAM, no_children]);
    out.raw(&[DW_AT_INLINE, DW_FORM_DATA1, DW_AT_NAME, DW_FORM_STRP]);
    // Without this, some readers give the symbol's name for the innermost frame.
    out.raw(&[DW_AT_LINKAGE_NAME, DW_FORM_STRP]);
    out.raw(&end);

    out.raw(&[FUNCTION, DW_TAG_SUBPROGRAM, children]);
    out.raw(&extent);
    out.raw(&end);

    for (kind, has_children) in [(INLINED, children), (INLINED_LEAF, no_children)] {
        out.raw(&[kind, DW_TAG_INLINED_SUBROUTINE, has_children]);
        out.raw(&[
            DW_AT_ABSTRACT_ORIGIN,
            DW_FORM_REF4,
            DW_AT_RANGES,
            DW_FORM_SEC_OFFSET,
        ]);
        out.raw(&[
            DW_AT_CALL_FILE,
            DW_FORM_UDATA,
            DW_AT_CALL_LINE,
            DW_FORM_UDATA,
        ]);
        out.raw(&end);
    }

    out.raw(&[0]);
    out
}

/// Leaves room for the length of what follows, which `close` writes.
fn open(out: &mut Out) -> usize {
    out.number(4, 0);
    out.len() - 4
}

fn close(out: &mut Out, start: usize) {
    let length = out.len() - start - 4;
    out.set(start, 4, length);
}
