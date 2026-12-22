// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use antt::Term;
use drafts::{Writer, write};

type Draft = drafts::Draft<u64, u64, u64>;

const FAILS: u64 = 0;

const DEPTH: u64 = 1_000_000;

/// Writes each number as itself, and lists what it was asked for.
#[derive(Drop)]
struct Log(Vec<u64>);

impl Writer for Log {
    type Wanted = u64;

    type After = u64;

    type Error = u64;

    #[total]
    fn draft(&mut self, wanted: u64) -> Draft {
        self.0.push(wanted);
        Draft::Written(if wanted == FAILS {
            Err(self.0.len() as u64)
        } else {
            Ok(Term::Number(wanted))
        })
    }

    #[total]
    fn resume(&mut self, after: u64, written: Result<Term, u64>) -> Draft {
        self.0.push(after);
        Draft::Written(written)
    }
}

fn wanted(number: u64) -> Draft {
    Draft::Wanted(number)
}

fn record(numbers: &[u64]) -> Draft {
    let mut fields = Vec::new();
    for number in numbers {
        fields.push((format!("field-{number}"), wanted(*number)));
    }
    Draft::record(fields)
}

#[test]
fn parts_are_written_from_left_to_right() {
    let mut log = Log(Vec::new());
    let whole = wanted(1)
        .apply(wanted(2).lambda("x").then(3))
        .pair(record(&[4, 5]))
        .let_in("y", wanted(6).project("z"));

    assert!(write(&mut log, whole).is_ok());
    assert_eq!(log.0, vec![1, 2, 3, 4, 5, 6]);
}

#[test]
fn an_argument_can_be_written_before_its_function() {
    let mut log = Log(Vec::new());
    let written = write(&mut log, wanted(1).pass_to(wanted(2)));

    let Ok(Term::Apply(function, argument)) = &written else {
        panic!("it is an application");
    };
    assert!(matches!(&**function, Term::Number(2)));
    assert!(matches!(&**argument, Term::Number(1)));
    assert_eq!(log.0, vec![1, 2]);
}

#[test]
fn an_error_skips_later_parts_but_still_resumes() {
    let mut log = Log(Vec::new());
    let whole = record(&[1, FAILS, 2])
        .apply(wanted(FAILS).then(3))
        .then(4)
        .apply(wanted(5))
        .then(6);

    assert!(matches!(write(&mut log, whole), Err(2)));
    assert_eq!(log.0, vec![1, FAILS, 4, 6]);
}

fn deep() -> Draft {
    let mut whole = wanted(1);
    for turn in 0..DEPTH {
        whole = match turn % 3 {
            0 => whole.apply(wanted(1)),
            1 => wanted(1).apply(whole),
            _ => Draft::record(vec![
                (String::from("first"), wanted(1)),
                (String::from("second"), whole),
            ]),
        };
    }
    whole
}

#[test]
fn a_deep_draft_is_written() {
    let mut log = Log(Vec::new());

    assert!(write(&mut log, deep()).is_ok());
    assert_eq!(log.0.len() as u64, DEPTH + 1);
}

#[test]
fn a_deep_draft_is_dropped() {
    drop(deep());
}
