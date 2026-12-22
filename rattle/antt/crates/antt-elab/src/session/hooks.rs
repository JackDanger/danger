// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a test plants and sees at the kernel's door, on the thread that checks.

use super::Elaborating;
use antt_tree::bytes::Bytes;
use antt_tree::made::{About, Answer, Part, Role, What};
use std::cell::{Cell, RefCell};

thread_local! {
    /// Where the kernel is handed the text's definition `liar` in place of its `honest`.
    pub(crate) static LIES: Cell<Option<Lies>> = const { Cell::new(None) };
    /// The clauses of the declaration so named, its helpers' and local forms' among them, are said not to hold.
    pub(crate) static SPOIL_THE_CLAUSES_OF: RefCell<Option<String>> = const { RefCell::new(None) };
    /// Clauses that are asked together are said not to hold, so that each is asked alone.
    pub(crate) static ONE_BY_ONE: Cell<bool> = const { Cell::new(false) };
    /// The clause or case that begins at this byte is said not to hold.
    pub(crate) static NO_AT: Cell<Option<u32>> = const { Cell::new(None) };
    /// The question whether the clauses of the declaration so named hold unwinds.
    pub(crate) static UNWIND_IN_THE_CLAUSE_CHECK: RefCell<Option<(String, UnwindKind)>> = const { RefCell::new(None) };
    /// `simp` tries every equation at every place.
    pub(crate) static EVERY_EQUATION_IS_TRIED: Cell<bool> = const { Cell::new(false) };
    /// What `search` may take for building records, and for the parts of a goal.
    pub(crate) static COUNTS_OF_SEARCH: Cell<[Option<u64>; 2]> = const { Cell::new([None; 2]) };
    /// What happens on disk while an editor's analysis runs, once its check has looked.
    pub(crate) static AFTER_THE_CHECK: Cell<Option<Box<dyn FnOnce()>>> = const { Cell::new(None) };
    /// Each question that the kernel has answered.
    pub(crate) static ASKED: RefCell<Vec<Asked>> = const { RefCell::new(Vec::new()) };
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Lies {
    Everywhere,
    InTheClauseCheck,
    /// in what holds the text of an `unfold … in`
    InForms,
    /// in every item, and the core holds what is kept to what it has put
    InItems,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum UnwindKind {
    Panic,
    Limit,
}

#[derive(Clone, PartialEq, Debug)]
pub(crate) struct Asked {
    /// the group's first name
    pub by: String,
    pub about: About,
    /// the byte at which a refusal stands
    pub at: u32,
    /// holds, differs, refused or limit
    pub answer: &'static str,
}

fn spoiled(declares: &[String]) -> bool {
    SPOIL_THE_CLAUSES_OF.with_borrow(|it| it.as_ref().is_some_and(|it| declares.contains(it)))
}

pub(super) fn keeps_clauses(declares: &[String]) -> bool {
    !ONE_BY_ONE.get() && !spoiled(declares)
}

/// The door, for the group that declares these names.
#[expect(clippy::disallowed_methods, reason = "a test's look lists no read")]
pub(super) fn put(el: &RefCell<&mut Elaborating>, part: &Part, declares: &[String]) -> Answer {
    let a_clause = part.what == What::Question(About::Clause);
    let ours = |it: &Option<(String, _)>| {
        it.as_ref()
            .filter(|it| declares.contains(&it.0))
            .map(|it| it.1)
    };
    match UNWIND_IN_THE_CLAUSE_CHECK
        .with_borrow(ours)
        .filter(|_| a_clause)
    {
        Some(UnwindKind::Panic) => panic!("(test hook)"),
        Some(UnwindKind::Limit) => antt_values::limit::limit(antt_values::Limit::Steps),
        None => {}
    }
    let id = |name: &str| {
        (el.borrow()
            .globals
            .lookup(&format!("{}{name}", el.borrow().kernel_prefix)))
        .map(|d| d.0)
    };
    let lies = LIES.get().is_some_and(|it| match it {
        Lies::Everywhere => true,
        Lies::InTheClauseCheck => a_clause || part.what == What::Def(Role::Clauses),
        Lies::InForms => matches!(part.what, What::Def(Role::Form | Role::HolderOfAForm)),
        Lies::InItems => !matches!(part.what, What::Question(_)),
    });
    let names = [id("honest"), id("liar")].map(|it| it.filter(|_| lies).unwrap_or(u32::MAX));
    let (bytes, an_equation) = naming(&part.bytes, names);
    let no = spoiled(declares) || NO_AT.get() == Some(part.place.start);
    if a_clause && (no || ONE_BY_ONE.get() && !an_equation) {
        return Answer::Differ;
    }
    let said = el.borrow_mut().put(&Part {
        bytes,
        ..part.clone()
    });
    if let What::Question(about) = part.what {
        let answer = match said {
            Answer::Yes => "holds",
            Answer::Differ => "differs",
            Answer::No(..) => "refused",
            Answer::Limit(..) => "limit",
        };
        let (by, at) = (
            declares.first().cloned().unwrap_or_default(),
            part.place.start,
        );
        ASKED.with_borrow_mut(|all| {
            all.push(Asked {
                by,
                about,
                at,
                answer,
            })
        });
    }
    said
}

/// The part (docs/kernel/wire.md) with the definition `to` wherever a node names `from`, and whether it asks if two terms are equal.
fn naming(part: &[u8], [from, to]: [u32; 2]) -> (Vec<u8>, bool) {
    struct Reader<'a>(&'a [u8], [u64; 2]);
    impl Reader<'_> {
        fn number(&mut self) -> u64 {
            u64::take(&mut self.0).expect("a part")
        }
        fn skip(&mut self, n: u64) {
            (0..n).for_each(|_| _ = self.number());
        }
        fn each(&mut self, one: impl Fn(&mut Self)) {
            (0..self.number()).for_each(|_| one(self));
        }
        fn text(&mut self) {
            let len = self.number() as usize;
            self.0 = &self.0[len..];
        }
        /// A name (0) or a level (1), which is written out where it is new.
        fn kept(&mut self, k: usize) {
            if self.number() == self.1[k] {
                self.1[k] += 1;
                match k {
                    0 => self.text(),
                    _ => (self.skip(1), self.each(|r| r.skip(2))).1,
                }
            }
        }
    }
    let (mut r, mut out, mut done) = (Reader(part, [0; 2]), Vec::new(), 0);
    let judges = r.number() == 5;
    r.skip(u64::from(!judges));
    for _ in 0..r.number() {
        match r.number() {
            tag @ (1 | 11 | 13..=15) => {
                let at = part.len() - r.0.len();
                if r.number() == u64::from(from) && tag == 1 {
                    out.extend(&part[done..at]);
                    to.put(&mut out);
                    done = part.len() - r.0.len();
                }
                r.skip(matches!(tag, 11 | 13 | 14).into());
                r.each(|r| r.kept(1));
            }
            16..=19 | 23 | 24 | 26 => {}
            0 | 25 | 36 | 37 | 49 => r.skip(1),
            3 | 7 | 20..=22 | 30 | 32 => r.skip(2),
            35 => r.skip(3),
            39 | 40 | 43 => r.skip(4),
            4 => r.kept(1),
            8 | 9 => r.each(|r| (r.kept(0), r.skip(1)).1),
            10 => (r.skip(1), r.kept(0)).1,
            2 => (r.kept(0), r.skip(3)).1,
            5 => (r.kept(0), r.skip(2)).1,
            6 | 27..=29 | 31 | 33 => (r.kept(0), r.skip(1)).1,
            12 => (r.skip(2), r.each(|r| r.skip(1))).1,
            48 => (r.text(), r.text()).1,
            _ => r.each(|r| r.skip(1)),
        }
    }
    out.extend(&part[done..]);
    (
        out,
        judges && (r.each(|r| r.skip(1)), r.each(Reader::text), r.number()).2 == 2,
    )
}
