// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies terms from another table.

ghost { from Rattle.mir_optimizer.specs.Steps.Importing use HasImported, IsImporting, importing };
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, Learns, count_of };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from Rattle.stack.specs.Pieces use Ends, in_pieces };
ghost { from RattleLemmas.Options use IfSome };

use super::{Node, TermId, Terms, is_same_term};
use base::SmallVec;
use stack::{Machine, Step, run};

#[derive(Clone, Copy)]
pub struct Foreign<'x, 'b> {
    table: &'x Terms<'b>,
    term: TermId,
}

/// A term, and the copies of its arguments so far.
#[derive(Drop)]
pub struct Importing<'x, 'b> {
    table: &'x Terms<'b>,
    node: &'x Node,
    arguments: SmallVec<TermId>,
}

type Next<'x, 'b> = Step<Foreign<'x, 'b>, Importing<'x, 'b>, TermId>;

impl<'a> Terms<'a> {
    /// Copies a term from another table, unless it is here already.
    pub fn import(&mut self, other: &Terms<'_>, term: TermId) -> TermId
        requires { term < count_of other.now }
        ensures learns { Learns self.old self.new λ _. ⊤ }
        ensures items { KeepsItems self.old self.new }
        ensures has { result < count_of self.new }
    {
        run(self, Foreign { table: other, term })
    }
}

impl<'a, 'x, 'b> Machine<Foreign<'x, 'b>> for Terms<'a> {
    type Frame = Importing<'x, 'b>;

    type Value = TermId;

    ghost contract = { lifted (in_pieces importing) };

    #[inline(always)]
    fn start(&mut self, foreign: Foreign<'x, 'b>) -> Next<'x, 'b> {
        let node = foreign.table.node(foreign.term);
        if let Some(found) = find_copy(self, foreign.table, foreign.term) {
            return Step::Done(found);
        }
        import_rest(
            self,
            Importing {
                table: foreign.table,
                node,
                arguments: SmallVec::new(),
            },
        )
    }

    #[inline(always)]
    fn resume(&mut self, mut it: Importing<'x, 'b>, argument: TermId) -> Next<'x, 'b> {
        it.arguments.push(argument);
        import_rest(self, it)
    }
}

/// Terms with the same hash take the keys that follow it. Trying them all means that a shared
/// argument is copied once.
fn find_copy(terms: &Terms<'_>, other: &Terms<'_>, term: TermId) -> Option<TermId>
    requires { term < count_of other.now }
    ensures { IfSome result λ found. found < count_of terms.now }
{
    let mut key = other.node(term).hash;
    loop {
        let found = terms.find(key)?;
        if is_same_term(terms, found, other, term) {
            return Some(found);
        }
        key = key.wrapping_add(1);
    }
}

#[inline(always)]
fn import_rest<'x, 'b>(to: &mut Terms<'_>, it: Importing<'x, 'b>) -> Next<'x, 'b>
    requires { IsImporting to.old it }
    ensures { Ends importing (HasImported to.old) to.new result }
{
    let (table, wanted, done) = (it.table, it.node.arguments.as_slice(), it.arguments.len());
    if done < wanted.len() {
        let term = wanted[done];
        Step::Call(Foreign { table, term }, it)
    } else {
        Step::Done(to.intern(it.node.head, it.arguments.as_slice()))
    }
}
