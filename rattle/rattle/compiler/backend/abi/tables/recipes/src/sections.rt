// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recipe's header, and the pieces to which that leads.

ghost {
  from Rattle.recipes.specs.Drafts use
    Draft, Finishes, PlansOne, no_draft, with_body, with_head, with_piece, with_plan,
    with_word_count
};
ghost { from Rattle.recipes.specs.Fitting use AreLoose, IsBody, units_in };
ghost { from Rattle.recipes.specs.Order use IsOrdered };
ghost { from Rattle.recipes.types use data-Datum as Datum };
ghost { from RattleLemmas.Results use IfOk };

use crate::Error;
use crate::data::{Data, Datum, Operand};
use crate::format::step;
use crate::frame::{Frame, unit_count};
use crate::graph::Graph;
use crate::plan::{Plan, Work};
use crate::writer::{Written, write};
use mir::Ty;
use std::marker::Model;

pub const END: Datum = Datum::Number(step::END as u64);

#[derive(Drop)]
pub struct Sections {
    head: Data,
    body: Data,
    /// How many words the item's tables have below their address.
    word_count: usize,
    /// The place after the body.
    next: u64,
    /// These two are buffers for `finish`.
    whole_head: Data,
    frame: Frame,
    ghost invariant: {
        AreLoose head
          × IsBody body
          × (units_in body < 2 ^ 64 → next ≡ units_in body)
    },
}

impl Model for Sections {
    ghost Value = { Draft };

    ghost Sections = {
        λ head body word_count next whole_head frame. record { head = head; body = body; word_count = word_count }
    };
}

impl Sections {
    pub fn new() -> Sections {
        Sections {
            head: Data::new(),
            body: Data::new(),
            word_count: 0,
            next: 0,
            whole_head: Data::new(),
            frame: Frame::new(),
        }
    }

    pub fn start(&mut self, word_count: usize)
        ensures { self.new ≡ no_draft word_count }
    {
        self.head.clear();
        self.body.clear();
        self.word_count = word_count;
        self.next = 0;
    }

    pub fn word_count(&self) -> usize
        ensures { result ≡ self.now.word_count }
    {
        self.word_count
    }

    fn set_word_count(&mut self, count: usize)
        ensures { self.new ≡ with_word_count self.old count }
    {
        self.word_count = count;
    }

    pub fn push_head(&mut self, more: &[Datum])
        requires { AreLoose more.now }
        ensures { self.new ≡ with_head self.old more.now }
    {
        self.head.push_all(more);
    }

    pub fn push_body(&mut self, more: &[Datum])
        requires { AreLoose more.now }
        ensures { self.new ≡ with_body self.old more.now }
    {
        self.next = self.next.saturating_add(unit_count(more));
        self.body.push_all(more);
    }

    fn push_mark(&mut self) -> u64
        ensures { self.new ≡ with_body self.old [ Datum.Mark result ] }
    {
        self.body.push(Datum::Mark(self.next));
        self.next
    }

    /// Gives its place.
    pub fn add_piece(&mut self, piece: &[Datum]) -> u64
        requires { AreLoose piece.now }
        ensures { self.new ≡ with_piece self.old result piece.now }
    {
        let place = self.push_mark();
        self.push_body(piece);
        place
    }

    /// Gives the place of its steps.
    pub fn add_plan(&mut self, plan: &Plan, ending: &[Datum]) -> u64
        requires { AreLoose plan.now.steps × AreLoose ending.now }
        ensures { self.new ≡ with_plan self.old result plan.now ending.now }
    {
        let place = self.add_piece(plan.steps());
        self.push_body(ending);
        self.set_word_count(plan.limit());
        place
    }

    /// The header begins with `start`.
    pub fn finish(&mut self, start: &[Datum]) -> Result<Written, Error>
        requires { AreLoose start.now × 0 < units_in start.now }
        ensures { IfOk result (Finishes start.now self.old) }
    {
        self.whole_head.clear();
        self.whole_head.push_all(start);
        self.whole_head.push_all(self.head.as_slice());

        // The first word below a descriptor's address is its code.
        let globals = self.word_count.saturating_sub(1);
        let (head, body) = (self.whole_head.as_slice(), self.body.as_slice());
        write(head, body, globals, &mut self.frame)
    }
}

/// Plans the steps for one type or witness, and says where they leave it.
pub fn plan_one(
    graph: &Graph,
    ty: Ty,
    first: usize,
    plan: &mut Plan,
    work: &mut Work,
) -> Result<Operand, Error>
    requires { IsOrdered graph.now }
    ensures { IfOk result (PlansOne graph.now ty first plan.new) }
{
    let value = graph.ty(ty)?;
    plan.make(graph.nodes(), &[value], &[], first, work)?;
    Ok(plan.operand(work.cells(), value))
}
