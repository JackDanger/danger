// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a rule matched, as a tree in one flat list.

ghost { from Rattle.expansion.specs.Nodes use PointsBack };

use crate::fragment::Value;
use crate::rules::Variable;
use crate::token::Group;

/// What the matcher records for the rule's body.
#[derive(Clone, Copy)]
pub(crate) enum Event<'a> {
    Bind(Variable, Value<'a>),
    /// Starts a repetition.
    Enter(Group),
    /// Starts one of its iterations.
    Iterate(Group),
}

impl Event<'_> {
    /// All the events between the two have to be inside this one.
    fn is_parent_of(&self, later: &Event<'_>) -> bool {
        match (self, later) {
            (Event::Enter(group), Event::Iterate(iterated)) => group.open == iterated.open,
            (Event::Iterate(group), Event::Bind(variable, _)) => group.holds(variable.name),
            (Event::Iterate(group), Event::Enter(inner)) => group.holds(inner.open),
            _ => false,
        }
    }
}

#[derive(Clone, Copy)]
struct Node<'a> {
    event: Event<'a>,
    /// The nodes inside it are those from this index up to its own.
    first_inside: usize,
}

/// The events of a match, from the last to the first. So a node comes after those inside it.
#[derive(Drop)]
pub(crate) struct Matched<'a> {
    nodes: Vec<Node<'a>>,
    ghost points_back: { PointsBack nodes },
}

impl<'a> Matched<'a> {
    pub(crate) fn new() -> Self {
        Matched { nodes: Vec::new() }
    }

    /// Adds the event that came before all those so far.
    pub(crate) fn add_earlier(&mut self, event: Event<'a>) {
        let first_inside = self.first_inside(&event);
        self.nodes.push(Node {
            event,
            first_inside,
        });
    }

    fn first_inside(&self, earlier: &Event<'_>) -> usize
        ensures { result ≤ length self.now.nodes }
    {
        let mut first = self.nodes.len();
        while first > 0 && earlier.is_parent_of(&self.nodes[first - 1].event) {
            first = self.nodes[first - 1].first_inside;
        }
        first
    }

    /// The trees that are in no repetition.
    pub(crate) fn outermost(&self) -> Trees<'_> {
        Trees {
            matched: self,
            start: 0,
            end: self.nodes.len(),
        }
    }

    /// All that a variable matched, in any iteration.
    pub(crate) fn values_of(&self, variable: Variable) -> Vec<Value<'a>> {
        let mut values = Vec::new();
        for node in self.nodes.iter().rev() {
            if let Event::Bind(bound, value) = node.event
                && bound == variable
            {
                values.push(value);
            }
        }
        values
    }
}

/// A variable's value, a repetition with its iterations, or an iteration with what it matched.
#[derive(Clone, Copy)]
pub(crate) struct Tree<'a> {
    pub(crate) event: &'a Event<'a>,
    pub(crate) children: Trees<'a>,
}

impl Tree<'_> {
    pub(crate) fn binds(self, variable: Variable) -> bool {
        match self.event {
            Event::Bind(bound, _) => *bound == variable,
            Event::Enter(group) | Event::Iterate(group) => group.holds(variable.name),
        }
    }
}

/// Trees that have the same parent, by the range of their nodes.
#[derive(Clone, Copy)]
pub(crate) struct Trees<'a> {
    matched: &'a Matched<'a>,
    start: usize,
    end: usize,
    ghost in_range: { end ≤ length matched.now.nodes },
}

impl<'a> Trees<'a> {
    /// Takes the one that matched first.
    fn take_first(&mut self) -> Option<Tree<'a>> {
        if self.end <= self.start {
            return None;
        }
        let (matched, index) = (self.matched, self.end - 1);
        let node = &matched.nodes[index];
        self.end = node.first_inside;
        Some(Tree {
            event: &node.event,
            children: Trees {
                matched,
                start: node.first_inside,
                end: index,
            },
        })
    }

    pub(crate) fn add_to(mut self, list: &mut Vec<Tree<'a>>) {
        while let Some(tree) = self.take_first() {
            list.push(tree);
        }
    }

    pub(crate) fn to_vec(self) -> Vec<Tree<'a>> {
        let mut list = Vec::new();
        self.add_to(&mut list);
        list
    }
}
