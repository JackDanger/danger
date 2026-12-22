// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a node generalizes (11.5).

use super::descent::{self, InClause};

use crate::depend::{self, Leaves};
use crate::deriv::NodeAt;
use crate::judge;
use crate::sem::{Ask, Asked, At, Client, Declared, Premise, Rule, Sem, Typed, Types, V, Var};
use crate::state::{Down, Entry, NodeRecord, Served, Standing, State, TargetPlace, TargetStep};
use crate::text::{Function, Pat, PatPlace};
use crate::tree::Alive;
use crate::why::{CallAt, FailedOf, Fault, Invariant, Made, ReachStart, Undesigned, Why};

/// Which of the two forms a node takes (11.4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Form {
    /// `ind y`.
    Ind,
    /// `rec y`.
    Rec,
}

/// A node that 11.3 and 11.4 have placed, before 11.5 is asked.
pub(super) struct Node<'a, 'f, T: Types> {
    /// y's position in Δ.
    pub y: usize,
    /// `ind` or `rec`.
    pub form: Form,
    /// X's declaration.
    pub declared: &'a Declared<T>,
    /// ps.
    pub ps: &'a [Typed<T::V>],
    /// ē.
    pub indices: &'a [Typed<T::V>],
    /// The calls that the node serves, each with its steps and with how many arguments an
    /// infinitary part has.
    pub served: Vec<(InClause<'f, T>, Vec<Down<T>>, usize)>,
    /// The calls that it leaves in S.
    pub left: Vec<InClause<'f, T>>,
    /// Where y is later than a split above at a type with a path constructor, so that S is the pool of the outermost
    /// such (11.3): the records of ALL such splits.
    pub beneath: Vec<&'a NodeRecord<T>>,
    /// In a block of functions declared together the reach is all of Δ₁ but the parameter columns, which stand
    /// first, whatever the calls write (11.9.4): the position at which it begins.
    pub whole: Option<usize>,
    /// The text on whose account the node stands.
    pub at: T::At,
}

/// The places at which an entry stands: a variable's, or each of a cube's dimensions'.
fn places<T: Types>(entry: &Entry<T>) -> Vec<&PatPlace<T>> {
    match entry {
        Entry::Variable(v) => v.place.iter().collect(),
        Entry::Cube(c) => c.places.iter().flatten().collect(),
    }
}

/// *The calls that count* (11.5): those that the node serves, together with those that it leaves in S
/// and that stand beneath one of its hypotheses. For `rec y` that is all that it leaves. For `ind y`
/// it is those in clauses beneath a case whose constructor is declared with a recursive field.
///
/// Which case a clause stands beneath is read off its open constraint at y's slot, since 4.7 can send a
/// pattern of another column there. A call of a pool (11.3) can stand in a clause that is not alive at
/// this node, being a neighboring case's: there it is read off the clause's own pattern at y's place,
/// so that every case of the split above counts the same calls.
fn that_count<'f, S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    alive: &[Alive<S::T>],
    node: &Node<'_, 'f, S::T>,
) -> Made<S, Vec<InClause<'f, S::T>>> {
    let mut count: Vec<InClause<'f, S::T>> = node.served.iter().map(|(c, ..)| *c).collect();
    if node.form == Form::Rec {
        count.extend(&node.left);
        return Ok(count);
    }
    let y = &st.delta[node.y];
    let slot = st.label.slot_of(y.key());
    let has_a_hypothesis = |pattern: &Pat<S::T>| match pattern {
        Pat::Con { cons, .. } => node
            .declared
            .pick(cons)
            .is_some_and(|(_, _, decl)| decl.fields.iter().any(|f| f.recursive.is_some())),
        // No constructor is written against y: the clause stands beneath every case.
        _ => true,
    };
    for c in &node.left {
        let counts = match alive.iter().find(|a| a.clause == c.clause.id) {
            Some(clause) => match slot.and_then(|slot| clause.open_at(slot).next()) {
                Some(pattern) => has_a_hypothesis(pattern),
                None => true,
            },
            None => {
                let written = match y.as_variable().and_then(|y| y.place.as_ref()) {
                    Some(place) => {
                        let pattern = descent::pattern_at(s, f, c.clause, place, c.call.at);
                        st.asked(
                            pattern,
                            s,
                            Asked::new(Rule::Reach, Premise::Declared),
                            &[],
                            node.at,
                        )?
                    }
                    None => None,
                };
                match written {
                    Some(descent::Written::Pat(pattern)) => has_a_hypothesis(pattern),
                    _ => true,
                }
            }
        };
        if counts {
            count.push(*c);
        }
    }
    Ok(count)
}

/// 11.5, "By the indices": what the reading of y's indices has in hand. A leaf may be a live entry before y, which
/// is thereby named; any other leaf is step 5's refusal.
struct Indices<'a, T: Types> {
    st: &'a State<T>,
    /// All of Δ: step 1's copy takes it whole, also the entries that would stay under a rule that binds again.
    /// Nothing is bound on its answer, and a whole telescope always has a copy, so 6.1's premise on what stays is
    /// not wanted.
    all: judge::AllStay<T>,
    /// y's position.
    y: usize,
    at: T::At,
    /// Where the walk stands.
    path: TargetPlace<T>,
    /// The earliest entry that a leaf has named so far, with the path to that leaf.
    earliest: Option<(usize, TargetPlace<T>)>,
    /// Every entry that a leaf has named ([`crate::state::Recursion::pinned`]).
    named: Vec<T::Var>,
}

impl<S: Sem> Leaves<S> for Indices<'_, S::T> {
    type No = Why<S::T>;
    type Stopped = FailedOf<S>;

    fn asked<R>(
        &self,
        s: &mut S,
        answer: Ask<R>,
        premise: Premise,
        t: Typed<V<S>>,
    ) -> Result<R, FailedOf<S>> {
        (self.st).asked(answer, s, Asked::new(Rule::Reach, premise), &[t], self.at)
    }

    /// t lives before Δ's first entry.
    fn names_nothing(&mut self, s: &mut S, t: Typed<V<S>>) -> Result<bool, FailedOf<S>> {
        let before = judge::holds_before(s, t, self.st.delta[0].key(), &self.all);
        Ok(self.asked(s, before, Premise::Index, t)?.is_some())
    }

    fn may_name(&mut self, x: Var<S>) -> bool {
        let Some(i) = self.st.position(x).filter(|&i| i < self.y) else {
            return false;
        };
        if self.earliest.as_ref().is_none_or(|(j, _)| i < *j) {
            self.earliest = Some((i, self.path.clone()));
        }
        self.named.push(x);
        true
    }

    fn no(&mut self, _: &mut S, leaf: Typed<V<S>>) -> Result<Option<Why<S::T>>, FailedOf<S>> {
        Ok(Some(Why::IndexLeaf {
            y: self.st.tell(&self.st.delta[self.y]),
            path: self.path.clone(),
            leaf,
        }))
    }

    fn enter(&mut self, step: TargetStep<S::T>) {
        self.path.path = self.path.path.then(step);
    }

    fn leave(&mut self) {
        self.path.path = self.path.path.before();
    }
}

/// Why the reach starts at e₀, for a refusal that is certain. Where a call's text starts it, the words can say more if
/// e₀'s type has one element: what the call writes there converts with e₀, so to write e₀ itself is the remedy. That is
/// sought in the second run alone (18.2), and only the words of the refusal depend on it.
fn told<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    mut start: ReachStart<S::T>,
    e0: &Entry<S::T>,
    at: At<S>,
) -> Made<S, ReachStart<S::T>> {
    if let ReachStart::Call { one_element, .. } = &mut start
        && let Some(e) = e0.as_variable()
        && s.seeking()
    {
        let by = Asked::new(Rule::Reach, Premise::TypeHead);
        let one = judge::elements(s, e.bound.ty);
        *one_element = st.asked(one, s, by, &[e.bound.typed()], at)?.is_ok();
    }
    Ok(start)
}

/// 11.5 whole: where the reach starts, its three premises, and what the node keeps for its calls.
pub(super) fn find<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    alive: &[Alive<S::T>],
    node: Node<'_, '_, S::T>,
) -> Made<S, NodeAt<S::T>> {
    let at: At<S> = node.at;
    let y = &st.delta[node.y];
    let by_declared = Asked::new(Rule::Reach, Premise::Declared);

    // By the calls' text: every entry that stands at a place at which some call that counts does not
    // repeat. Only the earliest matters.
    //
    // Where the node stands beneath splits that y is later than (`Node::beneath`, 11.3), every call that counts is
    // read only at the places that `super::later` accepts for EACH of them; elsewhere only the calls of clauses alive
    // here are read. A neighboring case's clause writes another constructor in such a split's column, so read at a
    // place beneath this case's constructor its call would name this case's field and draw the reach back across
    // the cube. That holds of an inner such split as of the outermost: neither restricts the pool (11.3 (a)).
    let count = that_count(s, f, st, alive, &node)?;
    let of_this_case = |c: &InClause<'_, S::T>| alive.iter().any(|a| a.clause == c.clause.id);
    let mut start: Option<(usize, ReachStart<S::T>)> = (node.whole)
        .filter(|first| *first < node.y)
        .map(|first| (first, ReachStart::Block));
    // A block does not read the calls' text: its reach starts as above, whatever they write (11.9.4).
    if node.whole.is_none() {
        'entries: for (i, entry) in st.delta[..node.y].iter().enumerate() {
            for place in places(entry) {
                let all_are_read = node.beneath.iter().all(|n| super::later(n, place));
                for c in count.iter().filter(|c| all_are_read || of_this_case(c)) {
                    let repeats = descent::repeats(s, f, *c, super::read_at(alive, c, place));
                    if !st.asked(repeats, s, by_declared, &[], at)? {
                        let call = CallAt::of(c.call);
                        let place = place.clone();
                        // (`one_element` is for the words, and is sought where a refusal is certain: `told`.)
                        let by_a_call = ReachStart::Call {
                            call,
                            place,
                            one_element: false,
                        };
                        start = Some((i, by_a_call));
                        break 'entries;
                    }
                }
            }
        }
    }

    // By the indices. Every index is read to its end, whatever the text has named: step 5 refuses.
    let mut reading = Indices {
        st,
        all: judge::whole_from(st, st.delta[0].key()),
        y: node.y,
        at,
        path: TargetPlace::index(0),
        earliest: None,
        named: Vec::new(),
    };
    for (k, t) in node.indices.iter().enumerate() {
        reading.path = TargetPlace::index(k);
        if let Some(why) = depend::read_down(s, &mut reading, *t, at)? {
            return Err(st.refused(s, why, at).into());
        }
    }
    let pinned = std::mem::take(&mut reading.named);
    if let Some((i, path)) = reading.earliest
        && start.as_ref().is_none_or(|(j, _)| i < *j)
    {
        start = Some((i, ReachStart::Index(path)));
    }

    // With an empty reach, read y for e₀.
    let first = start.as_ref().map_or(node.y, |(i, _)| *i);
    let e0 = &st.delta[first];

    // Premise 2: nothing stays from e₀ to y, and no cube there has a face. It is a matter of sorts and
    // positions, and is held first: with it the copy from e₀ is well typed up to y.
    for (i, entry) in st.delta.iter().enumerate().take(node.y).skip(first) {
        let has_a_face = entry.as_cube().is_some_and(|cube| !cube.faces.is_empty());
        if has_a_face || st.standing(i) == Standing::Stays {
            let (_, starts_there_for) = start
                .clone()
                .expect("an entry stands from e₀ to y, so something has named e₀");
            let why = Why::ReachNotMovable {
                starts_there_for: told(s, st, starts_there_for, e0, at)?,
                y: st.tell(y),
                first_of_the_reach: st.tell(e0),
                entry: st.tell(entry),
            };
            return Err(st.refused(s, why, at).into());
        }
    }

    // 15.6, with 11.8, 4: `f r̄` is a function of all of Δᵍ, and the hypothesis is one of what the node binds again. So a
    // node that serves a call has no entry of Δᵍ that stays, wherever it stands: an earlier split has put what stays
    // before what it bound again, y among that. (A block has none: 11.9.3, 4.)
    if let Some((c, ..)) = node.served.first()
        && let Some(i) = (0..st.delta.len())
            .find(|&i| st.delta[i].brought_in().is_some() && st.standing(i) == Standing::Stays)
    {
        let why = Why::NotDesigned {
            entry: Some(st.tell(&st.delta[i])),
            what: Undesigned::BroughtInThatStays,
        };
        return Err(st.refused(s, why, c.call.at).into());
    }

    // What the copy from e₀ takes (6.1): e₀ and every movable entry after it.
    let from = st.copy_from(e0.key(), None, &[]);

    // Premise 3, which 6.1 has asked before any other use of that copy.
    let stays = judge::what_stays(
        s,
        st,
        e0.key(),
        Asked::new(Rule::Reach, Premise::Stays),
        &from,
    );
    let stays = match st.asked(stays, s, Asked::new(Rule::Reach, Premise::Stays), &[], at)? {
        Ok(stays) => stays,
        Err((entry, no)) => {
            // `judge::what_stays` was given `st` and a copy taken from it, so the entry that it names is live.
            let entry = st.position(entry.var).map(|i| st.tell(&st.delta[i]));
            let why = Why::StaysOver {
                entry: entry.expect("what stays is live"),
                not_before: Box::new(no.told(st)),
            };
            return Err(st.refused(s, why, at).into());
        }
    };

    // Premise 1: ps lives before e₀. Its witness is what the node's term spells (11.6, 17.3).
    let mut parameters = Vec::new();
    for (k, p) in node.ps.iter().enumerate() {
        let by = Asked::new(Rule::Reach, Premise::Parameters);
        let before = judge::lives_before(s, *p, e0.key(), by, &stays);
        let yes = match st.asked(before, s, by, &[*p], at)? {
            Ok(yes) => yes,
            Err(no) => {
                let why = match &start {
                    Some((_, start)) => Why::ParametersInTheReach {
                        y: st.tell(y),
                        first_of_the_reach: st.tell(e0),
                        starts_there_for: told(s, st, start.clone(), e0, at)?,
                        parameter: k as u32,
                        not_before: Box::new(no.told(st)),
                    },
                    // y's own type would be typed over y or over what follows it.
                    None => Why::Internal(Fault::StateBroken {
                        invariant: Invariant::Telescope,
                        state: st.told(),
                    }),
                };
                return Err(st.refused(s, why, at).into());
            }
        };
        let witness = judge::witness(s, yes, Client::Parameters);
        match st.asked(
            witness,
            s,
            Asked::new(Rule::Reach, Premise::Witness),
            &[*p],
            at,
        )? {
            Ok(witnessed) => parameters.push(witnessed),
            Err(fault) => return Err(st.refused(s, Why::Internal(fault), at).into()),
        }
    }

    // What the node keeps for its calls (11.8).
    let sigma = &st.delta[first..node.y];
    let mut serves = Vec::new();
    for (c, steps, applied) in node.served {
        // "Repeats" is said of a function's calls of itself alone (11.9.1).
        let of_itself = c.call.of == f.id;
        let mut repeats: Vec<u32> = Vec::new();
        if of_itself {
            for place in sigma.iter().flat_map(places) {
                let again = descent::repeats(s, f, c, super::read_at(alive, &c, place));
                let column = place.column as u32;
                if st.asked(again, s, by_declared, &[], at)? && !repeats.contains(&column) {
                    repeats.push(column);
                }
            }
        }
        serves.push(Served {
            call: c.call.id,
            steps,
            applied,
            repeats,
            of: c.call.of.0 as usize,
        });
    }
    // (in the order of the calls' numbers, by which they are looked up: [`crate::state::served_among`])
    serves.sort_by_key(|served| served.call);
    Ok(NodeAt {
        reach: sigma.iter().map(Entry::key).collect(),
        serves,
        stays,
        parameters,
        block: None,
        pinned,
    })
}
