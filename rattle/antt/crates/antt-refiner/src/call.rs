// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names and applications; implicit and level arguments (s4 §4.2, §4.5, §4.11).

use crate::ahead::Needs;
use crate::drive::{blames_the_text, emptied};
use crate::fit::{At, Call, LevelArgs, Slot};
use crate::hover::{self, Noted};
use crate::rules::of_a_term;
use crate::skeleton::Implicit;
use crate::told::{blank, sym};
use crate::unify::Pair;
use crate::wait::{Late, On, Role, Site, Speaks, Until, When};
use crate::{Cx, El, Goal, Out, Res};
use antt_tree::finding::parts::{BinderSort, InACall, NoDimension};
use antt_tree::finding::{
    BlankOrigin, ExpectedFunctionType, ImplicitRequired, Shown, Thing, TypeMismatch,
};
use antt_tree::made::Shows;
use antt_tree::rows::Kernel;
use antt_tree::syntax::{Arg, ArgKind, ArgLabel, List, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::cube::FIELDS;
use antt_values::hash::Map;
use antt_values::hold::Held;
use antt_values::level::FIRST_BLANK;
use antt_values::{
    BitSet, ConId, DataId, DefId, Entry, Kind, Labels, Lenv, Level, Levels, Name, Node, Open,
    RecId, Scope, Tag, Tm, Val, View,
};

#[derive(Default)]
pub struct State {
    pub slots: Vec<Slot>,
    pub values: Vec<Val>,
    terms: Vec<Tm>,
    pub levels: Vec<Level>,
    /// of each call, whether it will ask for its expected type
    pub ahead: Vec<Option<bool>>,
    pub holds_a_call: Vec<Option<bool>>,
    pub levels_in: Map<Tm, BitSet>,
    /// the parts of texts that did not fit, and how much was known then
    pub missed: Map<([usize; 2], u32, Tm, Val, bool), [u32; 4]>,
    pub most_missed: usize,
    pub met_again: usize,
    pub heads: crate::head::State,
    pub cons: crate::con::State,
    /// for words: text is being read again
    reads_anew: bool,
    /// the place of the refusal that last came of such a reading
    told_anew: Option<Place>,
}

impl State {
    /// The state for another run, which keeps what has been allocated.
    pub fn again(mut self) -> State {
        self.slots.clear();
        self.values.clear();
        self.terms.clear();
        self.levels.clear();
        State {
            slots: self.slots,
            values: self.values,
            terms: self.terms,
            levels: self.levels,
            levels_in: emptied(self.levels_in),
            heads: self.heads.again(),
            cons: self.cons.again(),
            ..State::default()
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Const {
    Def(DefId),
    Data(DataId, u32),
    Record(RecId),
    PathCon(ConId),
    /// a point constructor, as the function of its type's parameters and its fields
    Con(ConId),
    /// a point constructor that is short of fields, for which the last variables stand in its term
    Short(ConId),
}

/// What the first places of a constant's telescope hold, which no text writes.
#[derive(Clone, Copy)]
pub enum Leading {
    /// so many parameters of the blocks around
    Blocks(u32),
    /// the parameters of this data type
    ParamsOf(Val),
    /// the parameters in this tuple; `Val::STAR` stands for one that is to be found
    Shown(Val),
    /// the parts of this tuple, which a `use` line passes
    Passed(Val),
    /// the parameters of the type that a constructor states: so many of the blocks around, of so many in all
    Stated(u32, u32),
}

#[derive(Clone, Copy)]
pub enum Head {
    /// a term and its type
    Term(Out, Val),
    /// a constant with its closed type
    Const(Const, Tm, LevelArgs, Leading),
}

/// What is applied so far.
#[derive(Clone, Copy)]
pub struct Prefix {
    pub head: Head,
    /// the implicit places from here on
    pub skeleton: u32,
    pub thing: Thing,
    pub at: Place,
}

#[derive(Clone, Copy)]
pub enum Give {
    Text(TmId),
    Named(ArgLabel, TmId),
    Levels,
    /// a term in hand and its type
    Have(Out, Val),
}

/// The arguments that are left: those of the text, then others. Each has the place of the application up to it.
#[derive(Clone, Copy)]
pub struct Gives<'g> {
    pub text: List<Arg>,
    pub more: &'g [(Give, Place)],
}

/// How a spine ends.
#[derive(Clone, Copy)]
pub enum End {
    /// an explicit argument follows: what stands before its place is put in
    More,
    /// the implicit places at the end stay
    Keep,
    Synth,
    Check(Goal),
}

/// What a spine has come to.
#[derive(Clone, Copy)]
pub struct Applied {
    pub out: Out,
    pub ty: Val,
    pub skeleton: u32,
}

/// How far an argument can do without its domain.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Infers {
    /// it states its type
    Yes,
    /// it states its type, but for what the expected type is to tell
    ByItsGoal,
    No,
}

/// What gives a place its value.
pub type Make<'a> = &'a mut dyn FnMut(&mut El<'_, '_>, &mut Call, usize, Val) -> Res;

/// Whether the result has met the goal.
#[derive(Clone, Copy, PartialEq)]
enum Met {
    No,
    /// it was matched, and the match could not tell
    Tried,
    Yes,
}

#[derive(Clone, Copy)]
struct Spine<'g> {
    cx: Cx,
    /// the whole application
    e: TmId,
    at: Place,
    end: End,
    want: bool,
    /// the arguments' values are wanted
    reads: bool,
    /// what is given beside the text: of a section, its operands and the variables for its open places
    more: &'g [(Give, Place)],
    /// where the terms of the arguments begin
    terms: usize,
    /// the note of its head, for hovers
    head: u32,
}

impl El<'_, '_> {
    fn next_given(&self, gives: Gives) -> Option<(Give, Place)> {
        match self.tree[gives.text].first() {
            None => gives.more.first().copied(),
            Some(arg) => Some((
                match arg.kind {
                    ArgKind::Explicit(e) => Give::Text(e),
                    ArgKind::Named(label, e) => Give::Named(label, e),
                    ArgKind::Levels(_) => Give::Levels,
                },
                arg.upto,
            )),
        }
    }

    /// A name, an application or a projection.
    pub fn check_spine(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        let (h, text) = self.head_and_args(e);
        if let Text::Blank | Text::Proj(..) | Text::ProjN(..) = self.tree[h]
            && self.is_printed_blank(e)
        {
            return self.check_printed_blank(cx, e, goal);
        }
        if let Text::Con(_) | Text::OwnCon(..) = self.tree[h] {
            return self.check_con(cx, e, h, Gives { text, more: &[] }, goal);
        }
        Ok(self.whole_call(cx, e, End::Check(goal), goal.want)?.out)
    }

    /// A name, an application or a projection, synthesized.
    pub fn synth_spine(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
        let it = self.whole_call(cx, e, End::Synth, want)?;
        Ok((it.out, it.ty))
    }

    pub fn head_and_args(&self, e: TmId) -> (TmId, List<Arg>) {
        match self.tree[e] {
            Text::App(h, args) => (h, args),
            _ => (e, List::EMPTY),
        }
    }

    pub fn whole_call(&mut self, cx: Cx, e: TmId, end: End, want: bool) -> Res<Applied> {
        let (h, mut text) = self.head_and_args(e);
        if let Text::Con(_) | Text::OwnCon(..) = self.tree[h] {
            let keeps = matches!(end, End::Keep);
            return self.synth_con(cx, e, h, Gives { text, more: &[] }, (keeps, want));
        }
        let more = &[][..];
        if let Text::Sibling(d) = self.tree[h]
            && let Some(prefix) = self.compiled_head(cx, h, d, &mut text)
        {
            self.at_its_own_levels(cx, d, e)?;
            self.hover_head(cx, e, prefix);
            let it = self.apply(cx, e, prefix, Gives { text, more }, end, false)?;
            let out = self.served(cx, e, it, matches!(end, End::Check(_)))?;
            return Ok(Applied { out, ..it });
        }
        if let End::Check(_) = end {
            self.matches.heads_a_check(self.tree, h);
        }
        if let Text::Proj(r, _) | Text::ProjN(r, ..) = self.tree[h] {
            let (out, ty) = self.synth(cx, r, true)?;
            let (out, ty) = self.unwrapped(cx, self.tree.at(h), out, ty)?;
            let f = self.m.former(ty);
            let rest = move |el: &mut El<'_, '_>, end, want| {
                let prefix = el.projected(cx, h, out, ty)?;
                el.hover_head(cx, e, prefix);
                el.apply(cx, e, prefix, Gives { text, more: &[] }, end, want)
            };
            return match self.m.blocker(f) {
                Some(_) => self.rest_waits(cx, e, end, f, move |el, end, _| rest(el, end, true)),
                None => rest(self, end, want),
            };
        }
        let prefix = self.head(cx, h, &mut text, want)?;
        self.hover_head(cx, e, prefix);
        self.apply(cx, e, prefix, Gives { text, more }, end, want)
    }

    /// The prefix at these arguments. `e`: the whole application. `want`: its value is wanted; the prefix's own is at hand or can be had.
    pub fn apply(
        &mut self,
        cx: Cx,
        e: TmId,
        prefix: Prefix,
        gives: Gives,
        end: End,
        want: bool,
    ) -> Res<Applied> {
        self.m.meter.probe();
        let calls = &self.calls;
        let marks = (calls.values.len(), calls.slots.len(), calls.terms.len());
        let (terms, at, levels) = (marks.2, self.tree.at(e), calls.levels.len());
        let recursive =
            matches!(prefix.thing, Thing::Decl(d) if self.being_compiled(cx, d).is_some());
        // (a head that states no type may come to compute, and then the kernel does not check the arguments where they stand;
        // where each part is read nothing is left to the kernel anyway)
        let states = self.each_part_is_read()
            || !matches!(prefix.head, Head::Term(it, _) if !self.states_its_type(cx, it.tm));
        let spine = Spine {
            cx: if recursive {
                self.in_a_recursive_call(cx)
            } else {
                self.for_arguments(cx, e, prefix.head)
            },
            e,
            at,
            end,
            want,
            reads: want || recursive || !states,
            more: gives.more,
            terms,
            head: self.told.head.take().unwrap_or(hover::NONE),
        };
        let before = recursive.then(|| self.open_before_a_call(cx, e)).flatten();
        self.now.around += 1;
        let done = self.applied_to(&spine, prefix, gives);
        self.now.around -= 1;
        let stays = |el: &mut Self| before.map_or(Ok(()), |it| el.no_subject_has_left(cx, e, it));
        let done = done.and_then(|it| stays(self).map(|()| it));
        self.calls.values.truncate(marks.0);
        self.calls.slots.truncate(marks.1);
        self.calls.terms.truncate(marks.2);
        self.calls.levels.truncate(levels);
        done.inspect(|_| self.hover(cx, || Noted::Used(spine.head)))
    }

    fn applied_to(&mut self, s: &Spine, mut prefix: Prefix, mut gives: Gives) -> Res<Applied> {
        let (cx, mut around) = (s.cx, self.operator_sees_them(s, prefix.head));
        loop {
            let mut c = match prefix.head {
                Head::Const(what, ty, levels, _) => {
                    let con = if let Const::Con(c) | Const::Short(c) = what {
                        Some(c)
                    } else {
                        None
                    };
                    let lv = Lenv::new(levels.all, cx.k.held());
                    self.call(&prefix, ty, levels, Scope::empty(lv), con)
                }
                Head::Term(out, ty) => {
                    let next = self.next_given(gives);
                    let more = matches!(s.end, End::More);
                    if next.is_none() && !more && !self.owes_a_place(s, ty, prefix.skeleton) {
                        self.hover(cx, || Noted::Used(s.head));
                        return self.ended(s, out, ty, prefix.skeleton);
                    }
                    let f = self.m.former(ty);
                    let View::Pi(..) = self.m.view(f) else {
                        let tm = self.m.out().app(out.tm, &self.calls.terms[s.terms..]);
                        let out = Out { tm, ..out };
                        self.calls.terms.truncate(s.terms);
                        prefix.head = Head::Term(out, ty);
                        self.hover(cx, || Noted::Broken(s.head));
                        match self.no_function(s, &mut prefix, &mut gives, out, f)? {
                            Some(done) => return Ok(done),
                            None => continue,
                        }
                    };
                    let (text, scope) = (self.m.text_in(f), self.m.scope_of(f));
                    let states = !self.each_part_is_read() && self.states_its_type(cx, out.tm);
                    let it = self.call(&prefix, text, LevelArgs::NONE, scope, None);
                    Call { states, ..it }
                }
            };
            let leading = match prefix.head {
                Head::Const(.., leading) => Some(leading),
                _ => None,
            };
            let begun = (leading, prefix.skeleton);
            let last = self.lay(s, &mut c, &mut prefix.skeleton, &mut gives, leading)?;
            if !s.more.is_empty() {
                c.sees = self.see_later_binders(&c, around);
                around |= !c.sees.is_empty();
            }
            let goal = match s.end {
                End::Check(goal) if last && self.is_plain(c.cod) => Some(goal),
                _ => None,
            };
            let laid = match self.mode.hovers {
                true => self.calls.slots[c.first..][..c.len].to_vec(),
                false => Vec::new(),
            };
            let filled = self.fill_places(s, &mut c, goal);
            if filled.is_err() && self.mode.hovers {
                self.hover_refused((cx, s.e, s.head), &mut c, &laid);
            }
            let met = filled?;
            for p in 0..c.len {
                let tm = match self.slot(&c, p).is {
                    At::Done(tm) => tm,
                    At::Found if self.is_param(&c, p) => Tm(0),
                    _ => {
                        let (v, dom) = (self.value_at(&c, p), self.slot(&c, p).dom);
                        let v = self.m.open(v);
                        if self.sketch && v.stale() {
                            let stated = self.read(&mut c, p, dom);
                            self.told.found_at.push([v, stated]);
                        }
                        let ty = match self.m.is_introduction(v) || v.tag() == Tag::Con {
                            true => self.read(&mut c, p, dom),
                            false => Val::NONE,
                        };
                        // (what a line, a block or the expected type passes stays as it is)
                        let given =
                            matches!(leading, Some(Leading::Passed(_) | Leading::ParamsOf(_)))
                                && p < self.how_many(leading);
                        let found = match (!given).then(|| self.no_field(&mut c, p, v)) {
                            Some(Some(labels)) => self.mk(Node::Rec(labels, &[])),
                            _ => self.what_was_found(cx, &c, p, [v, ty], s.at),
                        };
                        match self.slot(&c, p).applied {
                            true if v.neutral() => self.m.applied_all_the_way(found, dom),
                            true => self.m.as_found(cx.k, found, ty),
                            false if given => found,
                            false => {
                                let found = self.m.shortened(found);
                                self.m.as_found(cx.k, found, ty)
                            }
                        }
                    }
                };
                self.calls.terms.push(tm);
            }
            let ty = match s.end {
                End::Check(goal) if met => goal.ty,
                _ => {
                    let (len, cod) = (c.len, c.cod);
                    self.read(&mut c, len, cod)
                }
            };
            // (while arguments follow, the term stays the head's and those so far are kept)
            let follows = c.con.is_none() && self.next_given(gives).is_some();
            let round = self.calls.terms.len() - c.len;
            let out = self.built(s, &mut c, prefix.head, follows);
            if self.mode.hovers {
                let terms = self.calls.terms[round..].to_vec();
                self.hover_round((cx, s.e, s.head), (&c, laid, terms), begun);
            }
            self.calls.values.truncate(c.base);
            self.calls.slots.truncate(c.first);
            if !follows {
                self.calls.terms.truncate(s.terms);
            }
            match (c.con, self.next_given(gives)) {
                (Some(_), Some((Give::Named(label, _), _))) => {
                    return Err(self.names_no_place(&c, (prefix.skeleton, None), label));
                }
                (Some(_), Some((_, at))) if !matches!(s.end, End::Keep) => {
                    let (constructor, call) = (c.head, s.at);
                    let it = TypeMismatch::TooManyArgumentsForThisConstructor { constructor, call };
                    return Err(it.at(at));
                }
                _ => {}
            }
            if met || c.con.is_some() {
                if let (End::Check(goal), false) = (s.end, met) {
                    self.hover(cx, || Noted::Used(s.head));
                    self.meets_goal(cx, s.at, &c, ty, goal.ty)?;
                }
                let skeleton = prefix.skeleton;
                return Ok(Applied { out, ty, skeleton });
            }
            prefix.head = Head::Term(out, ty);
            if matches!(s.end, End::More) && self.next_given(gives).is_none() {
                let f = self.m.former(ty);
                if !self.is_implicit(prefix.skeleton) && !self.is_partial_or_sub(f) {
                    let skeleton = prefix.skeleton;
                    return Ok(Applied { out, ty, skeleton });
                }
            }
        }
    }

    pub fn call(
        &mut self,
        p: &Prefix,
        cod: Tm,
        levels: LevelArgs,
        scope: Scope,
        con: Option<ConId>,
    ) -> Call {
        let before = self.calls.levels.len();
        let mut open = BitSet::NONE;
        if levels.left_out != 0 {
            let all = self.m.terms.levels(levels.all);
            self.calls.levels.extend(all);
            open = BitSet::first(levels.left_out as usize).up(all.len() - levels.left_out as usize);
        }
        Call {
            found: before..self.calls.levels.len(),
            base: self.calls.values.len(),
            first: self.calls.slots.len(),
            len: 0,
            cod,
            unknown: BitSet::NONE,
            named: BitSet::NONE,
            stale: false,
            left_out: (open.clone(), false),
            levels,
            open,
            scope,
            known: 1,
            tells: 0,
            instances: BitSet::NONE,
            sees: BitSet::NONE,
            walked: None,
            stand_ins: (Vec::new(), BitSet::NONE),
            misses: 0,
            head: p.thing,
            head_at: p.at,
            born: self.m.blanks_made(),
            con,
            short: matches!(p.head, Head::Const(Const::Short(_), ..)),
            states: match p.head {
                Head::Const(Const::Con(_), .., leading) => matches!(leading, Leading::ParamsOf(_)),
                Head::Const(Const::Short(_), ..) => false,
                Head::Const(..) => true,
                Head::Term(..) => false,
            },
            blocks: match p.head {
                Head::Const(.., Leading::Blocks(n) | Leading::Stated(n, _)) => n,
                _ => 0,
            },
        }
    }

    fn is_param(&mut self, c: &Call, p: usize) -> bool {
        (c.con).is_some_and(|con| p < self.m.con_of(con).1.params.len())
    }

    fn is_implicit(&self, skeleton: u32) -> bool {
        self.place(skeleton).0.is_some()
    }

    fn is_partial_or_sub(&mut self, f: Val) -> bool {
        match self.m.kind_of(f) {
            Some(Kind::Sub) => true,
            Some(Kind::Pi) => {
                let dom = self.m.pi_dom(f);
                self.m.kind_of(dom) == Some(Kind::ProofSort)
            }
            _ => false,
        }
    }

    /// With no argument left: an implicit place is next, perhaps behind proofs.
    fn owes_a_place(&mut self, s: &Spine, ty: Val, skeleton: u32) -> bool {
        let keeps = matches!(s.end, End::Keep) && self.is_implicit(skeleton);
        skeleton != 0 && !keeps && {
            let ty = self.m.open(ty);
            match self.m.view(ty) {
                View::Pi(..) => self.behind_proofs(self.m.text_in(ty), skeleton),
                _ => self.is_implicit(skeleton),
            }
        }
    }

    /// Gives the written arguments their places, as far as the text shows its binders. `true`: the spine ends here.
    fn lay(
        &mut self,
        s: &Spine,
        c: &mut Call,
        skeleton: &mut u32,
        gives: &mut Gives,
        leading: Option<Leading>,
    ) -> Res<bool> {
        let terms = self.m.terms;
        let silent = self.how_many(leading);
        let (mut filling, mut last) = (false, false);
        let places = match self.tree[s.e] {
            Text::Section(_, places) => places.len(),
            _ => 0,
        };
        while let Node::Pi(dom, cod) = terms.node(c.cod) {
            let next = self.next_given(*gives);
            let at = next.map_or(s.at, |it| it.1);
            let (implicit, after) = self.place(*skeleton);
            let is = match (implicit, next) {
                _ if c.len < silent => At::Stated,
                _ if matches!(terms.node(dom), Node::PrfSort(_)) => {
                    let ends = next.is_none() && !matches!(s.end, End::More);
                    if ends && !self.behind_proofs(c.cod, *skeleton) {
                        last = true;
                        break;
                    }
                    At::Proof(self.places(*skeleton).flatten().next().filter(|_| ends))
                }
                (Some(_), Some((Give::Have(out, ty), _))) if filling => At::Have(out, ty),
                (Some(it), Some((Give::Named(label, e), _))) => {
                    let name = self.name(label.label.name);
                    if (name, label.instance) == (it.name, it.instance) {
                        At::Text(e)
                    } else if self.in_the_run(after, name, label.instance) {
                        omitted(it.name, it.instance)
                    } else if c.len > silent {
                        break;
                    } else {
                        return Err(self.names_no_place(c, (*skeleton, None), label));
                    }
                }
                (Some(_), None) if matches!(s.end, End::Keep) => {
                    last = true;
                    break;
                }
                (Some(it), _) => omitted(it.name, it.instance),
                (None, None) => {
                    last = true;
                    break;
                }
                (None, Some((Give::Text(e), _))) => At::Text(e),
                (None, Some((Give::Have(out, ty), _))) => {
                    // (from the first field on that is missing, which is past a section's places)
                    filling = c.con.is_some() && s.more.len() - gives.more.len() >= places;
                    At::Have(out, ty)
                }
                (None, Some(_)) if c.len > silent => break,
                (None, Some((Give::Named(label, _), _))) => {
                    return Err(self.names_no_place(c, (*skeleton, None), label));
                }
                (None, Some((Give::Levels, at))) => {
                    return Err(TypeMismatch::LevelArgumentsNotAfterTheName.at(at));
                }
            };
            let is = match is {
                At::Text(e)
                    if matches!(self.tree[e], Text::Blank)
                        && self.is_plain(dom)
                        && s.more.is_empty()
                        && self.ambient(s.cx).compared == 0 =>
                {
                    At::Blank(e)
                }
                is => is,
            };
            if let At::Text(_) | At::Blank(_) | At::Have(..) = is {
                match gives.text.is_empty() {
                    true => gives.more = &gives.more[1..],
                    false => gives.text = gives.text.skip(1),
                }
            }
            if c.len >= silent {
                *skeleton = after;
            }
            let by_name = implicit.is_some();
            if let (Some(it), At::Text(e), true) = (implicit, is, self.wording) {
                (self.told.given_by_name).push((self.calls.slots.len(), it, e));
            }
            self.calls.slots.push(Slot {
                was: None,
                lacks: None,
                applied: false,
                dom,
                is,
                at,
                by_name,
            });
            (c.len, c.cod) = (c.len + 1, cod);
        }
        if !matches!(terms.node(c.cod), Node::Pi(..)) {
            last = self.next_given(*gives).is_none() && !self.is_implicit(*skeleton);
        }
        self.lay_leading(s.cx, c, leading)?;
        Ok(last && !matches!(s.end, End::More))
    }

    /// By the head's type as it is written: what is left out sees them, and so does an argument whose domain names what does. `around`: what
    /// the type names beside its own places does.
    fn see_later_binders(&mut self, c: &Call, around: bool) -> BitSet {
        let mut sees = BitSet::NONE;
        for p in 0..c.len {
            let Slot { dom, is, .. } = self.slot(c, p);
            let its = match is {
                At::Text(_) | At::Instance(_) => {
                    around && self.m.terms.loose(dom) as usize > p
                        || (self.m.variables_below(dom, p).iter()).any(|x| sees.has(p - 1 - x))
                }
                At::Have(..) | At::Done(_) | At::Proof(_) => false,
                _ => true,
            };
            if its {
                sees.add(p);
            }
        }
        sees
    }

    /// The type of a section's operator names the binders that the section takes: reading it has left something out.
    fn operator_sees_them(&mut self, s: &Spine, head: Head) -> bool {
        let text = s.more.iter().find(|it| matches!(it.0, Give::Text(_)));
        let (Head::Term(_, ty), Some(&(Give::Text(e), _))) = (head, text) else {
            return false;
        };
        self.later_binders(s, e).first().is_some_and(|&first| {
            let ty = self.quote(s.cx, ty);
            self.m.terms.mentions(ty, 0, s.cx.index(first) + 1)
        })
    }

    /// How many places lead.
    pub fn how_many(&self, leading: Option<Leading>) -> usize {
        match leading {
            Some(Leading::Blocks(n) | Leading::Stated(_, n)) => n as usize,
            Some(Leading::ParamsOf(ty)) => self.m.params(ty).len(),
            Some(Leading::Passed(all) | Leading::Shown(all)) => self.m.parts(all).len(),
            None => 0,
        }
    }

    /// The places are laid out: which are named, and what leads.
    pub fn lay_leading(&mut self, cx: Cx, c: &mut Call, leading: Option<Leading>) -> Res {
        self.note_places([c.len; 2], c.cod, &mut c.named);
        for p in 1..c.len {
            self.note_places([p, c.len], self.slot(c, p).dom, &mut c.named);
        }
        c.unknown = BitSet::first(c.len);
        self.calls.values.truncate(c.base);
        self.calls.values.resize(c.base + c.len, Val::STAR);
        for p in 0..self.how_many(leading).min(c.len) {
            match leading {
                Some(it @ (Leading::ParamsOf(of) | Leading::Passed(of))) => {
                    let v = match it {
                        Leading::Passed(_) => self.m.part(of, p),
                        _ => self.m.params(of).get(p),
                    };
                    let is = match it {
                        Leading::Passed(_) => {
                            let tm = self.quote_or_name(cx, v, Val::NONE, c.head_at);
                            self.m.hold_always(Held::Read(cx.k, tm, [v, Val::NONE]));
                            At::Done(tm)
                        }
                        _ => At::Found,
                    };
                    self.slot_is(c, p, is);
                    self.know(c, p, v);
                }
                Some(Leading::Shown(all)) if self.m.part(all, p) != Val::STAR => {
                    self.slot_is(c, p, At::Found);
                    self.know(c, p, self.m.part(all, p));
                }
                Some(Leading::Blocks(n) | Leading::Stated(n, _)) if p < n as usize => {
                    let (out, ty) = self.block_parameter(cx, p, c.head_at)?;
                    if !self.calls.heads.left_open {
                        self.slot_is(c, p, At::Done(out.tm));
                        self.know(c, p, out.val);
                    } else {
                        self.slot_is(c, p, At::Have(out, ty));
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The neutral value at this place is of a record type that has no field, as it stands.
    fn no_field(&mut self, c: &mut Call, p: usize, v: Val) -> Option<Labels> {
        let dom = self.slot(c, p).dom;
        (v.neutral() && !matches!(self.m.node(dom), Node::Type(_) | Node::Pi(..))).then_some(())?;
        let ty = self.read(c, p, dom);
        let ty = self.m.open(ty);
        match self.m.view(ty) {
            View::RecTy(labels, []) => Some(labels),
            View::Record(r, ..) => Some(self.m.record(r))
                .filter(|it| it.fields.is_empty())
                .map(|it| it.labels),
            _ => None,
        }
    }

    /// A text that is no binder sort, subtype or partial type.
    pub fn is_plain(&self, dom: Tm) -> bool {
        match self.m.node(dom) {
            Node::Pi(a, _) => !matches!(self.m.node(a), Node::PrfSort(_)),
            Node::Interval | Node::CofSort | Node::PrfSort(_) | Node::Sub(..) => false,
            Node::Let(..) | Node::Sys(_) | Node::The(..) | Node::Moved(..) => {
                self.m.terms.flags(dom) & antt_values::term::DIM == 0
            }
            _ => true,
        }
    }

    /// An implicit place stands right behind the proofs with which the type begins.
    pub fn behind_proofs(&self, mut ty: Tm, mut skeleton: u32) -> bool {
        let terms = self.m.terms;
        while let Node::Pi(dom, cod) = terms.node(ty)
            && let Node::PrfSort(_) = terms.node(dom)
        {
            (ty, skeleton) = (cod, self.place(skeleton).1);
        }
        self.is_implicit(skeleton)
    }

    fn in_the_run(&self, mut skeleton: u32, name: Name, instance: bool) -> bool {
        while let (Some(it), after) = self.place(skeleton) {
            if (it.name, it.instance) == (name, instance) {
                return true;
            }
            skeleton = after;
        }
        false
    }

    #[cold]
    fn names_no_place(
        &mut self,
        c: &Call,
        (mut skeleton, applied): (u32, Option<(Shown, Shown)>),
        label: ArgLabel,
    ) -> Finding {
        let (name, at) = (self.name(label.label.name), label.label.at);
        if self.in_the_run(skeleton, name, !label.instance) {
            let (binder, binds) = (binder(name, !label.instance), false);
            return TypeMismatch::InOtherBrackets { binder, binds }.at(at);
        }
        let given = Thing::Label(label.label.name, label.instance);
        if self.is_con(c.head) {
            let (written, constructor) = (given, c.head);
            return TypeMismatch::NamesNoImplicitField {
                written,
                constructor,
            }
            .at(at);
        }
        let mut expected = Vec::new();
        while let (Some(it), after) = self.place(skeleton) {
            expected.push(binder(it.name, it.instance));
            skeleton = after;
        }
        TypeMismatch::NoImplicitArgumentOfThatName {
            given,
            expected,
            applied,
        }
        .at(at)
    }

    /// Every place gets its term, and its value if that is wanted. `true`: the result has met the goal.
    fn fill_places(&mut self, s: &Spine, c: &mut Call, goal: Option<Goal>) -> Res<bool> {
        let mut met = Met::No;
        // nothing behind a face is read before it holds
        for p in 0..c.len {
            match self.slot(c, p).is {
                At::Proof(_) => self.settle_place(s, c, p)?,
                At::Instance(_) => c.instances.add(p),
                _ => {}
            }
        }
        self.in_written_order(s, c, goal, &mut met)?;
        (0..c.len).try_for_each(|p| self.settle_place(s, c, p))?;
        self.make_all_levels(c);
        Ok(met == Met::Yes)
    }

    /// From left to right. The goal is met before the first argument that needs it, or last.
    fn in_written_order(
        &mut self,
        s: &Spine,
        c: &mut Call,
        goal: Option<Goal>,
        met: &mut Met,
    ) -> Res {
        let shows = |el: &mut Self, ty| {
            let ty = el.m.open(ty);
            el.m.blocker(ty).is_none()
        };
        let con = c.con.is_some() && !c.short;
        let early = goal.filter(|goal| !con && shows(self, goal.ty));
        let (mut free_from, mut least, mut gave_way) = (0, Needs::Early, BitSet::NONE);
        // a constructor's fields and a section's operands are all read before an instance whose type they tell is looked up
        let hears = con || matches!(self.tree[s.e], Text::Section(..));
        // and at its data type it reads them in turn, as `chain` does
        let in_turn = con && goal.is_some();
        let mut late = BitSet::NONE;
        // arguments that gave way, for a blank and for a place, with the counts at which they did
        let mut gave = [const { (BitSet::NONE, [0; 2]) }; 2];
        let now = |el: &Self, c: &Call, lacks| [c.tells, if lacks { 0 } else { el.m.moves() }];
        for p in 0..c.len {
            let slot = self.slot(c, p);
            if hears && matches!(slot.is, At::Instance(_)) && self.lacks(c, p, slot.dom) {
                late.add(p);
            }
            if let (Some(goal), At::Text(e), Met::No) = (early, slot.is, *met)
                && !slot.by_name
                && p >= free_from
                && let asks = self.asks(s.cx, c, p, e)
                && asks >= least
            {
                match self.stop_of_walk(c, p) {
                    Some(_) if asks == Needs::Early => least = Needs::Yes,
                    Some(stop) => free_from = stop + 1,
                    None => self.meet_goal(s, c, goal, met, true)?,
                }
            }
            let again = std::mem::take(&mut gave_way);
            for q in std::iter::once(p).chain(again.iter()) {
                if !matches!(self.slot(c, q).is, At::Text(_) | At::Have(..)) {
                } else if (gave.iter().zip([false, true]))
                    .any(|(it, lacks)| it.0.has(q) && it.1 == now(self, c, lacks))
                {
                    gave_way.add(q);
                } else if !in_turn && let Some(lacks) = self.gives_way(c, q) {
                    gave_way.add(q);
                    let (it, now) = (&mut gave[usize::from(lacks)], now(self, c, lacks));
                    if std::mem::replace(&mut it.1, now) != now {
                        it.0 = BitSet::NONE;
                    }
                    it.0.add(q);
                } else {
                    let read = self.read_argument(s, c, q);
                    // (what is written before a call that is given up has been read)
                    if read
                        .as_ref()
                        .is_err_and(|no| self.may_be_given_up(s.cx, no))
                    {
                        for k in 0..q {
                            if let At::Text(_) = self.slot(c, k).is {
                                self.read_argument(s, c, k)?;
                            }
                        }
                    }
                    // (the fault may lie in what has given way)
                    if self.wording && read.as_ref().is_err_and(blames_the_text) {
                        for k in 0..q {
                            if let At::Text(_) = self.slot(c, k).is {
                                let fault = self.read_argument(s, c, k).err();
                                self.fails_too(fault.filter(|it| it.open.is_none()));
                            }
                        }
                    }
                    read?;
                    self.look_up_what_is_known(s, c, p + 1, &late)?;
                }
            }
            self.look_up_what_is_known(s, c, p + 1, &late)?;
        }
        let left = (0..c.len).any(|p| matches!(self.slot(c, p).is, At::Text(_)));
        if let Some(goal) = early.filter(|_| left && *met != Met::Yes) {
            self.meet_goal(s, c, goal, met, true)?;
        }
        match goal {
            Some(goal) if *met != Met::Yes => self.meet_goal(s, c, goal, met, false),
            _ => Ok(()),
        }
    }

    /// A call in the argument would have to wait for what its domain leaves open. `true`: for a place.
    fn gives_way(&mut self, c: &mut Call, p: usize) -> Option<bool> {
        let Slot {
            is: At::Text(e),
            dom,
            ..
        } = self.slot(c, p)
        else {
            return None;
        };
        (!c.is_named(p) && self.holds_a_call(e)).then_some(())?;
        if self.lacks_a_place(c, p, dom) {
            return Some(true);
        }
        (!self.lacks(c, p, dom)).then_some(())?;
        let dom = self.read(c, p, dom);
        (self.m.open_in(dom) == Open::Terms).then_some(false)
    }

    /// `late`: those that wait for what the types say.
    fn look_up_what_is_known(
        &mut self,
        s: &Spine,
        c: &mut Call,
        upto: usize,
        late: &BitSet,
    ) -> Res {
        if c.instances.is_empty() {
            return Ok(());
        }
        self.m.meter.walk(c.instances.words() as u64 / 8);
        for p in c.instances.clone().iter().take_while(|&p| p < upto) {
            let Slot { is, dom, lacks, .. } = self.slot(c, p);
            if !matches!(is, At::Instance(_) | At::Said(_)) {
                c.instances.remove(p);
            } else if late.has(p) && !matches!(is, At::Said(_))
                || lacks.is_some_and(|q| !c.is_known(q as usize))
            {
            } else if let Some(x) = self.unknown_in(c, p, dom).last() {
                self.calls.slots[c.first + p].lacks = Some((p - 1 - x) as u32);
            } else if self.open_levels(c, dom).is_empty() {
                self.settle_place(s, c, p)?;
            }
        }
        Ok(())
    }

    /// The result is matched with the goal. `now`: what the match leaves is compared at once.
    fn meet_goal(&mut self, s: &Spine, c: &mut Call, goal: Goal, met: &mut Met, now: bool) -> Res {
        let mut before = 0;
        while before != c.known && *met != Met::Yes && self.seeks(c) {
            self.told.met = Some(s.at);
            let held = self.fit(s.cx, c, c.len, c.cod, goal.ty);
            self.told.met = None;
            (*met, before) = (if held { Met::Yes } else { Met::Tried }, c.known);
            self.look_up_what_is_known(s, c, c.len, &BitSet::NONE)?;
        }
        if now && *met != Met::Yes {
            self.meet_result(s, c, goal)?;
            *met = Met::Yes;
        }
        if *met == Met::No {
            *met = Met::Tried;
        }
        Ok(())
    }

    /// The result names a place or a level that a match may find.
    fn seeks(&mut self, c: &Call) -> bool {
        let named = self.unknown_in(c, c.len, c.cod);
        let found = |x: usize| {
            let is = self.slot(c, c.index(x)).is;
            matches!(is, At::Omitted(_) | At::Stated | At::Blank(_))
        };
        named.iter().any(found) || !self.open_levels(c, c.cod).is_empty()
    }

    /// The result, with blanks for what it lacks, against the goal.
    fn meet_result(&mut self, s: &Spine, c: &mut Call, goal: Goal) -> Res {
        let (len, cod) = (c.len, c.cod);
        let ty = self.supplied(c, len, cod, &mut |el, c, q, ty| el.settle_at(s, c, q, ty))?;
        let met = self.meets_goal(s.cx, s.at, c, ty, goal.ty);
        met.map_err(|no| self.given_otherwise(s, c, goal.ty).unwrap_or(no))?;
        for p in 0..c.len {
            if c.is_known(p) {
                self.calls.values[c.base + p] = self.m.peek(self.value_at(c, p));
            }
        }
        Ok(())
    }

    /// For words: the first argument given by name for which the goal shows another term.
    #[cold]
    fn given_otherwise(&mut self, s: &Spine, c: &mut Call, goal: Val) -> Option<Finding> {
        let (tree, named) = (self.tree, self.m.variables_below(c.cod, c.len));
        let its = |it: &&(usize, Implicit, TmId)| {
            let at = tree.at(it.2);
            let p = it.0.checked_sub(c.first).filter(|&p| p < c.len);
            s.at.start <= at.start && at.end <= s.at.end && p.is_some_and(|p| named.has(c.index(p)))
        };
        let given = Vec::from_iter(self.told.given_by_name.iter().filter(its).copied());
        given.first()?;
        let (unknown, slots) = (
            c.unknown.clone(),
            self.calls.slots[c.first..][..c.len].to_vec(),
        );
        let values = self.calls.values[c.base..][..c.len].to_vec();
        for &(k, it, _) in given.iter().filter(|it| !it.1.instance) {
            self.slot_is(c, k - c.first, At::Omitted(it.name));
            c.unknown.add(c.index(k - c.first));
        }
        self.fit(s.cx, c, c.len, c.cod, goal);
        let found = self.calls.values[c.base..][..c.len].to_vec();
        let still = std::mem::replace(&mut c.unknown, unknown);
        self.calls.slots[c.first..][..c.len].copy_from_slice(&slots);
        self.calls.values[c.base..][..c.len].copy_from_slice(&values);
        given.into_iter().find_map(|(k, it, e)| {
            let p = k - c.first;
            (c.is_known(p) && !still.has(c.index(p))).then_some(())?;
            let ty = self.read(c, p, slots[p].dom);
            let pair = Pair::at(s.cx, Some(ty), values[p], found[p]);
            self.differ_for_words(pair).then(|| {
                let [written, known] = [values[p], found[p]].map(|v| self.show_at(s.cx, v, ty));
                let given = binder(it.name, it.instance);
                let no = TypeMismatch::NamedImplicitAlreadyDetermined {
                    given,
                    written,
                    known,
                };
                no.at(tree.at(e))
            })
        })
    }

    /// An argument that states its type, and chooses nothing, is inferred and matched, so that no blank is made for what its domain lacks.
    fn read_argument(&mut self, s: &Spine, c: &mut Call, p: usize) -> Res {
        let slot = self.slot(c, p);
        if !self.lacks(c, p, slot.dom) {
            return self.settle_place(s, c, p);
        }
        let (out, ty) = match slot.is {
            At::Text(e)
                if self.is_plain(slot.dom)
                    && self.infers(e) == Infers::Yes
                    && !self.may_choose(e)
                    && self.later_binders(s, e).is_empty() =>
            {
                let want = s.reads || c.is_named(p);
                let found = self.synth_to_check(s.cx, e, want);
                let found = found.map_err(|no| self.as_if_checked_at(s, c, p, e, no));
                let (out, ty) = found.inspect_err(|_| self.note_the_domain(s, c, p))?;
                let (out, ty) = self.unwrapped(s.cx, self.tree.at(e), out, ty)?;
                let out = self.as_checked(e, out);
                self.slot_is(c, p, At::Owed(e, out, ty));
                (out, ty)
            }
            At::Have(out, ty) if !self.is_partial_or_sub(ty) => (out, ty),
            _ => return self.settle_place(s, c, p),
        };
        self.told.matched = match slot.is {
            At::Text(e) => Some((self.tree.at(e), s.e)),
            _ => None,
        };
        let before = self.wording.then(|| self.before_a_match(c));
        let fits = self.fit(s.cx, c, p, slot.dom, ty);
        self.told.matched = None;
        if !fits {
            if let Some(before) = before {
                self.not_by_a_type_that_differs(s.cx, c, p, ty, before);
            }
            return self.settle_place(s, c, p);
        }
        if self.mode.asked.goals && !self.lacks(c, p, slot.dom) {
            self.note_the_domain(s, c, p);
        }
        self.slot_is(c, p, At::Done(out.tm));
        self.know(c, p, out.val);
        Ok(())
    }

    fn before_a_match(&self, c: &Call) -> BeforeAMatch {
        (
            c.unknown.clone(),
            self.told.found.len(),
            self.m.blanks_made()[0],
        )
    }

    /// For words: nothing is read off a type that differs from the domain whatever its unknown places hold.
    #[cold]
    fn not_by_a_type_that_differs(
        &mut self,
        cx: Cx,
        c: &mut Call,
        p: usize,
        ty: Val,
        (unknown, found, blanks): BeforeAMatch,
    ) {
        let differs = |el: &mut Self, dom| el.differ_for_words(Pair::at(cx, None, dom, ty));
        let told = Vec::from_iter(unknown.less(&c.unknown).iter().map(|x| c.index(x)));
        let values = Vec::from_iter(told.iter().map(|&q| self.value_at(c, q)));
        let since = std::mem::replace(&mut c.unknown, unknown);
        // (this question may solve them)
        let kept = std::mem::take(&mut c.stand_ins);
        let differs = !told.is_empty() && self.with_unknowns(cx, c, p, differs);
        c.stand_ins = kept;
        if !differs {
            c.unknown = since;
            return (told.iter().zip(values)).for_each(|(q, v)| self.calls.values[c.base + q] = v);
        }
        for q in told {
            let slot = &mut self.calls.slots[c.first + q];
            slot.is = match (slot.is, slot.was.take()) {
                (At::Said(name), _) => At::Instance(name),
                (_, Some(Ok(name))) => At::Omitted(name),
                (_, Some(Err(e))) => At::Blank(e),
                _ => At::Stated,
            };
            (slot.applied, self.calls.values[c.base + q]) = (false, Val::STAR);
        }
        self.told.found.truncate(found);
        self.told.solved_at.retain(|&b, _| b < blanks);
    }

    /// The goal of an argument that is inferred, for a host that asks; no other text is read for it.
    fn note_the_domain(&mut self, s: &Spine, c: &mut Call, p: usize) {
        let Slot { is, dom, .. } = self.slot(c, p);
        let read = |q| matches!(self.slot(c, q).is, At::Omitted(_) | At::Done(_) | At::Found);
        if self.mode.asked.goals
            && (0..p).all(|q| c.is_known(q) || read(q))
            && let At::Text(e) | At::Owed(e, ..) = is
            && let Ok(dom) = self.supplied(c, p, dom, &mut |el, c, q, ty| el.settle_at(s, c, q, ty))
        {
            self.note_the_goal(s.cx, e, dom);
        }
    }

    /// A question about the domain at place `p`, with unknowns for what it lacks. They are made once for the call, and given up
    /// between questions; one whose place has become known stands for its value in the types of the others. A question that may
    /// solve them, or that is asked in a trial of its own, takes the call's away first.
    pub fn with_unknowns<T>(
        &mut self,
        cx: Cx,
        c: &mut Call,
        p: usize,
        ask: impl FnOnce(&mut Self, Val) -> T,
    ) -> T {
        let (known, from) = ((c.unknown.clone(), c.open.clone()), self.m.blanks_made()[1]);
        let (mut all, mut levels) = std::mem::take(&mut c.stand_ins);
        // (no form turns on a level: one that has had its unknown gets no other, and is not told of again)
        let told = (!levels.is_empty()).then_some((self.told.level_lists.len(), c.left_out.1));
        c.open = c.open.less(&levels);
        let open = c.open.clone();
        while all.pop_if(|it| c.is_known(it.0)).is_some() {}
        self.m.meter.walk(all.len() as u64);
        for &(q, b) in &all {
            if c.is_known(q) {
                self.m.take_up_blank(b, self.value_at(c, q));
            } else {
                self.calls.values[c.base + q] = self.m.take_up_blank(b, Val::NONE);
                c.unknown.remove(c.index(q));
            }
        }
        let dom = self.slot(c, p).dom;
        let dom = self.supplied(c, p, dom, &mut |el, c, q, ty| {
            let (b, own) = el.m.new_blank(cx.k, ty, u32::MAX);
            all.push((q, b));
            el.calls.values[c.base + q] = own;
            c.unknown.remove(c.index(q));
            Ok(())
        });
        for x in known.0.less(&c.unknown).iter() {
            self.calls.values[c.base + c.index(x)] = Val::STAR;
        }
        let made = open.less(&c.open);
        if let Some((lists, left_out)) = told {
            self.told.level_lists.truncate(lists);
            c.left_out.1 = left_out || !made.is_empty();
        }
        for k in made.iter() {
            (self.calls.levels[c.found.start + k], c.stale) = (self.m.level_nat(0), true);
            levels.add(k);
        }
        (c.unknown, c.open) = known;
        let to = self.m.blanks_made()[1];
        let found = ask(self, dom.expect("nothing is refused"));
        // (what the question has solved stays so)
        for &(q, b) in &all {
            if c.is_known(q) || self.is_open(b) {
                self.m.give_up_blank(b);
            }
        }
        c.stand_ins = (all, levels);
        let zero = self.m.level_nat(0);
        for p in FIRST_BLANK + from..FIRST_BLANK + to {
            if self.m.level_is_open(p) {
                self.m.give_up_level(p, zero);
            }
        }
        found
    }

    /// The value of a text under the first `k` places, after `make` has had each place that it lacks, with its domain.
    pub fn supplied(&mut self, c: &mut Call, k: usize, t: Tm, make: Make) -> Res<Val> {
        self.m.meter.probe();
        let mut lacks = self.unknown_in(c, k, t);
        while let Some(first) = lacks.last() {
            let p = k - 1 - first;
            lacks.remove(first);
            if !c.is_known(p) {
                let dom = self.slot(c, p).dom;
                let dom = self.supplied(c, p, dom, make)?;
                make(self, c, p, dom)?;
            }
        }
        if !c.open.is_empty() || c.left_out.1 {
            let levels = self.open_levels(c, t);
            self.make_levels(c, levels);
        }
        Ok(self.read(c, k, t))
    }

    pub fn make_all_levels(&mut self, c: &mut Call) {
        self.make_levels(c, c.open.clone());
    }

    /// `which`: some of those that are open.
    fn make_levels(&mut self, c: &mut Call, mut which: BitSet) {
        if c.levels.bounded && !which.is_empty() {
            which = c.open.clone();
        }
        for k in which.iter() {
            let mut l = match c.head {
                Thing::Item(g) if c.levels.derived => self.derived_level_left_out(g, k, c.head_at),
                head => self.level_left_out(head, k, c.head_at),
            };
            if let (Some(cx), Some((p, _))) = (self.lifts.stating_in, self.m.terms.atom(l))
                && k < self.of_its_blocks(c.head).0 as usize
            {
                self.left_unsaid(cx, On::Level(p), (c.head, c.head_at));
            }
            if let (Thing::Item(g), true) = (c.head, c.levels.bounded) {
                let earlier = self.calls.levels[c.found.start..][..k].to_vec();
                l = self.joined(g, &earlier, l, true);
            }
            self.calls.levels[c.found.start + k] = l;
            c.open.remove(k);
            (c.stale, c.left_out.1, c.tells) = (true, true, c.tells + 1);
        }
        if c.left_out.1 && c.open.is_empty() && self.tells() {
            let all = (c.left_out.0.iter()).map(|k| self.calls.levels[c.found.start + k]);
            self.told.level_lists.push((c.head_at, all.collect()));
            c.left_out.1 = false;
        }
    }

    /// A constructor that has stated another type than its place has is refused as its check refuses it.
    #[cold]
    fn as_if_checked(&mut self, cx: Cx, e: TmId, goal: Goal, no: Finding) -> Finding {
        if !self.wording || !matches!(self.tree[self.head_and_args(e).0], Text::Con(_)) {
            return no;
        }
        // (text is read again once on the way out, and not while it is read again)
        if self.calls.reads_anew || self.calls.told_anew == Some(no.at) {
            return no;
        }
        let trial = self.begin_trial();
        self.calls.reads_anew = true;
        let checked = self.check(cx, e, goal);
        let no = self.refusal_of(trial, checked.err().filter(blames_the_text), no);
        (self.calls.reads_anew, self.calls.told_anew) = (false, Some(no.at));
        no
    }

    /// `as_if_checked` for a constructor that is refused before its type meets the domain at place `p`.
    #[cold]
    fn as_if_checked_at(
        &mut self,
        s: &Spine,
        c: &mut Call,
        p: usize,
        e: TmId,
        no: Finding,
    ) -> Finding {
        if !self.wording || !matches!(self.tree[self.head_and_args(e).0], Text::Con(_)) {
            return no;
        }
        let dom = self.slot(c, p).dom;
        match self.supplied(c, p, dom, &mut |el, c, q, ty| el.settle_at(s, c, q, ty)) {
            Ok(dom) => self.as_if_checked(s.cx, e, Goal::part(dom), no),
            Err(_) => no,
        }
    }

    /// The refusal of the argument `e`, with the call that it stands in.
    #[cold]
    fn within_the_call(
        &mut self,
        s: &Spine,
        c: &mut Call,
        p: usize,
        (e, moves): (TmId, u32),
        no: Finding,
    ) -> Finding {
        let pi = |ty, q: usize| {
            self.m
                .out()
                .pi(Name(0), self.calls.slots[c.first + q].dom, ty)
        };
        let ty = (p..c.len).rev().fold(c.cod, pi);
        let solved = self.m.moves() != moves;
        let lacks = self.lacks(c, p, ty);
        let unknown: Make = &mut |el, c, q, ty| {
            let what = BlankOrigin::StandIn;
            let it = el.blank(s.cx, ty, s.at, what, Role::Unknown).1;
            el.know(c, q, it.val);
            Ok(())
        };
        let ty = match lacks {
            false => self.read(c, p, ty),
            _ if self.wording => self.supplied(c, p, ty, unknown).unwrap_or(Val::INTERVAL),
            _ => Val::INTERVAL,
        };
        no.within(InACall {
            call: s.at,
            argument: self.tree.at(e),
            head: c.head,
            ty: self.show(s.cx, ty),
            solved,
        })
    }

    /// The levels of the binders that a section or a short constructor takes after this text.
    fn later_binders(&mut self, s: &Spine, text: TmId) -> Vec<u32> {
        let (cx, terms) = (s.cx, self.m.terms);
        let level = |it: &(Give, Place)| match it.0 {
            Give::Have(x, _) => Some(cx.depth() - 1 - terms.var(x.tm)?),
            _ => None,
        };
        let here = |it: &(Give, Place)| matches!(it.0, Give::Text(e) if e == text);
        let later = s.more.iter().position(here).map_or(0, |k| k + 1);
        let mut dead = Vec::from_iter(s.more[later..].iter().filter_map(level));
        dead.retain(|&l| self.m.entry_at(cx.k, l) == Entry::Var);
        dead.sort_unstable();
        dead
    }

    /// Where written text is read: outside the later binders, but for those that its domain needs.
    fn outside_binders(&mut self, s: &Spine, text: TmId, dom: Val) -> Cx {
        let (cx, terms, mut dead) = (s.cx, self.m.terms, self.later_binders(s, text));
        if !dead.is_empty() {
            let dom = self.quote(cx, dom);
            dead.retain(|&l| !terms.mentions(dom, 0, cx.index(l) + 1));
        }
        if dead.is_empty() {
            return cx;
        }
        let live = self.m.restate(cx.k, &dead);
        self.with_values(cx, live)
    }

    /// The place gets its term now, with blanks for what its domain lacks.
    fn settle_place(&mut self, s: &Spine, c: &mut Call, p: usize) -> Res {
        let Slot { is, dom, .. } = self.slot(c, p);
        if let At::Done(_) | At::Found = is {
            return Ok(());
        }
        let dom = self.supplied(c, p, dom, &mut |el, c, q, ty| el.settle_at(s, c, q, ty))?;
        self.settle_at(s, c, p, dom)
    }

    fn settle_at(&mut self, s: &Spine, c: &mut Call, p: usize, dom: Val) -> Res {
        let slot = self.slot(c, p);
        let cx = match slot.is {
            At::Text(e) if !c.sees.has(p) => self.outside_binders(s, e, dom),
            _ => s.cx,
        };
        let s = &Spine { cx, ..*s };
        let sort = match self.m.terms.node(slot.dom) {
            Node::Interval => Some(BinderSort::Interval),
            Node::CofSort => Some(BinderSort::Cofibrations),
            Node::PrfSort(_) => Some(BinderSort::Proofs),
            _ => None,
        };
        let want = s.reads || c.is_named(p);
        let goal = if want {
            Goal::wanted(dom)
        } else {
            Goal::part(dom)
        };
        let out = match (slot.is, sort) {
            (At::Text(e), Some(BinderSort::Interval)) => self.dim(cx, e)?,
            (At::Text(e), Some(BinderSort::Cofibrations)) => self.cof_argument(cx, e)?,
            (At::Text(e) | At::Blank(e), _) => {
                let (moves, out) = (self.m.moves(), self.check(cx, e, goal));
                out.map_err(|no| self.within_the_call(s, c, p, (e, moves), no))?
            }
            (At::Owed(e, out, ty), _) => {
                let (at, moves) = (self.tree.at(e), self.m.moves());
                if self.mode.asked.goals {
                    self.note_the_goal(s.cx, e, dom);
                }
                match want || self.each_part_is_read() {
                    true => self.guarded(cx, dom, at, |el| el.meet(cx, e, out, ty, goal)),
                    false => self.meet(cx, e, out, ty, goal),
                }
                .map_err(|no| self.as_if_checked(cx, e, goal, no))
                .map_err(|no| self.within_the_call(s, c, p, (e, moves), no))?
            }
            (At::Have(out, ty), _) => self.have(s, c, p, (out, ty), goal)?,
            (At::Proof(_), _) if self.m.part(dom, 0) == Val::TOP => Out {
                tm: self.mk(Node::Star),
                val: Val::STAR,
            },
            (At::Proof(behind), _) => {
                let face = self.show(cx, self.m.part(dom, 0));
                return Err(match behind {
                    Some(it) => TypeMismatch::ImplicitBehindAFaceThatDoesNotHold {
                        implicit: binder(it.name, it.instance),
                        face,
                    },
                    None => TypeMismatch::PartialElementOffItsFace { defined_on: face },
                }
                .at(slot.at));
            }
            (At::Omitted(name) | At::Instance(name), Some(is)) => {
                let (binder, head) = (binder(name, matches!(slot.is, At::Instance(_))), c.head);
                let it = ImplicitRequired::ImplicitArgumentOfABinderSort { binder, head, is };
                return Err(it.at(slot.at));
            }
            (At::Instance(name), _) => self.look_up(cx, dom, slot.at, (c.head, name), None)?,
            (At::Said(name), _) => {
                let said = Some(self.value_at(c, p));
                self.look_up(cx, dom, slot.at, (c.head, name), said)?
            }
            (At::Omitted(name), _) => self.omitted(cx, c, dom, slot.at, name),
            (At::Stated, _) => {
                let (con, part) = (c.head, Thing::Position(p as u32));
                let applied = true;
                let origin = BlankOrigin::StatedByCon { con, part, applied };
                let (b, out) = self.blank(cx, dom, c.head_at, origin, Role::Free);
                if p < self.of_its_blocks(con).1 as usize {
                    self.left_unsaid(cx, On::Blank(b), (con, c.head_at));
                }
                out
            }
            (At::Found | At::Done(_), _) => unreachable!(),
        };
        let out = if want { self.valued(cx, out) } else { out };
        self.slot_is(c, p, At::Done(out.tm));
        self.know(c, p, out.val);
        Ok(())
    }

    /// A term in hand meets the domain as a written variable does.
    fn have(&mut self, s: &Spine, c: &Call, p: usize, it: (Out, Val), goal: Goal) -> Res<Out> {
        if it.1 == goal.ty {
            return Ok(it.0);
        }
        let (e, at, head) = (s.e, s.at, c.head);
        if p < c.blocks as usize {
            let at = if c.con.is_some() { at } else { c.head_at };
            return self.as_block_parameter(s.cx, p, it, goal.ty, at);
        }
        let (section, con) = (matches!(self.tree[e], Text::Section(..)), self.is_con(head));
        let params = c.con.map_or(0, |con| self.m.con_of(con).1.params.len());
        let field = p.saturating_sub(params) as u32;
        let refuse = |wants, binds, reason| match (con, section) {
            (true, _) => TypeMismatch::ConstructorUsedAsAFunction {
                constructor: head,
                field,
                wants,
                binds,
            },
            (_, true) => TypeMismatch::PlaceOfASectionAgainstItsBinder {
                of: Some(head),
                wants,
                binds,
            },
            _ => of_a_term(wants, binds, reason),
        };
        let mut meet =
            |el: &mut El<'_, '_>, cx, it, goal: Goal| el.meet_or(cx, at, it, goal.ty, refuse);
        let cx = s.cx;
        self.guarded(cx, goal.ty, at, |el| {
            el.meet_as_written(cx, e, it, goal, &mut meet)
        })
    }

    fn is_con(&self, head: Thing) -> bool {
        matches!(head, Thing::Item(g) if matches!(self.looks.row(g).kernel, Kernel::Con(_)))
    }

    fn omitted(&mut self, cx: Cx, c: &Call, dom: Val, at: Place, name: Name) -> Out {
        if let Some(Kind::Record | Kind::RecTy) = self.m.kind_of(dom)
            && self.m.tele(dom, FIELDS).is_empty()
        {
            let labels = self.m.labels(dom);
            return Out::term(self.mk(Node::Rec(labels, &[])));
        }
        let origin = self.of_an_omitted(c, name);
        self.blank(cx, dom, at, origin, Role::Free).1
    }

    fn what_was_found(&mut self, cx: Cx, c: &Call, p: usize, [v, ty]: [Val; 2], at: Place) -> Tm {
        let (since, next) = (self.m.meter.steps(), self.m.blanks_made()[0]);
        let t = self.quote_or_name(cx, v, ty, at);
        let steps = self.m.meter.steps() - since;
        let named = (self.m.blanks_made()[0] > next).then_some(next);
        if let Some(was) = self.slot(c, p).was
            && (named.is_some() || steps >= antt_values::LARGE_SOLUTION)
        {
            let (at, what) = match was {
                Ok(name) => (self.slot(c, p).at, self.of_an_omitted(c, name)),
                Err(e) => (self.tree.at(e), BlankOrigin::Written),
            };
            self.told.written.push((named, cx, at, what, steps));
        }
        t
    }

    pub fn of_an_omitted(&mut self, c: &Call, name: Name) -> BlankOrigin {
        let (head, binder) = (c.head, Thing::Implicit(sym(name)));
        match c.con {
            Some(_) => BlankOrigin::Field {
                con: head,
                field: binder,
            },
            None => BlankOrigin::Implicit {
                head,
                binder,
                by_result: self.by_result(head, name),
            },
        }
    }

    /// The head at the arguments so far. `follows`: the term stays the bare head, and the arguments wait in `calls.terms`.
    fn built(&mut self, s: &Spine, c: &mut Call, head: Head, follows: bool) -> Out {
        let (args, values) = (s.terms..self.calls.terms.len(), c.base..c.base + c.len);
        let f = match head {
            Head::Term(out, _) => out,
            Head::Const(what, ..) => {
                let ls = self.instance(c).levels();
                let f = Out::term(match what {
                    Const::Def(d) => self.m.reference(Node::Def(d, ls)),
                    Const::Data(d, sort) => self.m.reference(Node::Data(d, sort, ls)),
                    Const::Record(r) => self.m.reference(Node::Record(r, ls)),
                    Const::PathCon(con) => self.m.reference(Node::PathCon(con, ls)),
                    Const::Con(con) | Const::Short(con) => {
                        let (_, data, _, info) = self.m.con_of(con);
                        let (params, all) = (data.params.len(), info.fields.len());
                        let left = (params + all - args.len()) * usize::from(c.short);
                        for x in (0..left as u32).rev() {
                            let x = self.m.out().var(x);
                            self.calls.terms.push(x);
                        }
                        let fields = &self.calls.terms[args.start + params..];
                        let tm = self.m.out().mk(Node::Con(con, fields));
                        self.mark_read_as(s.e, tm);
                        let fields = &self.calls.values[values.start + params..values.end];
                        let val = if s.want {
                            self.m.con_value(con, fields)
                        } else {
                            Val::NONE
                        };
                        return Out { tm, val };
                    }
                });
                // (a recursive call has the pattern for its name)
                if !matches!(c.head, Thing::Item(g) if self.looks.row(g).pattern) {
                    self.mark_read_as(s.e, f.tm);
                }
                f
            }
        };
        let tm = match follows {
            true => f.tm,
            false => self.m.out().app(f.tm, &self.calls.terms[args]),
        };
        if !s.want {
            return Out::term(tm);
        }
        let f = self.valued(s.cx, f).val;
        // (a large function that was found stays applied, in whichever order its kin are found)
        let found = self.m.peek(f);
        let stays = found.tag() == Tag::Cell
            && (self.m.is_put_off(found) || self.m.solved_by(found).is_some());
        let f = if stays { found } else { self.m.open(f) };
        let val = self.m.apps(f, self.calls.values[values].iter().copied());
        Out { tm, val }
    }

    fn ended(&mut self, s: &Spine, out: Out, ty: Val, skeleton: u32) -> Res<Applied> {
        match s.end {
            End::Check(goal) => {
                let met = self.meet(s.cx, s.e, out, ty, goal);
                if met.is_err() {
                    self.hover_node(s.cx, s.e, Shows::Synthesized, out.tm, ty);
                }
                let (out, ty) = (met?, goal.ty);
                Ok(Applied { out, ty, skeleton })
            }
            _ => Ok(Applied { out, ty, skeleton }),
        }
    }

    /// The result's one comparison with the expected type.
    fn meets_goal(&mut self, cx: Cx, at: Place, c: &Call, ty: Val, goal: Val) -> Res {
        let (con, head) = (c.con.filter(|_| !c.short), c.head);
        let late = con.map_or(Late::Result, |_| Late::Types);
        let refuse = |el: &mut Self, reason| match con {
            Some(_) => el.lands_elsewhere((cx, at), head, [ty, goal], reason),
            None => of_a_term(el.show(cx, goal), el.show(cx, ty), reason).at(at),
        };
        self.same(Site::new(cx, at, late), None, [ty, goal], c.states, refuse)
            .map(drop)
    }

    /// Something is to be applied whose type `f` is no Π. None: the prefix has moved on.
    fn no_function(
        &mut self,
        s: &Spine,
        prefix: &mut Prefix,
        gives: &mut Gives,
        out: Out,
        f: Val,
    ) -> Res<Option<Applied>> {
        let (cx, next) = (s.cx, self.next_given(*gives));
        let at = next.map_or(s.at, |it| it.1);
        let stated = match prefix.head {
            Head::Term(_, ty) => ty,
            _ => f,
        };
        if self.m.kind_of(f) == Some(Kind::Sub) {
            let (out, ty) = self.unwrapped(cx, at, out, f)?;
            prefix.head = Head::Term(out, ty);
            return Ok(None);
        }
        if let (Some(it), _) = self.place(prefix.skeleton)
            && self.m.blocker(f).is_none()
        {
            return Err(ExpectedFunctionType::DeclaredImplicitAtNoFunctionType {
                head: prefix.thing,
                implicit: binder(it.name, it.instance),
                actual: self.show(cx, stated),
            }
            .at(at));
        }
        let Some((give, _)) = next else {
            return self.ended(s, out, f, prefix.skeleton).map(Some);
        };
        match give {
            Give::Levels => return Err(TypeMismatch::LevelArgumentsNotAfterTheName.at(at)),
            Give::Named(label, _) if self.m.blocker(f).is_none() => {
                let c = self.call(
                    prefix,
                    Tm(0),
                    LevelArgs::NONE,
                    Scope::empty(Lenv::NONE),
                    None,
                );
                let applied = (self.show_tm(cx, out.tm), self.show(cx, stated));
                return Err(self.names_no_place(&c, (0, Some(applied)), label));
            }
            _ => {}
        }
        if self.m.kind_of(f) == Some(Kind::Ext) {
            prefix.head = self.at_dimensions(s, gives, (out, prefix.thing), [f, stated])?;
            return Ok(None);
        }
        if let Some(b) = self.m.blocker(f) {
            let (e, prefix, text, more) = (s.e, *prefix, gives.text, gives.more.to_vec());
            let rest = move |el: &mut El<'_, '_>, end, when| match when {
                When::Ready => el.apply(cx, e, prefix, Gives { text, more: &more }, end, true),
                When::Last => {
                    let undetermined = blank(b);
                    Err(ExpectedFunctionType::AppliedAtAnOpenType { undetermined }.at(at))
                }
            };
            return self.rest_waits(cx, e, s.end, f, rest).map(Some);
        }
        if f == Val::INTERVAL {
            return Err(ExpectedFunctionType::DimensionAppliedToAnArgument.at(at));
        }
        let explicit = |it: &&Arg| matches!(it.kind, ArgKind::Explicit(_));
        let written = self.tree[gives.text].iter().filter(explicit).count();
        Err(ExpectedFunctionType::AppliedAtNoFunctionType {
            actual: self.show(cx, stated),
            head: prefix.thing,
            left: (written + gives.more.len()) as u32,
        }
        .at(at))
    }

    /// An element of a cube at all its dimensions.
    fn at_dimensions(
        &mut self,
        s: &Spine,
        gives: &mut Gives,
        (out, head): (Out, Thing),
        [f, stated]: [Val; 2],
    ) -> Res<Head> {
        let Node::Ext(arity, ..) = self.m.terms.node(self.m.text_in(f)) else {
            unreachable!()
        };
        let (given, cx) = ((gives.text.len() + gives.more.len()) as u32, s.cx);
        if given < arity {
            let at = self.next_given(*gives).expect("an argument").1;
            return Err(ExpectedFunctionType::CubeAppliedToTooFewDimensions {
                given,
                arity,
                actual: self.show(cx, stated),
            }
            .at(at));
        }
        let mut dims = Vec::new();
        for nth in 1..=arity {
            dims.push(match self.next_given(*gives).expect("an argument") {
                (Give::Text(e), _) => self.dim(cx, e).map_err(|no| match nth {
                    1 => no.within(InACall {
                        call: s.at,
                        argument: self.tree.at(e),
                        head,
                        ty: self.show(cx, f),
                        solved: false,
                    }),
                    _ => no,
                })?,
                (Give::Have(r, Val::INTERVAL), _) => r,
                (Give::Have(_, ty), at) => {
                    let (of, binds) = (Some(head), self.show(cx, ty));
                    let it = TypeMismatch::SectionTakesADimension {
                        of,
                        at: self.show(cx, f),
                        binds,
                    };
                    return Err(it.at(at));
                }
                (_, at) => {
                    let found = NoDimension::NoArgument { nth, arity };
                    return Err(TypeMismatch::DimensionExpected { found }.at(at));
                }
            });
            match gives.text.is_empty() {
                true => gives.more = &gives.more[1..],
                false => gives.text = gives.text.skip(1),
            }
        }
        let tms = Vec::from_iter(dims.iter().map(|r| r.tm));
        let run = self.m.run_of(&Vec::from_iter(dims.iter().map(|r| r.val)));
        let mut applied = Out::term(self.mk(Node::ExtApp(out.tm, &tms)));
        if s.want {
            let e = self.valued(cx, out).val;
            applied.val = match e.tag() == Tag::Cell && self.m.is_put_off(e) {
                true => self.later(cx, applied.tm),
                false => self.m.ext_app(e, run, f),
            };
        }
        Ok(Head::Term(applied, self.m.family(f, run)))
    }

    /// The rest of the spine waits for the type `f` of what it applies or projects.
    fn rest_waits(
        &mut self,
        cx: Cx,
        e: TmId,
        end: End,
        f: Val,
        rest: impl FnOnce(&mut El<'_, '_>, End, When) -> Res<Applied> + 'static,
    ) -> Res<Applied> {
        let (at, on) = (self.tree.at(e), self.m.blocker(f));
        let ty = match end {
            End::Check(goal) => goal.ty,
            End::Synth => self.type_that_waits(cx, at, on),
            End::Keep if self.in_an_entry(cx) => {
                let ty = self.type_that_waits(cx, at, on);
                let go = move |el: &mut El<'_, '_>, when| {
                    let it = rest(el, end, when)?;
                    let it = el.past_what_is_given(cx, at, it)?;
                    el.note_kept_late(cx, e, it.skeleton);
                    el.same_types(cx, at, [it.ty, ty], false, crate::rules::of_a_term)
                        .map(|()| it.out)
                };
                let out = self.wait(cx, ty, at, Until::Head(f), Speaks::Refuses, go)?;
                let skeleton = 0;
                return Ok(Applied { out, ty, skeleton });
            }
            End::More | End::Keep => return rest(self, end, When::Last),
        };
        let end = End::Check(Goal::wanted(ty));
        let go = move |el: &mut El<'_, '_>, when| Ok(rest(el, end, when)?.out);
        let out = self.wait(cx, ty, at, Until::Head(f), Speaks::Refuses, go)?;
        let skeleton = 0;
        Ok(Applied { out, ty, skeleton })
    }

    /// The line of a `tcoe`: synthesized, with no implicit index put in at its end.
    pub fn line_of_a_tcoe(&mut self, cx: Cx, e: TmId) -> Res<Out> {
        let (h, mut text) = self.head_and_args(e);
        if !matches!(self.tree[h], Text::Global(..) | Text::FromOutside(_)) {
            return Ok(self.synth(cx, e, true)?.0);
        }
        let mut prefix = self.head(cx, h, &mut text, true)?;
        if let Head::Const(Const::Data(d, _), .., leading) = prefix.head {
            let silent = match leading {
                Leading::Blocks(n) => n as usize,
                Leading::Passed(all) => self.m.parts(all).len(),
                _ => 0,
            };
            let own = self.m.data(d).params.len() - silent;
            let places = Vec::from_iter(self.places(prefix.skeleton).take(own));
            prefix.skeleton = self.skeleton(&places);
        }
        self.hover_head(cx, e, prefix);
        let it = self.apply(cx, e, prefix, Gives { text, more: &[] }, End::Synth, true)?;
        self.mark_read(e);
        Ok(self.valued(cx, it.out))
    }
}

impl LevelArgs {
    pub const NONE: LevelArgs = LevelArgs {
        all: Levels::NONE,
        left_out: 0,
        bounded: false,
        derived: false,
    };
}

/// The places that were unknown, and how much had been noted for words.
type BeforeAMatch = (BitSet, usize, u32);

fn omitted(name: Name, instance: bool) -> At {
    if instance {
        At::Instance(name)
    } else {
        At::Omitted(name)
    }
}

pub fn binder(name: Name, instance: bool) -> Thing {
    if instance {
        Thing::Instance(sym(name))
    } else {
        Thing::Implicit(sym(name))
    }
}
