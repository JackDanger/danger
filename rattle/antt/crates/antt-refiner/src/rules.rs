// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The judgments, and which rule each form has (s4 §4.1).

use crate::wait::{Late, Site};
use crate::{Cx, El, Out, Res};
use antt_tree::finding::parts::CheckedOnly;
use antt_tree::finding::{
    CannotInfer, Matter, NotYetSupported, RewriteNeedsPath, Shown, TypeMismatch, Why,
};
use antt_tree::made::Shows;
use antt_tree::syntax::{Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{Level, Node, Tm, Val};

/// What a term is checked against.
#[derive(Clone, Copy)]
pub struct Goal {
    pub ty: Val,
    /// The value is wanted: the caller evaluates the term, or types go on from it.
    pub want: bool,
    /// the faces that a hole here reports (face.rs); 0: none
    pub faces: u32,
    /// the implicit places of the signature that lie ahead (decl.rs); 0: none
    pub ahead: u32,
}

impl Goal {
    /// A part that is only built into the term around it.
    pub fn part(ty: Val) -> Goal {
        Goal {
            ty,
            want: false,
            faces: 0,
            ahead: 0,
        }
    }

    pub fn wanted(ty: Val) -> Goal {
        Goal {
            want: true,
            ..Goal::part(ty)
        }
    }
}

/// What stands where a type stands.
#[derive(Clone, Copy, PartialEq)]
pub enum Sort {
    Kan(Level),
    Pre,
    Interval,
    Cof,
    Proof,
}

pub fn of_a_term(expected: Shown, actual: Shown, reason: Why) -> TypeMismatch {
    TypeMismatch::OfATerm {
        expected,
        actual,
        reason,
    }
}

impl El<'_, '_> {
    /// `e ⇐ goal`. Returns the term, with its value if that is wanted, or a stand-in if a comparison waits.
    pub fn check(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        self.m.a_rule();
        let cx = self.arrived(cx, e);
        let outer = self.told.in_hand.replace(e);
        let (began, inside) = (self.check_begins(), self.now.inside);
        self.now.inside |= self.now.in_a_type;
        let out = if goal.want || self.each_part_is_read() {
            let at = self.tree.at(e);
            self.guarded_part(cx, goal.ty, at, |el| el.check_entered(cx, e, goal))
        } else {
            self.check_entered(cx, e, goal)
        };
        (self.told.in_hand, self.now.inside) = (outer, inside);
        self.check_ends(began);
        if self.mode.asked.goals {
            self.note_the_goal(cx, e, goal.ty);
        }
        let out = out.map_err(|no| no.in_text(Some(e)))?;
        self.mark_read(e);
        self.stands_at(out.tm, self.tree.at(e));
        if self.mode.hovers && !self.inserts_before(e, goal) {
            self.hover_node(cx, e, Shows::Checked, out.tm, goal.ty);
        }
        Ok(if goal.want { self.valued(cx, out) } else { out })
    }

    /// The term alone, of a part that is only built in.
    pub fn check_part(&mut self, cx: Cx, e: TmId, ty: Val) -> Res<Tm> {
        Ok(self.check(cx, e, Goal::part(ty))?.tm)
    }

    fn check_entered(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        if goal.ahead != 0
            && let Some(next) = self.place(goal.ahead).0
        {
            return self.check_ahead(cx, e, next, goal);
        }
        if let Text::Unfold(names, body) = self.tree[e] {
            let ty = self.m.open(goal.ty);
            // (a hypothesis before an implicit place is entered first)
            if goal.ahead == 0 || self.partial(ty).is_none() {
                return self.check_unfold(cx, e, names, body, goal);
            }
        }
        match self.enter_goal(cx, e, goal)? {
            Some(out) => Ok(out),
            None => self.check_form(cx, e, goal),
        }
    }

    /// Checks by the form of the text, with the run open and the goal entered; only a hole meets a subtype here.
    pub fn check_form(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        self.m.meter.probe();
        if !self.now.in_a_type && goal.ty.as_universe().is_some() {
            self.now.in_a_type = true;
            let read = match self.now.around {
                0 => self.until_it_ends(|el| el.check_form(cx, e, goal)),
                _ => self.check_form(cx, e, goal),
            };
            self.now.in_a_type = false;
            return read;
        }
        let cx = match self.tree[e] {
            Text::Tuple(_) | Text::RecordLit(_) | Text::RecordUpdate(..) => self.at_a_value(cx, e),
            _ => cx,
        };
        match self.tree[e] {
            Text::Lam(binders, body) => self.check_lam(cx, e, binders, body, goal),
            Text::Let { .. } => self.check_let(cx, e, goal),
            Text::Tuple(parts) => self.check_tuple(cx, e, parts, goal),
            Text::RecordLit(fields) => self.check_record(cx, e, fields, goal),
            Text::RecordUpdate(r, fields) => self.check_update(cx, e, r, fields, goal),
            Text::End(_) | Text::Numeral(_) | Text::Text(_) => self.check_literal(cx, e, goal),
            Text::Hole { .. } => self.check_hole(cx, e, goal),
            Text::Blank => self.check_blank(cx, e, goal),
            Text::Sys(_) | Text::Hcom { .. } | Text::Com { .. } | Text::Vin(_) => {
                self.check_cube(cx, e, goal)
            }
            Text::Elim { .. } => self.check_elim(cx, e, goal),
            Text::Call(call) => self.check_call(cx, e, call, goal),
            Text::Section(..) => self.check_section(cx, e, goal),
            text if text.is_spine() => self.check_spine(cx, e, goal),
            _ => self.switch_modes(cx, e, goal),
        }
    }

    /// `e ⇒ A'`, and `A'` meets the goal.
    pub fn switch_modes(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        let (out, ty) = self.synth_form(cx, e, goal.want)?;
        self.meet(cx, e, out, ty, goal)
    }

    /// A term in hand, of type `ty`, meets the goal: the forms that no text writes are put in, and the types are compared (s4 §4.1).
    pub fn meet(&mut self, cx: Cx, e: TmId, out: Out, ty: Val, goal: Goal) -> Res<Out> {
        let site = Site::new(cx, self.tree.at(e), Late::Result);
        self.meet_at(site, (out, ty), goal.ty, of_a_term)
    }

    /// The kernel infers the term's type, and so repeats its comparison with the type that is wanted.
    pub fn states_its_type(&self, cx: Cx, mut t: Tm) -> bool {
        let mut depth = Some(cx.depth());
        loop {
            t = match self.m.node(t) {
                Node::Let(_, _, on) => (on, depth = depth.map(|it| it + 1)).0,
                Node::Moved(on, _) => (on, depth = None).0,
                Node::App(on, _) | Node::Proj(on, _) | Node::ExtApp(on, _) => on,
                Node::OutS(on) | Node::Both(on, _) => on,
                // (what is put in for a blank or a recursive call may be a form that is checked)
                Node::Blank(_) => return false,
                Node::Var(x) => {
                    return !depth
                        .is_some_and(|it| self.is_to_be_served(cx, it.wrapping_sub(x + 1)));
                }
                _ => return self.m.infers(t),
            }
        }
    }

    /// Two types are compared; `refuse` is given the wanted one first.
    pub fn same_types(
        &mut self,
        cx: Cx,
        at: Place,
        [found, wanted]: [Val; 2],
        repeated: bool,
        refuse: impl FnOnce(Shown, Shown, Why) -> TypeMismatch,
    ) -> Res {
        let site = Site::new(cx, at, Late::Types);
        self.same(site, None, [found, wanted], repeated, |el, reason| {
            refuse(el.show(cx, wanted), el.show(cx, found), reason).at(at)
        })
        .map(drop)
    }

    /// `meet`, where `refuse` is given the two types, the wanted one first.
    pub fn meet_or(
        &mut self,
        cx: Cx,
        at: Place,
        it: (Out, Val),
        wanted: Val,
        refuse: impl FnOnce(Shown, Shown, Why) -> TypeMismatch,
    ) -> Res<Out> {
        self.meet_at(Site::new(cx, at, Late::Types), it, wanted, refuse)
    }

    fn meet_at(
        &mut self,
        site: Site,
        (out, ty): (Out, Val),
        wanted: Val,
        refuse: impl FnOnce(Shown, Shown, Why) -> TypeMismatch,
    ) -> Res<Out> {
        if ty == wanted {
            return Ok(out);
        }
        let (cx, at) = (site.cx, site.at);
        let (out, found) = self.coerced_for(cx, at, out, ty, wanted)?;
        self.same(
            site,
            None,
            [found, wanted],
            self.states_its_type(cx, out.tm),
            |el, reason| {
                let ty = el.past_its_proofs(ty);
                refuse(el.show(cx, wanted), el.show(cx, ty), reason).at(at)
            },
        )?;
        Ok(out)
    }

    /// `e ⇒ A`. Returns the term, with its value if that is wanted, or a stand-in if a comparison waits.
    pub fn synth(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
        let cx = self.arrived(cx, e);
        self.synth_by(cx, e, want, |el| el.synth_form(cx, e, want))
    }

    fn synth_by(
        &mut self,
        cx: Cx,
        e: TmId,
        want: bool,
        rule: impl FnOnce(&mut Self) -> Res<(Out, Val)>,
    ) -> Res<(Out, Val)> {
        self.m.a_rule();
        let outer = self.told.in_hand.replace(e);
        let found = if want || self.each_part_is_read() {
            self.guarded_synth(cx, self.tree.at(e), rule)
        } else {
            rule(self)
        };
        self.told.in_hand = outer;
        let found = found.map_err(|no| no.in_text(Some(e)))?;
        self.mark_read(e);
        self.stands_at(found.0.tm, self.tree.at(e));
        self.hover_node(cx, e, Shows::Synthesized, found.0.tm, found.1);
        Ok((
            if want {
                self.valued(cx, found.0)
            } else {
                found.0
            },
            found.1,
        ))
    }

    /// `synth`, as the first half of a check.
    pub fn synth_to_check(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
        let cx = self.arrived(cx, e);
        let began = self.check_begins();
        let found = self.synth_by(cx, e, want, |el| match el.tree[e] {
            Text::RecordUpdate(r, fields) => el.synth_update(cx, e, r, fields, false),
            _ => el.synth_form(cx, e, want),
        });
        self.check_ends(began);
        found
    }

    /// Synthesizes by the form of the text, with the run open.
    pub fn synth_form(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
        self.m.meter.probe();
        let at = self.tree.at(e);
        let only = |of| Err(CannotInfer::NoTypeIsKnownHere { of }.at(at));
        match self.tree[e] {
            text if text.is_spine() => self.synth_spine(cx, e, want),
            Text::Section(..) => self.synth_section(cx, e),
            Text::Lam(binders, body) => self.synth_lam(cx, e, binders, body),
            Text::Let { .. } => self.synth_let(cx, e, want),
            Text::RecordUpdate(r, fields) => self.synth_update(cx, e, r, fields, true),
            Text::Hole { .. } => self.synth_hole(cx, e),
            Text::Blank => Err(CannotInfer::BlankWhereNoTypeIsKnown.at(at)),
            Text::Type(_)
            | Text::Pi(..)
            | Text::Ext(..)
            | Text::Sub(..)
            | Text::Times(_)
            | Text::RecTy(_)
            | Text::I
            | Text::F
            | Text::Prf(_)
            | Text::Cof(_) => self.synth_former(cx, e),
            Text::Coe { .. } | Text::Com { .. } | Text::V(_) | Text::Vproj(_) => {
                self.synth_cube(cx, e)
            }
            Text::Elim { .. } => self.synth_elim(cx, e),
            Text::Call(call) => self.synth_call(cx, e, call),
            Text::InS(_) => Err(NotYetSupported::InSOrOutSWritten { ins: true }.at(at)),
            Text::OutS(_) => Err(NotYetSupported::InSOrOutSWritten { ins: false }.at(at)),
            Text::Refused(k) => Err(Finding::new(at, Matter::BySession(k))),
            Text::Tuple(_) => only(CheckedOnly::Tuple),
            Text::RecordLit(fields) if fields.is_empty() => only(CheckedOnly::EmptyRecord),
            Text::RecordLit(_) => only(CheckedOnly::RecordValue),
            Text::End(_) => only(CheckedOnly::Endpoint),
            Text::Numeral(_) => only(CheckedOnly::Numeral),
            Text::Text(_) => only(CheckedOnly::QuotedText),
            Text::Sys(_) => only(CheckedOnly::System),
            Text::Hcom { .. } => only(CheckedOnly::Hcom),
            Text::Vin(_) => only(CheckedOnly::Vin),
            Text::Unfold(..) => only(CheckedOnly::Unfold),
            Text::Back(_) => Err(RewriteNeedsPath::BackOutsideAList.at(at)),
            Text::Brought(..) => Err(RewriteNeedsPath::NameOfASetAsATerm.at(at)),
            _ => unreachable!("a name or an application"),
        }
    }

    /// `e type`. A type is evaluated as it stands, so each check in it is guarded by itself.
    pub fn ty(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Sort)> {
        if std::mem::take(&mut self.now.annotates) {
            return self.type_of_a_value(cx, e, want);
        }
        let (from, since) = (self.lifts.end_with_their_type.len(), self.mark());
        let read = match self.now.around {
            0 if self.now.inside => (self.type_of_a_value(cx, e, want))
                .and_then(|it| self.these_end(from, false).map(|()| it)),
            0 => self.until_it_ends(|el| el.type_of_a_value(cx, e, want)),
            _ => self.type_of_a_value(cx, e, want),
        }?;
        self.still_unsaid(since).map(|()| read)
    }

    /// The value that follows may decide what waits in it.
    pub fn type_of_a_value(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Sort)> {
        self.m.a_rule();
        let outer = std::mem::replace(&mut self.now.in_a_type, true);
        let read = self.part_by_part(|el| el.type_form(cx, e));
        self.now.in_a_type = outer;
        let (out, sort) = read?;
        Ok((if want { self.valued(cx, out) } else { out }, sort))
    }
}
