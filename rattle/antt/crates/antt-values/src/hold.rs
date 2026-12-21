// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What has been written is held to what it was written from: no variable stands where another was found. In every build this
//! is asked of what typing does not force, of which the kernel would take another; in test builds of all.
//! The two are gone through side by side as far as they have one form, and nothing is computed unless two forms differ.
//! A panic in here says nothing of a term that the kernel has taken: it is counted as not held, the machine is not used
//! again, and the audit build stops.

use crate::Held as Symbols;
use crate::hash::Set;
use crate::machine::Machine;
use crate::scope::{Cx, Scope};
use crate::term::{Binder, BlankId, Labels, Name, Node, Tm, tag};
use crate::value::*;
use crate::view::View;

pub const HOLDS: bool = cfg!(any(debug_assertions, antt_audit_read_back));

/// The work for each, and for a closed term that is finished.
const WORK: [u64; 2] = [1 << 16, u64::MAX];
/// The least for all.
const LEAST: u64 = 1 << 18;
/// Pairs in a long walk.
const MANY: usize = 1 << 9;
/// The work to compare two parts.
const A_PART: u64 = 1 << 11;

#[derive(Clone, Copy)]
pub enum Held {
    /// a term with the solutions put in, and as it was
    Finished(Cx, Tm, Tm),
    /// a term, and the value from which it was read, with its type if that is known
    Read(Cx, Tm, [Val; 2]),
    /// a blank away from its own place and what has solved it, or a call and what it stands for; and their type
    Solved(u32, [Val; 3]),
    /// a term or type that was closed, what it was here, and its type, if that is known; where its arguments are kept
    Closed(Scope, u32, [Tm; 3], [u32; 2]),
    /// a closed function whose body is a call, what it stands for, and their type: the call is read in the item that was put
    Unfolds([Tm; 3]),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Side {
    Text(Scope, Tm),
    Value(Val),
}
use Side::*;

/// What two sides share if they have one form, and their parts.
type Form = ((u8, u32), Vec<Side>);

struct Walk {
    seen: Set<[Side; 2]>,
    /// calls were opened, so that one may have come to another of the same name
    opened: bool,
    /// one is the other's text, moved
    moved: bool,
    /// the same, among variables that may have no value
    closed: bool,
}

impl Machine<'_> {
    pub fn hold(&mut self, it: Held) {
        if HOLDS && !self.audit.busy {
            self.owed.push(it);
        }
    }

    /// The same in every build, and before the others.
    pub fn hold_always(&mut self, it: Held) {
        if !self.audit.busy {
            self.owed_first.push(it);
        }
    }

    /// What has been noted so far comes before what follows.
    pub fn hold_these_first(&mut self) {
        self.owed_first.append(&mut self.owed);
    }

    /// What has been noted so far, in the order in which it is asked: of the others the last come first. `all`: nothing is open.
    pub fn to_be_held(&mut self, all: bool) -> Vec<Held> {
        let (mut first, rest) = (
            std::mem::take(&mut self.owed_first),
            std::mem::take(&mut self.owed),
        );
        first.extend(rest.into_iter().rev());
        first.retain(|&it| {
            all || match it {
                Held::Read(_, t, [v, _]) => !self.terms.hole(t) && !v.meta(),
                Held::Finished(_, new, _) => !self.terms.hole(new),
                _ => false,
            }
        });
        first
    }

    /// None: a variable is misplaced. Else how many were passed over, since they took more than their share or all took
    /// more than an eighth of the task's work. No one is charged for it.
    pub fn are_held(&mut self, all: Vec<Held>) -> Option<u32> {
        self.unweighed(|m| m.each_is_held(all))
    }

    fn each_is_held(&mut self, all: Vec<Held>) -> Option<u32> {
        let (before, mut passed) = (self.meter.clone(), Some(self.dropped_unheld));
        let until = before.spent() + LEAST.max(before.spent() / 8);
        let mut walks = [0, 1, 2, 3].map(|k| Walk {
            seen: Set::default(),
            opened: k == 1,
            moved: k == 2,
            closed: k == 3,
        });
        let (types, broke) = (std::mem::take(&mut self.owed_types), self.broke.len());
        let args = std::mem::take(&mut self.owed_args);
        (self.audit.busy, self.audit.holds, self.audit.apart) = (true, true, None);
        for it in all {
            self.meter.anew();
            let sides = |m: &mut Self| match it {
                Held::Finished(cx, new, old) => {
                    let typed = types
                        .iter()
                        .find(|it| (it.0, it.1.env.list) == (new, cx.env.list));
                    let (cx, ty) = match typed.map(|it| (it.1, it.2)) {
                        None => (cx, Val::NONE),
                        Some((cx, Ok(ty))) => (cx, ty),
                        Some((cx, Err((ty, held)))) => {
                            let s = m.holding(held);
                            let cx = m.under(cx, s);
                            (cx, m.put_off_in(cx.env, ty))
                        }
                    };
                    let mut text = |t| Text(m.revived(cx).env, t);
                    (cx.depth, [text(new), text(old)], ty)
                }
                Held::Read(cx, t, [v, ty]) => {
                    (cx.depth, [Text(m.revived(cx).env, t), Value(v)], ty)
                }
                Held::Solved(depth, [a, b, ty]) => (depth, [Value(a), Value(b)], ty),
                Held::Unfolds([mut new, mut old, ty]) => {
                    let (mut cx, mut ty) = (
                        Cx::empty(Lenv::NONE),
                        m.eval_in(Scope::empty(Lenv::NONE), ty),
                    );
                    while let (Node::Lam(_, x), Node::Lam(_, y)) = (m.node(new), m.node(old)) {
                        ty = m.force(ty);
                        let (dom, it);
                        dom = m.pi_dom(ty);
                        (cx, it) = m.assume(cx, dom);
                        (new, old, ty) = (x, y, m.pi_cod(ty, it));
                    }
                    let (f, args) = crate::data::spine(m.terms, new);
                    let body = (m.terms.def(f)).and_then(|it| m.body_text(it.0, Symbols::NONE));
                    let body = body.expect("a twin is called, and has a body");
                    (
                        cx.depth,
                        [m.entered(cx.env, body, &args), Text(cx.env, old)],
                        ty,
                    )
                }
                Held::Closed(at, depth, [closed, old, ty], [from, to]) => {
                    let args = &args[from as usize..to as usize];
                    let ty = if ty == Tm(0) {
                        Val::NONE
                    } else {
                        m.put_off_in(at, ty)
                    };
                    (depth, [m.entered(at, closed, args), Text(at, old)], ty)
                }
            };
            let Ok((depth, both, ty)) = self.catch(sides) else {
                passed = passed.map(|n| n + 1);
                continue;
            };
            let w = &mut walks[match it {
                Held::Finished(..) | Held::Read(..) => 0,
                Held::Solved(..) => 1,
                Held::Unfolds(_) => 2,
                Held::Closed(..) => 3,
            }];
            let twins = matches!(it, Held::Finished(..));
            let share = WORK[usize::from(depth == 0)].min(until.saturating_sub(self.meter.spent()));
            match self.catch(|m| m.within(share, |m| m.side_by_side(w, both, depth, twins, false)))
            {
                Ok(Some(true)) => continue,
                Ok(Some(false)) => {
                    self.meter.anew();
                    let left = until.saturating_sub(self.meter.spent());
                    let apart = |m: &mut Self| m.within(left, |m| m.told_apart(depth, both, ty));
                    match self.catch(apart).ok().flatten().flatten() {
                        Some(true) => {
                            passed = None;
                            self.audit.apart = self.audit.apart.or(Some(it));
                        }
                        Some(false) => {}
                        None => passed = passed.map(|n| n + 1),
                    }
                }
                _ => passed = passed.map(|n| n + 1),
            }
            w.seen.clear();
        }
        if self.broke.len() > broke {
            self.audit.broke_the_hold = self.broke.drain(broke..).next();
            self.audit.spoiled = true;
            if cfg!(antt_audit_read_back) {
                self.fail_the_audit("the hold has broken", &[]);
            }
        }
        (self.audit.busy, self.audit.holds) = (false, false);
        self.meter = before;
        passed
    }

    /// The first that was not held, since this was last asked.
    pub fn was_not_held(&mut self) -> Option<Held> {
        self.audit.apart.take()
    }

    /// A panic was caught while terms were held.
    pub fn is_spoiled(&self) -> bool {
        self.audit.spoiled
    }

    pub fn what_broke_the_hold(&mut self) -> Option<String> {
        self.audit.broke_the_hold.take()
    }

    /// What stands beneath the binders of a closed term, with the arguments for them.
    fn entered(&mut self, at: Scope, mut t: Tm, args: &[Tm]) -> Side {
        let (mut inner, mut args) = (Scope::empty(at.lv), args.iter().peekable());
        while let Some(&&x) = args.peek() {
            let (x, body) = match self.node(t) {
                Node::Let(_, value, body) => (self.put_off_in(inner, value), body),
                Node::Lam(_, body) | Node::Pi(_, body) => {
                    args.next();
                    (self.put_off_in(at, x), body)
                }
                _ => unreachable!("a closed term binds what it is applied to"),
            };
            (inner, t) = (self.push_on(inner, x), body);
        }
        Text(inner, t)
    }

    /// The type of a term that has been finished, and the context, with its symbols, in which it was read at that type.
    pub fn is_of_type(&mut self, t: Tm, cx: Cx, ty: Result<Val, (Tm, Symbols)>) {
        if HOLDS {
            self.owed_types.push((t, cx, ty));
        }
    }

    /// `closed`, at these arguments, is to be `old`.
    pub fn hold_closed(&mut self, (at, depth): (Scope, u32), terms: [Tm; 3], args: &[Tm]) {
        let from = self.owed_args.len() as u32;
        self.owed_args.extend(args);
        let to = crate::limit::narrow(self.owed_args.len());
        self.hold_always(Held::Closed(at, depth, terms, [from, to]));
    }

    /// What looks misplaced is refused only if conversion tells the two apart at their type. None: that is not known.
    fn told_apart(&mut self, depth: u32, both: [Side; 2], ty: Val) -> Option<bool> {
        let [a, b] = both.map(|it| self.value_of(it)).map(|v| self.open(v));
        let told = [b, a].into_iter().filter(|v| v.neutral());
        let ty = ty
            .some()
            .or_else(|| told.into_iter().find_map(|v| self.type_of(v).some()));
        let former = |v| {
            use View::*;
            matches!(
                self.view(v),
                Pi(..) | RecTy(..) | Record(..) | Data(..) | Ext(..) | Sub(..) | Type(_)
            )
        };
        let ty = ty.or((former(a) || former(b)).then_some(Val::NONE))?;
        // (a type that does not show itself here has no rule for what was built at it)
        let built = |m: &mut Self, v| !m.force(v).neutral();
        (!(self.force(ty).neutral() && built(self, a) && built(self, b))).then_some(())?;
        Some(!self.conv(depth as usize, ty, a, b))
    }

    /// Through variables, lets, solved blanks and cells, to a text that has a form or a value that is no closure.
    fn behind(&mut self, mut it: Side) -> Side {
        loop {
            self.tick();
            it = match it {
                Text(at, t) => match self.node(t) {
                    Node::Var(x) => Value(self.at_index(at, x)),
                    Node::Blank(_) => Value(self.eval_in(at, t)),
                    Node::Moved(t, []) => Text(Scope::empty(at.lv), t),
                    _ if self.terms.loose(t) == 0 => return Text(Scope::empty(at.lv), t),
                    _ => return it,
                },
                Value(v) if v.tag() <= Tag::Lit => return it,
                Value(v) if let Some((id, at)) = self.away(v) => Text(at, self.own_term(id).tm),
                Value(v) => match self.kind(v) {
                    Kind::Blank if let Some(v) = self.solution(BlankId(self.aux(v))) => Value(v),
                    Kind::Put if self.aux(v) == crate::scope::TYPED => Value(self.part(v, 0)),
                    Kind::Line => return it,
                    _ if self.is_closure(v) => Text(self.scope_of(v), self.text_in(v)),
                    _ => return it,
                },
            };
        }
    }

    /// Of what binds no variable.
    fn form(&mut self, it: Side) -> Option<Form> {
        let values = |all: Run| all.iter().map(Value).collect();
        Some(match it {
            Text(at, t) => {
                let texts = |all: &[Tm]| all.iter().map(|&t| Text(at, t)).collect();
                match self.node(t) {
                    Node::App(f, args) => match self.node(f) {
                        Node::Def(d, _) => ((tag::DEF, d.0), texts(args)),
                        Node::Data(d, ..) => ((tag::DATATY, d.0), texts(args)),
                        Node::Record(r, _) => ((tag::RECORDTY, r.0), texts(args)),
                        _ => ((tag::APP, 0), texts(self.terms.children(t))),
                    },
                    Node::Con(c, fields) => ((tag::CON, c.0), texts(fields)),
                    Node::Rec(labels, fields) => ((tag::REC, labels.0), texts(fields)),
                    Node::Proj(of, label) => ((tag::PROJ, label.0), texts(&[of])),
                    _ => return None,
                }
            }
            Value(v) => match self.view(v) {
                View::Call(d, _, args) | View::Rigid(d, _, args) => ((tag::DEF, d.0), values(args)),
                View::Data(d, _, _, args) => ((tag::DATATY, d.0), values(args)),
                View::Record(r, _, args) => ((tag::RECORDTY, r.0), values(args)),
                View::App(..) => ((tag::APP, 0), values(self.parts(v))),
                View::Con(c, fields) => ((tag::CON, c.0), values(fields)),
                View::Rec(labels, fields) => ((tag::REC, labels.0), values(fields)),
                View::Proj(of, label) => ((tag::PROJ, label.0), vec![Value(of)]),
                _ => return None,
            },
        })
    }

    /// No: they seem to differ. `twins`: the environments are held entry by entry. `faces`: one may have made two dimensions one.
    fn side_by_side(
        &mut self,
        w: &mut Walk,
        both: [Side; 2],
        d: u32,
        twins: bool,
        faces: bool,
    ) -> bool {
        if matches!(both, [Text(_, t), Text(_, u)] if twins && t == u) {
            return true;
        }
        self.deeper();
        let [a, b] = both.map(|it| self.behind(it));
        if a == b {
            return true;
        }
        if let (Text(p, t), Text(q, u)) = (a, b)
            && t == u
            && !self.terms.hole(t)
        {
            return self.free(t, false).all(|x| {
                let values = [p, q].map(|at| Value(self.at_index(at, x)));
                self.side_by_side(w, values, d, false, faces)
            });
        }
        // (in a long walk a large text is known by the values that it names)
        let key = [a, b].map(|it| match it {
            Text(at, t) if w.seen.len() > MANY && self.terms.weight(t) > 8 => {
                Value(self.put_off_in(at, t))
            }
            _ => it,
        });
        let small = matches!(a, Text(_, t) if self.terms.weight(t) <= 4 && !self.terms.hole(t));
        if !(variable(a) || small || w.seen.insert(key)) {
            return true;
        }
        let stays = |(x, y): (Side, Side)| matches!((x, y), (Text(_, t), Text(_, u)) if t == u);
        let (twins, terms) = (twins && both.into_iter().zip([a, b]).all(stays), self.terms);
        let lets = |m: &mut Self, it| match it {
            Text(at, t) if let Node::Let(_, x, body) = m.node(t) => {
                let x = m.put_off_in(at, x);
                Some(Text(m.push_on(at, x), body))
            }
            Text(at, t) if let Node::The(_, x) = m.node(t) => Some(Text(at, x)),
            _ => None,
        };
        match (a, b) {
            (Value(x), Value(y))
                if let (View::Var(l), View::Var(k)) = (self.view(x), self.view(y))
                    && l == k =>
            {
                true
            }
            _ if let (Some((f, xs)), Some((g, ys))) = (self.form(a), self.form(b))
                && (f, xs.len()) == (g, ys.len()) =>
            {
                let head = |m: &mut Self, mut it| loop {
                    it = m.behind(it);
                    match m.form(it).filter(|_| w.closed) {
                        Some(((tag::APP | tag::PROJ, _), parts)) => it = parts[0],
                        Some(((of, _), _)) => break of == tag::DEF,
                        None => match it {
                            Value(v) => break v.tag() == Tag::Var,
                            Text(_, t) => break w.closed && terms.def(t).is_some(),
                        },
                    }
                };
                let rigid = match f.0 {
                    tag::DEF => !w.opened,
                    tag::APP => twins || w.moved || head(self, xs[0]) && head(self, ys[0]),
                    _ => true,
                };
                !rigid
                    || (xs.into_iter().zip(ys))
                        .all(|(x, y)| self.side_by_side(w, [x, y], d, twins, faces))
            }
            // (a reading keeps some lets and not others)
            (Text(p, t), Text(q, u))
                if terms.same_former(t, u)
                    && (twins || terms.tag(t) != tag::LET)
                    && (terms.tag(t) != tag::APP || self.one_head([(p, t), (q, u)])) =>
            {
                let faces = faces || terms.flags(t) & crate::term::DIM != 0;
                let first = [t, u].map(|t| terms.children(t));
                // (the next field of a record type stands under the same variables and one more)
                let (outer, mut p, mut q, mut under) = ((p, q), p, q, 0);
                terms.kids(t).zip(terms.kids(u)).all(|((x, more), (y, _))| {
                    if more < under {
                        ((p, q), under) = (outer, 0);
                    }
                    for j in std::mem::replace(&mut under, more)..more {
                        let new = match terms.tag(t) {
                            tag::LET => [
                                self.put_off_in(p, first[0][1]),
                                self.put_off_in(q, first[1][1]),
                            ],
                            _ => [self.bound_by(t, d + j); 2],
                        };
                        (p, q) = (self.push_on(p, new[0]), self.push_on(q, new[1]));
                    }
                    self.side_by_side(w, [Text(p, x), Text(q, y)], d + more, twins, faces)
                })
            }
            _ if let Some(a) = lets(self, a) => self.side_by_side(w, [a, b], d, false, faces),
            _ if let Some(b) = lets(self, b) => self.side_by_side(w, [a, b], d, false, faces),
            _ if let Some(both) = self
                .expanded([a, b], d)
                .or_else(|| self.expanded([b, a], d)) =>
            {
                (both.into_iter()).all(|(it, d)| self.side_by_side(w, it, d, false, faces))
            }
            _ => faces && !variable(a) && !variable(b) || self.may_be_equal([a, b], faces),
        }
    }

    /// Two applications of different forms, whose heads come to one text.
    fn one_head(&mut self, both: [(Scope, Tm); 2]) -> bool {
        let heads = both.map(|(at, t)| self.behind(Text(at, self.terms.children(t)[0])));
        matches!(heads, [Text(_, f), Text(_, g)] if f == g)
    }

    /// By η, of a value that is stuck on a variable and a record or a λ.
    fn expanded(&mut self, [a, b]: [Side; 2], d: u32) -> Option<Vec<([Side; 2], u32)>> {
        let Value(x) = a else { return None };
        (x.stuck() && self.principal_of(x).tag() == Tag::Var).then_some(())?;
        if let Some(((tag::REC, labels), fields)) = self.form(b) {
            let labels = self.terms.labels(Labels(labels)).iter();
            let field =
                |(&l, it): (&Name, Side)| ([Value(self.mk_frame(Kind::Proj, l.0, x, [])), it], d);
            return Some(labels.zip(fields).map(field).collect());
        }
        let Text(at, t) = b else { return None };
        let Node::Lam(Binder::Term | Binder::Dim, body) = self.node(t) else {
            return None;
        };
        let y = self.bound_by(t, d);
        Some(vec![(
            [Value(self.app(x, y)), Text(self.push_on(at, y), body)],
            d + 1,
        )])
    }

    /// Of two forms: no, if one is stuck on a variable or both are constructors, and the other is not seen to come to it.
    /// Under `faces` nothing is computed, since it may need them.
    fn may_be_equal(&mut self, both: [Side; 2], faces: bool) -> bool {
        let forms = both.map(|it| self.form(it).map(|f| f.0.0));
        let data = |k: usize| forms[k] == Some(tag::CON);
        let named = |k: usize| {
            variable(both[k])
                || matches!(
                    forms[k],
                    Some(tag::CON | tag::DATATY | tag::RECORDTY | tag::DEF)
                )
        };
        let stuck = both.map(|mut it| {
            while let Some(((tag::APP | tag::PROJ, _), parts)) = self.form(it) {
                it = self.behind(parts[0]);
            }
            variable(it)
        });
        let former = |k: usize| {
            matches!(forms[k], Some(tag::CON | tag::DATATY | tag::RECORDTY))
                || matches!(both[k], Value(v) if Self::is_literal(v))
                || matches!(both[k], Text(_, t) if self.terms.nat(t).is_some())
        };
        if stuck[0] && former(1)
            || stuck[1] && former(0)
            || stuck == [true; 2] && forms[0] != forms[1]
        {
            return false;
        }
        if data(0) && data(1) || variable(both[0]) && variable(both[1]) {
            return false;
        }
        !(variable(both[0]) && named(1) || variable(both[1]) && named(0))
            || !faces && {
                self.meter.tick(A_PART);
                let head = |m: &mut Self, it| {
                    let v = m.value_of(it);
                    m.force(v)
                };
                self.within(A_PART, |m| head(m, both[0]) == head(m, both[1])) != Some(false)
            }
    }

    fn value_of(&mut self, it: Side) -> Val {
        match it {
            Text(at, t) => self.eval_in(at, t),
            Value(v) => v,
        }
    }
}

fn variable(it: Side) -> bool {
    matches!(it, Value(v) if v.tag() == Tag::Var || v.tag() == Tag::Dim && v.atom().is_some())
}
