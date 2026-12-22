// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Field (7.5) and Binder (7.6): the two steps that solve a variable, both by 7.9; and the opening
//! of a record's variable where a component of it is the one solved (8.2).
//!
//! Which side is solved is told by a declaration (a bare place, 3.6), by the sides' head forms
//! ("IS the live variable w of Δ", 2.3) and by positions (7.6). Once it is told, every premise's
//! "no" is stuck: no other direction is tried (7.6).
//!
//! **Both are asked at any type, a record type too** (7.0): a variable at a record type is solved whole, by one J. There a
//! premise's "no" that holds at every instance is not stuck, and passes on to Record: [`Said::Apart`].

use std::cmp::Ordering;

use super::{
    InHand, Sides, case_of, open_knowing, put_by_a_rec_node, put_the_witnesses,
    put_the_witnesses_of_what_stays, stuck, what_stays,
};
use crate::depend;
use crate::deriv::{Apart, Frame, Solution, SolvedBy, Step};
use crate::judge::{self, AllStay, Formed, Head, LivesBefore};
use crate::sem::{Asked, Client, Premise, Rule, Segment, Sem, Side, Subject, Typed, Types, V, Var};
use crate::state::{EquationAt, FieldNow, NodeId, Part, Role, State};
use crate::why::{EntryKind, Invariant, Made, Near, StuckAt, Why, WhyEntry};

/// A live variable of Δ, or a component of one: the variable, and a path of projections on it, which
/// is empty for the variable itself (2.3, 8.2).
struct Spot<T: Types> {
    of: T::Var,
    path: Vec<T::Field>,
}

impl<T: Types> Spot<T> {
    /// What a side IS, if its head form is `var` or `comp` (2.3).
    fn of_head(st: &State<T>, head: &Head<T>) -> Option<Spot<T>> {
        let spot = match head {
            Head::Variable(x) => Spot {
                of: *x,
                path: Vec::new(),
            },
            Head::Component { of, path } => Spot {
                of: *of,
                path: path.clone(),
            },
            _ => return None,
        };
        st.position(spot.of).map(|_| spot)
    }

    fn is(&self, other: &Spot<T>) -> bool {
        self.of == other.of && self.path == other.path
    }

    /// Whether its variable is an unsolved field of the case in hand, or a component of one (3.7).
    fn is_of_a_field(&self, st: &State<T>, q: &EquationAt<T>) -> bool {
        case_of(st, q).is_some_and(|case| case.fields.iter().any(|f| f.holds(self.of)))
    }
}

/// What Field or Binder says of the equation in hand.
pub(super) enum Said<T: Types> {
    /// The guard's no, or Field's case 1: the next step is asked.
    No,
    /// w is solved.
    Solved,
    /// At a record type, a premise has said a no that holds at every instance: Record takes the equation, as it then
    /// stands, and no step between is asked (7.5, 7.6).
    Apart(Apart<T>),
}

/// Whether a side with this head form IS an unsolved field of the case in hand, or a component of one (3.7).
pub(super) fn is_a_field_of_the_case<T: Types>(
    st: &State<T>,
    q: &EquationAt<T>,
    head: &Head<T>,
) -> bool {
    Spot::of_head(st, head).is_some_and(|spot| spot.is_of_a_field(st, q))
}

/// Where a stands to b: by "its variable's \[position\], then π in field order" (7.6). The order of a
/// record's fields is read from the head forms of the variable's type, down the path that the two
/// share.
fn order<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    rule: Rule,
    a: &Spot<S::T>,
    b: &Spot<S::T>,
) -> Made<S, Ordering> {
    if a.of != b.of {
        return Ok(st.position(a.of).cmp(&st.position(b.of)));
    }
    let asked = Asked::new(rule, Premise::Guard);
    let bound = st.variable(a.of).expect("a side IS a live variable").bound;
    let (mut value, mut ty) = (bound.value, bound.ty);
    for (fa, fb) in a.path.iter().zip(&b.path) {
        // (A side IS a component of the variable, so down the path each type is a record type.)
        let no_record = |s: &mut S| st.broken(s, Invariant::Telescope, hand.at);
        let Formed::Record { fields, tele, .. } = st.formed(s, ty, asked, hand.at, no_record)?.0
        else {
            return Err(no_record(s).into());
        };
        let place = |f| fields.iter().position(|g| g == f);
        let (Some(at_a), Some(at_b)) = (place(fa), place(fb)) else {
            return Err(st.broken(s, Invariant::Telescope, hand.at).into());
        };
        if fa != fb {
            return Ok(at_a.cmp(&at_b));
        }
        let earlier = at_a;
        let next = (|| {
            let mut values = Vec::new();
            for g in &fields[..earlier] {
                values.push(s.project(value, *g)?);
            }
            Ok((s.project(value, *fa)?, s.tele_type(&tele, &values)?))
        })();
        (value, ty) = st.asked(next, s, asked, &[Typed::a_type(ty)], hand.at)?;
    }
    Ok(a.path.len().cmp(&b.path.len()))
}

// ---------------------------------------------------------------------------------------------
// 7.5
// ---------------------------------------------------------------------------------------------

/// Field's guard (7.5): v's place is bare (3.6), and the field, or the component of a field, that it
/// holds is unsolved or spared. Then v IS that field, or that component; v itself is not read.
fn the_bare_field<T: Types>(st: &State<T>, q: &EquationAt<T>) -> Option<Spot<T>> {
    let case = case_of(st, q)?;
    let held = case.declared.cons[case.con].at_place(q.equation.place.as_ref()?);
    let (position, path) = held.bare()?;
    match case.fields[position].reach(path) {
        (FieldNow::Unsolved(x) | FieldNow::Spared(x), rest) => Some(Spot {
            of: *x,
            path: rest.to_vec(),
        }),
        // Solved; or opened, and then T is a record type, and Record has taken the equation at once (7.2a).
        (FieldNow::Solved | FieldNow::Opened(_), _) => None,
    }
}

/// Field (7.5). A "no" is the guard's, or case 1, which passes to Binder.
pub(super) fn field<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &mut InHand<S>,
    sides: &mut Sides<S::T>,
    steps: &mut Vec<Step<S::T>>,
) -> Made<S, Said<S::T>> {
    const RULE: Rule = Rule::Field;
    let Some(f) = the_bare_field(st, &hand.q) else {
        return Ok(Said::No);
    };
    // Case 1: u IS a live variable of Δ, a field of this case or not, or a component of one, and it
    // stands after f.
    let u = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    let u = Spot::of_head(st, &u);
    if let Some(u) = &u
        && order(s, st, hand, RULE, u, &f)? == Ordering::Greater
    {
        return Ok(Said::No);
    }
    // For a refusal's words: u IS f itself, which is deletion (7.10); nothing is to be moved (18.3).
    let near = u.is_some_and(|u| u.is(&f)).then_some(Near::TheSidesAreOne);
    // Case 2: f ≔ u. In the own case of a node with a reach Σ° is left out, always (6.3 (a)).
    let solving = Solving {
        by: SolvedBy::Field,
        side: Side::Target,
        spot: f,
        copies_of: Some(hand.q.equation.put_by),
        near,
    };
    solve(s, st, hand, steps, solving)
}

// ---------------------------------------------------------------------------------------------
// 7.6
// ---------------------------------------------------------------------------------------------

/// Binder (7.6). A "no" is the guard's.
pub(super) fn binder<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &mut InHand<S>,
    sides: &mut Sides<S::T>,
    steps: &mut Vec<Step<S::T>>,
) -> Made<S, Said<S::T>> {
    const RULE: Rule = Rule::Binder;
    let v = sides.head(s, st, hand, Side::Target, RULE)?;
    let u = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    let (v, u) = (Spot::of_head(st, &v), Spot::of_head(st, &u));
    // For a refusal's words: the two sides are one variable, or one component of one (18.3).
    let near = match (&v, &u) {
        (Some(v), Some(u)) if v.is(u) => Some(Near::TheSidesAreOne),
        _ => None,
    };
    // A candidate is a side that IS a live variable that is no unsolved field of this case, or a
    // component of such a one; and the scrutinee's side, if it IS an unsolved field of this case, or
    // a component of one. A field on the target's side is never a candidate.
    let v = v.filter(|v| !v.is_of_a_field(st, &hand.q));
    let (side, spot) = match (v, u) {
        (None, None) => return Ok(Said::No),
        (Some(v), None) => (Side::Target, v),
        (None, Some(u)) => (Side::Scrutinee, u),
        // If both are, w is the later. Where the two are one, premise 4 says no whichever is taken; on
        // the target's side nothing is left out, so no premise on a block comes before it.
        (Some(v), Some(u)) => match order(s, st, hand, RULE, &v, &u)? {
            Ordering::Less => (Side::Scrutinee, u),
            _ => (Side::Target, v),
        },
    };
    // 6.3 (b): at an equation that a `rec` node has put, or a part of one, where w is that node's
    // index variable ȳₖ, or a component of it, the node's own Σ° is left out as well.
    let node = hand.q.equation.put_by;
    let is_its_index = matches!(
        st.variable(spot.of).map(|w| &w.role),
        Some(Role::Index { node: of, .. }) if *of == node
    );
    let solving = Solving {
        by: SolvedBy::Binder,
        side,
        spot,
        copies_of: (is_its_index && put_by_a_rec_node(st, &hand.q)).then_some(node),
        near,
    };
    solve(s, st, hand, steps, solving)
}

// ---------------------------------------------------------------------------------------------
// The premises of both, in 7.5's and 7.6's order; 8.2; 7.9
// ---------------------------------------------------------------------------------------------

/// What Field or Binder has said of who is solved.
struct Solving<T: Types> {
    by: SolvedBy,
    /// The side on which w stands.
    side: Side,
    /// w, or the component that will be w once its variable is opened.
    spot: Spot<T>,
    /// The node whose own copies Σ° this step leaves out (6.3), if it leaves any.
    copies_of: Option<NodeId>,
    /// For the refusal at the premise on the other side.
    near: Option<Near>,
}

/// Solves w for Field or Binder: the wall (14.4 (b)); where w is a component, the opening of its
/// variable p along π (8.2); the premises of 7.5 and 7.6, in their order; and the solution (7.9). A
/// premise's "no" is stuck, but for one that passes on to Record ([`at_a_no`]). It never says [`Said::No`].
fn solve<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &mut InHand<S>,
    steps: &mut Vec<Step<S::T>>,
    solving: Solving<S::T>,
) -> Made<S, Said<S::T>> {
    let Solving {
        by,
        side,
        spot,
        copies_of,
        near,
    } = solving;
    let rule = match by {
        SolvedBy::Field => Rule::Field,
        SolvedBy::Binder => Rule::Binder,
    };
    let carrying = Asked::new(rule, Premise::Carrying);
    let mut w = spot.of;
    if !spot.path.is_empty() {
        hand.opening = Some(spot.path.clone());
    }
    let asks = Asks { rule, side };
    // The wall (14.4 (b)); for a component it is asked of its variable p (8.2, 1).
    the_wall(s, st, hand, w)?;
    if !spot.path.is_empty() {
        // 8.2, 1: for Binder alone, premises 1 and 2 of 7.6, with ρ from p on.
        if by == SolvedBy::Binder {
            let left = depend::left_out(st, &hand.q.equation, side, w, None);
            let from = st.copy_from(w, Some(hand.var()), &left);
            what_stays(s, st, hand, w, rule, &from, Some(w))?;
            if let Err(no) = what_is_left_out(s, st, hand, rule, w, &left)? {
                return at_a_no(s, st, hand, &asks, w, no);
            }
        }
        // 8.2, 2: p is opened where it stands; if π is longer, the component just born is opened in
        // turn; nothing off the path is opened. The opening's own Ξ is all that stands after p, so
        // its own premise on what stays (8.1; 15.2's table) is asked under the copy of all of that.
        for f in &spot.path {
            let from = st.copy_from(w, None, &[]);
            let stays = what_stays(s, st, hand, w, rule, &from, Some(w))?;
            let level = hand.goal_level(s, st, rule)?;
            let slots = false;
            let opening = open_knowing(s, st, w, stays, slots, carrying, hand.at, level)?;
            let parts = opening.parts();
            let Some(k) = parts.fields.iter().position(|g| g == f) else {
                return Err(st.broken(s, Invariant::Telescope, hand.at).into());
            };
            w = parts.components[k].var;
            steps.push(Step::Opening(opening));
        }
        // The opening has bound q again, and has put ⟨c̄⟩ for p in its sides.
        hand.q = st
            .equation_in_hand()
            .expect("the opening takes no equation out");
    }

    // 8.2, 3: what follows is asked at the new telescope, of the variable c_π.
    let q = hand.var();
    let a = hand.side(side.other());
    let copies = copies_of.map_or_else(Vec::new, |node| st.copies_of(node));
    let mut left = depend::left_out(st, &hand.q.equation, side, w, copies_of);
    let mut before = match before_the_other_side(s, st, hand, by, w, &left)? {
        Ok(before) => before,
        Err(no) => return at_a_no(s, st, hand, &asks, w, no),
    };
    let asked = Asked::new(rule, Premise::OtherSide);
    let answer = if !copies.is_empty() {
        let from = before.stays.from();
        depend::lives_before_but_for(s, st, a, w, asked, from, &copies, hand.at)
    } else {
        // The premise on the other side, asked first as a guard asks: where no Σ° is left out its "no" is not yet the step's.
        let holds = judge::holds_before(s, a, w, &before.stays);
        match st.asked(holds, s, asked, &[a], hand.at)? {
            Some(yes) => Ok(Ok(yes)),
            None => {
                // At a record type: **a "no" that passes on,** to Record.
                let not_before = (Subject::Value(a), before.stays.from());
                if let Some(apart) = passes_on(s, st, hand, &asks, w, not_before)? {
                    return Ok(Said::Apart(apart));
                }
                // 7.6, 4 (and 7.5's last premise): **a "no" that passes on,** to the same step with D left out as well: what
                // the other side hangs on at every instance (6.3). 2.10 allows it, since the later form's premises exclude the
                // earlier at every σ: D is not empty, so by Lemma H a does not live before w at any σ. Where D is empty the no
                // stands.
                let hangs_on =
                    what_the_other_side_hangs_on(s, st, hand, rule, w, a, &left, &before)?;
                if !hangs_on.is_empty() {
                    // **The one place where questions are asked twice at one state** (2.10): what stays, what is left out
                    // and T have said yes under the wider copy, and are asked again under the narrower, because a yes is a
                    // token that carries its copy, and 7.9's record and the witnesses take what they need out of the tokens. No
                    // answer of the first round is read again, and none of them can turn: a yes under a wider copy gives one
                    // under a narrower (6.3). What is new is 6.3's premise on the members of D.
                    left.extend(hangs_on);
                    left.sort_by_key(|x| st.position(*x));
                    before = match before_the_other_side(s, st, hand, by, w, &left)? {
                        Ok(before) => before,
                        Err(no) => return at_a_no(s, st, hand, &asks, w, no),
                    };
                }
                // With D: a lives before w with D left out. With none: the guard's question once more, as a premise, whose
                // no carries the refusal's words (19.4); it is one question, so the answer is the same.
                judge::lives_before(s, a, w, asked, &before.stays)
            }
        }
    };
    let other_yes = match st.asked(answer, s, asked, &[a], hand.at)? {
        Ok(yes) => yes,
        Err(no) => {
            let not_before = Box::new(no.told(st));
            let at = match by {
                SolvedBy::Field => StuckAt::Field { not_before, near },
                SolvedBy::Binder => StuckAt::BinderCrossing { not_before, near },
            };
            return Err(stuck(s, st, hand, Some(w), at));
        }
    };
    let BeforeTheOtherSide {
        stays,
        left_yeses,
        ty_yes,
    } = before;
    let ty = hand.q.equation.ty;
    let goal_level = hand.goal_level(s, st, rule)?;

    // 7.9. Every premise has said yes; the witnesses decide nothing (17.2).
    // In a statement w's place means a as it stands, even if a spells w (13.4, 5 and 8).
    let other = if st.nothing_leaves() {
        judge::as_it_stands(st, other_yes)
    } else {
        let asked = Asked::new(rule, Premise::Witness);
        let answer = judge::witness(s, other_yes, Client::Solution);
        match st.asked(answer, s, asked, &[a], hand.at)? {
            Ok(witnessed) => witnessed,
            Err(fault) => return Err(st.refused(s, Why::Internal(fault), hand.at).into()),
        }
    };
    put_the_witnesses_of_what_stays(s, st, hand.at, &stays, rule)?;
    let left_witnessed =
        put_the_witnesses(s, st, hand.at, &left, &left_yeses, Client::LeftOut, rule)?;

    // (for a later refusal's advice alone)
    if hand.at_a_record {
        hand.solved_whole.push(st.told_of(w));
    }
    // Ξ is 7.0's, with q left out: the J binds q by itself.
    let position = st.position(w).expect("w is live (3.4)");
    if let Some(at) = st.label.plain.iter().position(|x| *x == w) {
        // What the step would leave out if no recursion had bound an argument again: the block, and for D what the other side spells of all that would stand after w.
        let mut ahead = Vec::from_iter(left.iter().filter(|x| !copies.contains(x)).copied());
        if side == Side::Scrutinee {
            ahead.extend(st.block(&hand.q.equation, Some(w)));
        }
        let moved = |x: &&Var<S>| {
            let before = st.position(**x).is_some_and(|it| it < position);
            (before || copies.contains(x)) && !ahead.contains(x) && st.variable(**x).is_some()
        };
        let among = Vec::from_iter(st.label.plain[at..].iter().filter(moved).copied());
        if st.label.reached {
            ahead.extend(depend::spelled_among(s, st, a.value, among));
        }
        st.leaves_before(w, &ahead);
    }
    let mut not_in_xi = left;
    not_in_xi.push(q);
    let xi = st.movable_after(position, &not_in_xi);
    let goal = st.goal;
    let refl = s.refl_at(ty, other.witness());
    let puts = vec![(w, other.witness()), (q, refl)];
    let again = st.bind_again(s, puts, &[w, q], &xi, carrying);
    let again = st.asked(again, s, carrying, &[], hand.at)?;
    let frame = Frame {
        xi: again.old,
        goal,
        goal_level,
    };
    steps.push(Step::Solution(Solution::new(
        by,
        hand.q.clone(),
        side,
        stays,
        left_witnessed,
        ty_yes,
        other,
        frame,
        again.new,
    )));
    Ok(Said::Solved)
}

/// Who asks a premise: what [`at_a_no`] wants to know of the step.
struct Asks {
    rule: Rule,
    /// w's side.
    side: Side,
}

/// A premise's "no": the refusal that it makes if it is stuck, and what it was asked of.
struct SaidNo<T: Types> {
    at: StuckAt<T>,
    /// What does not live before w, and the copy under which that was asked.
    not_before: (Subject<T::V>, Segment<T>),
}

/// A premise has said no: it passes on to Record ([`passes_on`]), or is stuck.
fn at_a_no<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    asks: &Asks,
    w: Var<S>,
    no: SaidNo<S::T>,
) -> Made<S, Said<S::T>> {
    let (x, copied) = &no.not_before;
    match passes_on(s, st, hand, asks, w, (*x, copied))? {
        Some(apart) => Ok(Said::Apart(apart)),
        None => Err(stuck(s, st, hand, Some(w), no.at)),
    }
}

/// 7.5 and 7.6 **at a record type:** the no of a premise "x lives before w" passes on to Record if **x hangs past w**
/// ([`depend::hangs_past`]), so that it is a no at every instance, and **the other side is shut** (2.3e). None: it stands, and is
/// stuck. x is the type of an entry that is left out, or the other side. The premises after it are not asked; an opening that
/// 8.2 has made by now stays.
///
/// Stuck as at any type, and not asked here:
/// - **the wall.** σ keeps it, but a face does not: in the case of `loop i` the cube stands between, and in its neighbor's,
///   `base`, there is none; so the one would go by Record and the other by one J, and the face would not be met (14.4).
/// - **what stays** (15.2): it stands at a pretype (3.4), where R stops. **"But for Σ°"** (6.3): R does not explain its no.
/// - **T lives before w:** T converts with the type of w, which does.
///
/// 2.10 allows it, since at every σ the same step passes on at the same premise. The premises before said yes, and a yes is
/// kept. This one says no at σ: what x hangs on is copied (Lemma H, with its rider for parts). And w stays the variable in
/// question: the other side is shut, so at σ it is no second candidate, and no variable after a field (Lemma S). The instances
/// at which a part's type gets one element are 1.4's.
fn passes_on<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    asks: &Asks,
    w: Var<S>,
    (x, copied): (Subject<V<S>>, &Segment<S::T>),
) -> Made<S, Option<Apart<S::T>>> {
    if !hand.at_a_record {
        return Ok(None);
    }
    let asked = Asked::new(asks.rule, Premise::OtherSide);
    let a = hand.side(asks.side.other());
    let hangs = depend::hangs_past(s, st, x, w, hand.var(), copied);
    let Some(hangs) = st.asked(hangs, s, asked, &[a], hand.at)? else {
        return Ok(None);
    };
    let shut = depend::shut(s, st, a);
    Ok(match st.asked(shut, s, asked, &[a], hand.at)? {
        Ok(shut) => Some(Apart::PassedOn { hangs, shut }),
        Err(_) => None,
    })
}

/// The yeses of the premises that come before the one on the other side, all under one copy.
struct BeforeTheOtherSide<T: Types> {
    stays: AllStay<T>,
    left_yeses: Vec<LivesBefore<T>>,
    ty_yes: LivesBefore<T>,
}

/// 7.5's and 7.6's premises between the wall and the other side, in their order, under the copy that leaves `left` out: what
/// stays (15.2); what is left out (6.3), whose "no" comes back; T lives before w. The others' "no" is stuck.
fn before_the_other_side<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    by: SolvedBy,
    w: Var<S>,
    left: &[Var<S>],
) -> Made<S, Result<BeforeTheOtherSide<S::T>, SaidNo<S::T>>> {
    let rule = match by {
        SolvedBy::Field => Rule::Field,
        SolvedBy::Binder => Rule::Binder,
    };
    let from = st.copy_from(w, Some(hand.var()), left);
    let stays = what_stays(s, st, hand, w, rule, &from, Some(w))?;
    let left_yeses = match what_is_left_out(s, st, hand, rule, w, left)? {
        Ok(yeses) => yeses,
        Err(no) => return Ok(Err(no)),
    };

    let ty = hand.q.equation.ty;
    let asked = Asked::new(rule, Premise::Type);
    let answer = judge::type_lives_before(s, ty, w, asked, &stays);
    let ty_yes = match st.asked(answer, s, asked, &[Typed::a_type(ty)], hand.at)? {
        Ok(yes) => yes,
        Err(no) => {
            let not_before = Box::new(no.told(st));
            let at = match by {
                SolvedBy::Field => StuckAt::Field {
                    not_before,
                    near: None,
                },
                SolvedBy::Binder => StuckAt::BinderType { not_before },
            };
            return Err(stuck(s, st, hand, Some(w), at));
        }
    };
    Ok(Ok(BeforeTheOtherSide {
        stays,
        left_yeses,
        ty_yes,
    }))
}

/// D (6.3), where the premise on the other side has said no and no Σ° is left out. **It is read only where T, the
/// equation's type, has no η at any instance** (2.3d): at a Π type a crossing stays refused, and at a record type one that does
/// not pass on to Record. Empty: the no stands.
fn what_the_other_side_hangs_on<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    rule: Rule,
    w: Var<S>,
    a: Typed<V<S>>,
    left: &[Var<S>],
    before: &BeforeTheOtherSide<S::T>,
) -> Made<S, Vec<Var<S>>> {
    let asked = Asked::new(rule, Premise::OtherSide);
    let ty = hand.q.equation.ty;
    let no_eta = judge::no_eta(s, ty);
    let Some(no_eta) = st.asked(no_eta, s, asked, &[Typed::a_type(ty)], hand.at)? else {
        return Ok(Vec::new());
    };
    let hangs_on = depend::hung_on(s, st, a.value, &no_eta, w, hand.var(), left, &before.stays);
    Ok(st.asked(hangs_on, s, asked, &[a], hand.at)?)
}

/// The wall (14.4 (b)): no cube with a face stands between the equation in hand and the variable that
/// the step solves or opens. It is a matter of positions.
fn the_wall<S: Sem>(s: &mut S, st: &State<S::T>, hand: &InHand<S>, w: Var<S>) -> Made<S, ()> {
    // In a statement it is not asked: Λ has no cube with a face, and the tree has asked it (13.4, 7).
    if st.nothing_leaves() {
        return Ok(());
    }
    let (Some(at_w), Some(at_q)) = (st.position(w), st.position(hand.var())) else {
        unreachable!("w and q are live (3.4)")
    };
    let Some(cube) = st.wall_between(at_w, at_q) else {
        return Ok(());
    };
    // The cube of the very case in which the equation was put: the split that put q made it, and no order of the
    // arguments takes it from between them.
    let own = st.case.as_ref().is_some_and(|case| {
        case.node == hand.q.equation.put_by && !case.cubes_before.contains(&cube.dims[0].0)
    });
    // 14.4's remedies: to declare the split argument before the cube's, or w's after it.
    let in_hand = (st.node(hand.q.equation.put_by).telescope.iter())
        .find(|present| present.part == Part::InHand);
    let split = match in_hand {
        Some(present) => {
            let held = present.held.read(s, &st.label.trail);
            let (_, ty) = st.carried(held, s, hand.at)?;
            Some(WhyEntry {
                var: present.was,
                slot: None,
                ty,
                kind: EntryKind::Variable,
            })
        }
        None => None,
    };
    let variable = st.told_of(w);
    let at = StuckAt::CrossesACube {
        variable,
        cube: cube.origin,
        to_move: match own {
            true => Vec::new(),
            false => split.into_iter().chain([variable]).collect(),
        },
    };
    Err(stuck(s, st, hand, Some(w), at))
}

/// 6.3's premise on what is left out.
fn what_is_left_out<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    rule: Rule,
    w: Var<S>,
    left: &[Var<S>],
) -> Made<S, Result<Vec<LivesBefore<S::T>>, SaidNo<S::T>>> {
    let asked = Asked::new(rule, Premise::LeftOut);
    let answer = depend::types_live_before(s, st, w, hand.var(), left, asked);
    Ok(match st.asked(answer, s, asked, &[], hand.at)? {
        Ok(yeses) => Ok(yeses),
        Err((x, no)) => {
            // (the copy under which x's type was asked leaves out the earlier ones alone)
            let earlier = left.iter().position(|y| *y == x).expect("x is left out");
            let copied = st.copy_from(w, Some(hand.var()), &left[..earlier]);
            let ty = st.variable(x).expect("what is left out is a variable");
            Err(SaidNo {
                at: StuckAt::LeftOut {
                    entry: st.told_of(x),
                    not_before: Box::new(no.told(st)),
                },
                not_before: (Subject::Type(ty.bound.ty), copied),
            })
        }
    })
}
