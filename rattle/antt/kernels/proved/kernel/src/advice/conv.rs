// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The strategy of conversion, after antt-judge's conv.rs. Two calls of one definition are first compared by their arguments (an
//! attempt, whose no is never the answer); else the later definition is unfolded.
use super::*;
use crate::eval::principal_at;
use store::{Memo, word};

/// Attempts on a path beneath one that failed.
const TRIES: u8 = 64;
/// Inside an attempt, two calls whose arguments are refused within so many judgments are unfolded where they stand.
const AT_ONCE: u64 = 64;
/// The work after which an attempt first gives the unfoldings a turn.
const ATTEMPT: u64 = 1 << 18;
/// The work after which the type of two neutrals is first asked whether it has one element.
const GLANCE: u64 = 1 << 12;
/// The work that a first trial of head forms may take.
const TRIAL: u64 = 1 << 14;
/// After so many attempts that failed, or layers unfolded side by side, head forms are tried: of closed sides, and of open ones.
const SIDE_BY_SIDE: [[u8; 2]; 2] = [[2, 4], [16, 16]];
/// The work after which congruence on stuck sides counts as dear.
const WARY: u64 = 1 << 15;
/// After so many last fields in a row, a chain of constructors is gone down in a loop.
const LONG: u16 = 1 << 10;
/// The loop hands one pair in so many to the other moves and the memo, and only that one takes room on the stack.
const STRIDE: u16 = 1 << 8;

/// What a judgment hands to its premises.
#[derive(Clone, Copy)]
struct Way {
    tries: u8,
    /// the same for two recursions on constructors
    calls: u8,
    /// inside an attempt; one in which two calls that are refused are unfolded where they stand
    flex: bool,
    exact: bool,
}

const PLAIN: Way = Way {
    tries: TRIES,
    calls: TRIES,
    flex: false,
    exact: false,
};

/// What it hands to its own sides, computed.
#[derive(Clone, Copy, Default)]
struct Chain {
    /// how often they were unfolded side by side, and from when on their head forms are tried again
    layers: u32,
    wait: u32,
    began: u64,
    /// the work at which the type is next looked at
    look: u64,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Phase {
    Last,
    Before,
    Stuck,
    Unit,
    Attempt,
    Glance,
    Heads,
    Steps,
    Forced,
    Moved,
}

#[derive(Clone, Copy)]
struct Goal {
    phase: Phase,
    way: Way,
    below: Way,
    chain: Chain,
    waits: [bool; 2],
    alike: bool,
    glanced: bool,
    how: [u8; 2],
    /// the attempt has been made again in vain; it spent its allowance so many times
    resumed: bool,
    rounds: u8,
    /// how many last fields in a row lead here, and whether the premise in hand is one more
    links: u16,
    last: bool,
    /// the definition at which a descent stops
    floor: u32,
    key: u64,
    work: u64,
    judged: u64,
    /// the trial that it stands in, and the one that its unfoldings stand in
    until: u64,
    aside: u64,
}

const BASE: Goal = Goal {
    phase: Phase::Last,
    way: PLAIN,
    below: PLAIN,
    chain: Chain {
        layers: 0,
        wait: 0,
        began: 0,
        look: 0,
    },
    waits: [false; 2],
    alike: false,
    glanced: false,
    how: [BY_NOTHING; 2],
    resumed: false,
    rounds: 0,
    links: 0,
    last: false,
    floor: 0,
    key: 0,
    work: 0,
    judged: 0,
    until: 0,
    aside: 0,
};

#[derive(Default)]
pub struct State {
    goals: Vec<Goal>,
    judged: u64,
    /// how many more nodes twins.rs may look at
    patience: u32,
    /// see `looks_first`
    wary: bool,
    /// in this attempt a pair was refused that was not unfolded; the work before which that is not acted on again
    soft: bool,
    rest: u64,
    /// the work before which no trial of head forms begins, and the least that the next may take
    trials: (u64, u64),
    /// hashes of what was refused, with `task` if for good and else with `epoch`
    noes: Jotter<u64>,
    /// fields that were met applied: the application, or 0 once they have been tried as functions
    met: std::collections::HashMap<u64, u64>,
    task: u64,
    epoch: u64,
}

impl State {
    pub fn begin_task(&mut self) {
        self.goals.clear();
        self.goals.shrink_to(1 << 10);
        if !self.met.is_empty() {
            self.met = Default::default();
        }
        self.noes.clear();
        (self.soft, self.rest, self.trials) = (false, 0, (0, 0));
        (self.task, self.wary) = (self.epoch + 1, false);
        self.epoch += 2;
    }

    #[inline(always)]
    fn top(&mut self) -> &mut Goal {
        self.goals.last_mut().expect("a goal")
    }

    #[inline(always)]
    fn recall(&mut self, key: u64, flex: bool) -> bool {
        let Some(when) = self.noes.get(key) else {
            return false;
        };
        let tried = flex && when == self.epoch;
        self.soft |= tried;
        tried || when == self.task
    }

    fn refuse(&mut self, key: u64, flex: bool) {
        self.noes
            .replace(key, if flex { self.epoch } else { self.task });
    }
}

#[inline(always)]
fn hash(words: [u64; 4]) -> u64 {
    words.iter().fold(0, |h, w| {
        let p = u128::from(h ^ w) * 0x9E37_79B9_7F4A_7C15;
        p as u64 ^ (p >> 64) as u64
    })
}

#[inline(always)]
pub fn is_neutral(v: T) -> bool {
    matches!(
        former(v),
        FVAR | APP | CASES | PROJ | OUTS | EAPP | COE | HCOM | VPROJ | CAP | LCOE | TCOE | DEF
            ..=ELIM
    )
}

#[inline(always)]
fn expands(v: T) -> bool {
    matches!(former(v), LAM | LAMP | ELAM | REC | TUPLE | INS | VIN | BOX)
}

#[inline(always)]
fn is_data(v: T) -> bool {
    matches!(tag(v), CON | NAT | BIG | CHAR | STR)
}

/// Of two kids that have not been opened.
fn may_need_type(a: T, b: T, depth: u8) -> bool {
    let spared = |v| match former(v) {
        APP => matches!(tag(kid(text(v), 0)), FVAR | DEF..=DATA),
        k => matches!(k, FVAR | NAT | BIG | CHAR | STR | PI | UNIV..=DATA),
    };
    !same(a, b) && !spared(a) && !spared(b) && fields_need_type(a, b, depth)
}

fn fields_need_type(a: T, b: T, depth: u8) -> bool {
    let fields = depth > 0 && matches!(tag(a), CON | REC) && tag(a) == tag(b);
    !fields
        || len(a) == len(b)
            && (usize::from(tag(a) == REC)..len(a))
                .any(|k| may_need_type(kid(a, k), kid(b, k), depth - 1))
}

/// Neither side tells its type, and a rule may ask for it.
#[inline(always)]
pub fn needs_type(a: T, b: T) -> bool {
    keeps_type(a, a, b) && !same(a, b) && fields_need_type(a, b, 2)
}

#[inline(always)]
pub fn keeps_type(ty: T, a: T, b: T) -> bool {
    let silent = |v| expands(v) || matches!(tag(v), CON | CON1 | UNCON | ELIM1);
    !is_none(ty) && silent(a) && silent(b)
}

/// The CASES takes apart an empty type, so any two of its scrutinees are equal by η.
#[inline(always)]
fn takes_nothing(g: &G, cases: T) -> bool {
    let d = crate::globals::find(g, DATA, aux(kid(text(cases), 0)) / PAIR);
    crate::decl::nc(d) == 0 && crate::decl::is_plain(d)
}

/// Two scrutinees.
#[inline(always)]
pub fn by_spines(g: &G, cases: T, a: T, b: T) -> bool {
    !same(a, b) && is_neutral(a) && is_neutral(b) && !takes_nothing(g, cases)
}

/// What an elimination stands on. A constant with its arguments is none.
#[inline(always)]
fn below(g: &G, v: T) -> Option<T> {
    if !matches!(tag(v), APP | PROJ | OUTS | EAPP | VPROJ | CAP)
        || tag(v) == APP && matches!(tag(kid(v, 0)), DEF..=ELIM)
    {
        return None;
    }
    let at = principal_at(g, v);
    (at < len(v)).then(|| kid(v, at))
}

pub fn is_frame(g: &G, v: T) -> bool {
    below(g, v).is_some()
}

/// One head under the same kinds of frame. The head may be what an eliminator is about to take apart.
fn alike(ad: &mut Advice, g: &G, mut a: T, mut b: T) -> bool {
    while !same(a, b) {
        if !is_neutral(a) || !is_neutral(b) {
            return !is_neutral(a) && !is_neutral(b);
        }
        if former(a) == CASES && former(b) == CASES {
            return aux(kid(text(a), 0)) == aux(kid(text(b), 0));
        }
        if tag(a) != tag(b) || aux(a) != aux(b) && tag(a) != EAPP || len(a) != len(b) {
            return false;
        }
        ad.spent += 1;
        (a, b) = match (below(g, a), below(g, b)) {
            (Some(x), Some(y)) if tag(a) != APP => (x, y),
            (Some(x), Some(y)) if former(kid(a, 0)) == former(kid(b, 0)) => {
                if former(kid(a, 0)) == CASES {
                    let like = alike(ad, g, kid(a, 0), kid(b, 0));
                    if !like || takes_nothing(g, kid(a, 0)) {
                        return like;
                    }
                }
                (x, y)
            }
            (None, None) if tag(a) == APP => (kid(a, 0), kid(b, 0)),
            (None, None) => return tag(a) != FVAR,
            _ => return false,
        };
    }
    true
}

/// What the frames stand on, and whether an eliminator or a projection is among them.
fn under_frames(ad: &mut Advice, g: &G, mut v: T) -> (T, bool) {
    let mut elim = false;
    while let Some(on) = below(g, v) {
        ad.spent += 1;
        elim |= tag(v) == PROJ || tag(v) == APP && former(kid(v, 0)) == CASES;
        v = on;
    }
    (v, elim)
}

fn recurs(ad: &mut Advice, g: &G, v: T) -> bool {
    !is_neutral(under_frames(ad, g, v).0)
}

#[inline(always)]
fn callee(v: T) -> Option<u64> {
    let f = crate::data::head(v);
    (tag(f) == DEF).then(|| aux(f))
}

/// An operation comes last, since it forces its arguments.
fn ranks_above(ad: &mut Advice, g: &G, d: u64, e: u64) -> bool {
    let mut rank = |id| {
        (
            is_none(crate::globals::find(g, APP, id)),
            door::rank(ad, id),
        )
    };
    d != e && rank(d) > rank(e)
}

#[inline(always)]
pub fn may_be_twins(ad: &mut Advice, a: T) -> bool {
    ad.conv.patience = 256;
    former(a) >= BINDERS
}

#[inline(always)]
pub fn tired(ad: &mut Advice) -> bool {
    ad.conv.patience -= 1;
    ad.spent += u64::from(ad.conv.patience % 4 == 0);
    ad.conv.patience == 0
}

pub fn enter(ad: &mut Advice) {
    ad.conv.goals.push(BASE);
}

pub fn leave(ad: &mut Advice) {
    ad.conv.goals.pop();
    if ad.conv.goals.is_empty() {
        (ad.conv.trials, ad.conv.wary) = ((0, 0), false);
    }
}

pub fn apart(ad: &mut Advice, cx: T, a: T, b: T) -> bool {
    let flex = ad.conv.top().below.flex;
    tick(ad, 1) || ad.conv.recall(hash([word(a), word(b), word(cx), 1]), flex)
}

pub fn found_apart(ad: &mut Advice, cx: T, a: T, b: T) {
    let flex = ad.conv.top().below.flex;
    if !cut(ad) {
        ad.conv.refuse(hash([word(a), word(b), word(cx), 1]), flex);
    }
}

/// Whether to compare the heads of the application as functions; `compared` follows.
pub fn met_again(ad: &mut Advice, whole: T, a: T, b: T) -> bool {
    if tag(a) != PROJ || tag(b) != PROJ || !ad.conv.top().below.flex || cut(ad) {
        return false;
    }
    let first = ad
        .conv
        .met
        .entry(hash([word(a), word(b), 0, 0]))
        .or_insert(word(whole));
    if *first == word(whole) || std::mem::take(first) == 0 {
        return false;
    }
    let until = begin_trial(ad, ATTEMPT / 4);
    ad.conv.goals.push(Goal {
        until,
        resumed: ad.conv.soft,
        ..BASE
    });
    true
}

pub fn compared(ad: &mut Advice) {
    let it = ad.conv.goals.pop().expect("a goal");
    (ad.until, ad.conv.soft) = (it.until, it.resumed);
}

/// The first move. `p`, `q`: the sides wait.
#[inline(never)]
pub fn begin(
    ad: &mut Advice,
    memo: &Memo,
    g: &G,
    cx: T,
    ty: T,
    a: T,
    b: T,
    p: bool,
    q: bool,
) -> u8 {
    let (work, until) = (ad.spent, ad.until);
    let above = ad.conv.top();
    let chain = if above.phase == Phase::Moved {
        above.chain
    } else {
        Chain {
            layers: 0,
            wait: 0,
            began: work,
            look: work + GLANCE,
        }
    };
    let links = if above.last || above.phase == Phase::Moved {
        LONG.min(above.links + u16::from(above.last))
    } else {
        0
    };
    let (way, key) = (above.below, hash([word(a), word(b), word(cx), word(ty)]));
    ad.conv.judged += 1;
    let mut it = Goal {
        way,
        below: way,
        chain,
        links,
        waits: [p, q],
        key,
        work,
        judged: ad.conv.judged,
        until,
        aside: until,
        ..BASE
    };
    let what = first(ad, &mut it, memo, g, cx, a, b);
    if ad.conv.goals.len() == 1 << 13 {
        // (doubling would leave as much again behind)
        _ = ad.conv.goals.try_reserve(1 << 20);
    }
    ad.conv.goals.push(it);
    what
}

#[inline(always)]
fn first(ad: &mut Advice, it: &mut Goal, memo: &Memo, g: &G, cx: T, a: T, b: T) -> u8 {
    if tick(ad, 2) || ad.conv.recall(it.key, it.way.flex) {
        return MOVE_NONE;
    }
    if it.waits == [false; 2] {
        return at_rest(ad, it, g, a, b);
    }
    if ad.conv.wary && it.way.flex && looks_first(ad, it, a, b) {
        return MOVE_UNIT;
    }
    let known = |v, waits| {
        if waits {
            store::cell(memo, MEMO_WHNF, crate::cof::narrow(cx, marks(v)), v)
        } else {
            v
        }
    };
    let form = known(a, it.waits[0]);
    if !is_none(form) && same(form, known(b, it.waits[1])) {
        return compute(ad, it, Phase::Forced, [BY_WHNF; 2], u64::MAX);
    }
    waiting(ad, it, g, a, b)
}

#[inline(always)]
fn waiting(ad: &mut Advice, it: &mut Goal, g: &G, a: T, b: T) -> u8 {
    it.alike = is_neutral(a) && is_neutral(b) && alike(ad, g, a, b);
    if it.alike && may_attempt(ad, it.way, g, a) {
        return attempt(ad, it, false);
    }
    unfold(ad, it, g, a, b)
}

#[inline(always)]
fn may_attempt(ad: &mut Advice, way: Way, g: &G, a: T) -> bool {
    let Way {
        tries, calls, flex, ..
    } = way;
    flex || tag(crate::data::head(a)) == PROJ
        || tries.min(calls) > 0
        || (if recurs(ad, g, a) { calls } else { tries }) > 0
}

/// The next premise is kid `k` of `a`.
#[inline(always)]
pub fn at_kid(ad: &mut Advice, a: T, k: usize) {
    if tag(a) == CON {
        ad.conv.top().last = k + 1 == len(a);
    }
}

/// Two constructors, of which at most one is a literal.
fn are_links(a: T, b: T) -> bool {
    is_data(a) && is_data(b) && (tag(a) == CON || tag(b) == CON)
}

/// Whether `eq_opened` remembers a yes or a no for the pair. The loop asks at each link, since chains that share a tail reach it at
/// different points of their strides.
fn answered(ad: &mut Advice, memo: &Memo, flex: bool, cx: T, ty: T, a: T, b: T) -> bool {
    let ty = if keeps_type(ty, a, b) { ty } else { none() };
    let cx = crate::cof::narrow(cx, marks(ty) | marks(a) | marks(b));
    !is_none(store::get(memo, MEMO_EQUAL, cx, a, b, ty))
        || ad
            .conv
            .recall(hash([word(a), word(b), word(cx), word(ty)]), flex)
}

/// Whether the loop tries the head forms of two last fields; if so, `end_link` follows.
pub fn begin_link(ad: &mut Advice, memo: &Memo, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    let it = ad.conv.top();
    (it.links, it.last) = (it.links + 1, true);
    let (way, due) = (it.below, it.links >= LONG + STRIDE);
    if due || same(a, b) || tick(ad, 2) || answered(ad, memo, way.flex, cx, ty, a, b) {
        return false;
    }
    if is_neutral(a) && is_neutral(b) && may_attempt(ad, way, g, a) && alike(ad, g, a, b) {
        return false;
    }
    begin_trial(ad, TRIAL);
    true
}

/// Whether it goes on with them.
pub fn end_link(ad: &mut Advice, a: T, b: T) -> bool {
    let outer = ad.conv.top().aside;
    end_trial(ad, outer) && !same(a, b) && are_links(a, b)
}

/// How far `native::equal` reads two long literals.
#[cold]
fn common_start(a: T, b: T) -> u64 {
    let items = |v: T| {
        (if tag(v) == STR { aux(v) as usize } else { 0 }..len(kid(v, 0)))
            .map(move |k| aux(kid(kid(v, 0), k)))
    };
    items(a).zip(items(b)).take_while(|(x, y)| x == y).count() as u64
}

fn at_rest(ad: &mut Advice, it: &mut Goal, g: &G, a: T, b: T) -> u8 {
    (it.phase, it.waits) = (Phase::Last, [false; 2]);
    if matches!(tag(a), I0..=HELD) || tag(a) == FVAR && matches!(tag(kid(a, 0)), DIMT | COFT) {
        MOVE_ATOMS
    } else if is_neutral(a) && is_neutral(b) {
        if !alike(ad, g, a, b) {
            return by_type(it, a, b);
        }
        if !ad.conv.wary {
            begin_trial(ad, WARY);
        } else if looks_first(ad, it, a, b) {
            return MOVE_UNIT;
        }
        it.phase = Phase::Stuck;
        MOVE_SPINES
    } else if is_data(a) && is_data(b) || tag(a) == REC && tag(b) == REC {
        if matches!(tag(a), BIG | STR) && tag(a) == tag(b) {
            tick(ad, common_start(a, b) / 16);
        }
        if it.links >= LONG && are_links(a, b) {
            return MOVE_LINKS;
        }
        MOVE_FIELDS
    } else if expands(a) || expands(b) {
        MOVE_ETA
    } else {
        MOVE_HEADS
    }
}

/// η on stuck sides. Of a field it is first asked whether its type has one element, which is remembered by the type.
fn by_type(it: &mut Goal, a: T, b: T) -> u8 {
    let field = tag(a) == PROJ && tag(b) == PROJ;
    it.phase = if field { Phase::Unit } else { Phase::Last };
    if field { MOVE_UNIT } else { MOVE_ETA }
}

/// Once congruence has been dear, the type of two neutrals is looked at before it.
fn looks_first(ad: &mut Advice, it: &mut Goal, a: T, b: T) -> bool {
    if it.glanced || it.chain.look == u64::MAX || !is_neutral(a) || !is_neutral(b) {
        return false;
    }
    (it.phase, it.below, it.glanced) = (Phase::Before, PLAIN, true);
    begin_trial(ad, GLANCE);
    true
}

fn attempt(ad: &mut Advice, it: &mut Goal, exact: bool) -> u8 {
    it.phase = Phase::Attempt;
    if !it.way.flex {
        it.below = Way {
            flex: true,
            exact,
            tries: TRIES,
            ..it.way
        };
        ad.conv.soft = false;
        begin_trial(ad, ATTEMPT << (4 * it.rounds.min(10)));
    }
    MOVE_SPINES
}

fn compute(ad: &mut Advice, it: &mut Goal, phase: Phase, how: [u8; 2], work: u64) -> u8 {
    (it.phase, it.how) = (phase, how);
    begin_trial(ad, work);
    ad.until = ad.until.min(it.chain.look);
    MOVE_COMPUTE
}

/// One side at least waits, and congruence has not decided.
fn unfold(ad: &mut Advice, it: &mut Goal, g: &G, a: T, b: T) -> u8 {
    if expands(a) && !it.waits[0] && is_neutral(b) || expands(b) && !it.waits[1] && is_neutral(a) {
        // (a record that is computed keeps its sharing, which its projections lose)
        let written = |v: T| tag(v) == REC && !(1..len(v)).any(|k| former(kid(v, k)) == PROJ);
        if (written(a) || written(b)) && it.phase == Phase::Last && ad.spent >= ad.conv.trials.0 {
            it.chain.look = u64::MAX;
            return compute(ad, it, Phase::Heads, [BY_WHNF; 2], worth(ad, 0));
        }
        it.phase = Phase::Last;
        return MOVE_ETA;
    }
    if !is_neutral(a) || !is_neutral(b) {
        it.chain.look = u64::MAX;
    } else if ad.spent >= it.chain.look {
        it.phase = Phase::Glance;
        it.below = PLAIN;
        begin_trial(ad, ad.spent - it.chain.began);
        return MOVE_UNIT;
    }
    if it.waits != [true; 2] {
        let (rests, other) = if it.waits[0] { (b, a) } else { (a, b) };
        if it.way.flex
            && top(other) == 0
            && it.chain.look == u64::MAX
            && tag(under_frames(ad, g, rests).0) == FVAR
        {
            return MOVE_NONE;
        }
        return compute(ad, it, Phase::Forced, [BY_WHNF; 2], u64::MAX);
    }
    let ((x, elim), (y, other)) = (under_frames(ad, g, a), under_frames(ad, g, b));
    let (first, second, way, alike) = (callee(x), callee(y), it.way, it.alike);
    it.chain.layers += u32::from(first == second);
    let (open, layers) = (top(a) | top(b) != 0, it.chain.layers);
    let [attempts, most] = SIDE_BY_SIDE[usize::from(open)];
    let long = if alike {
        way.tries + way.calls <= 2 * TRIES - attempts
    } else {
        layers > most.into()
    };
    let closed = first.or(second).is_none() && !alike && !open;
    let named = tag(a) == PROJ && tag(b) == PROJ || alike && first.is_some();
    let soon = open && named && way.flex && way.tries > 0 && layers <= TRIES.into();
    let dear = it.phase == Phase::Steps || layers > 1 << 10;
    if (long && (elim || other) && !soon || closed || dear)
        && layers >= it.chain.wait
        && ad.spent >= ad.conv.trials.0
    {
        return compute(ad, it, Phase::Heads, [BY_WHNF; 2], worth(ad, layers));
    }
    let how = match (first, second) {
        (None, None) if is_frame(g, a) && !is_frame(g, b) => [BY_STEP, BY_NOTHING],
        (None, None) if !is_frame(g, a) && is_frame(g, b) => [BY_NOTHING, BY_STEP],
        _ if first == second => [BY_STEP; 2],
        (Some(d), e) if e.is_none_or(|e| ranks_above(ad, g, e, d)) => [BY_NOTHING, BY_DESCENT],
        _ => [BY_DESCENT, BY_NOTHING],
    };
    it.floor = if how[0] == BY_DESCENT { second } else { first }.unwrap_or(0) as u32;
    // a long descent takes turns with the head forms
    let work = if first == second || way.flex || layers >= 16 {
        u64::MAX
    } else {
        (4 * TRIAL) << (2 * layers)
    };
    compute(ad, it, Phase::Steps, how, work)
}

fn worth(ad: &Advice, layers: u32) -> u64 {
    TRIAL
        .saturating_mul(u64::from(1 + layers).pow(2))
        .max(ad.conv.trials.1)
}

#[inline(always)]
pub fn how_far(ad: &mut Advice, side: usize) -> u8 {
    let it = ad.conv.top();
    if it.waits[side] {
        it.how[side]
    } else {
        BY_NOTHING
    }
}

pub fn descends(ad: &mut Advice, g: &G, v: T) -> bool {
    let floor = ad.conv.top().floor.into();
    !tick(ad, 1) && callee(v).is_none_or(|d| floor == 0 || ranks_above(ad, g, d, floor))
}

/// Whether to go on with `x` and `y` in place of `a` and `b`.
pub fn moved(ad: &mut Advice, a: T, b: T, x: T, y: T) -> bool {
    if cut(ad) || same(a, x) && same(b, y) {
        return false;
    }
    let it = ad.conv.top();
    it.phase = Phase::Moved;
    ad.until = it.aside;
    true
}

/// The move after one that failed.
#[inline(never)]
pub fn next(ad: &mut Advice, g: &G, _cx: T, a: T, b: T) -> u8 {
    let mut it = *ad.conv.top();
    let what = following(ad, &mut it, g, a, b);
    ad.conv.goals.pop();
    ad.conv.goals.push(it);
    what
}

#[inline(always)]
fn following(ad: &mut Advice, it: &mut Goal, g: &G, a: T, b: T) -> u8 {
    let short = cut(ad);
    (ad.until, it.below) = (it.aside, it.way);
    if ad.spent > it.until {
        // other attempts refuse the pair at which this one stood, until one is made again
        if it.way.flex
            && matches!(it.phase, Phase::Forced | Phase::Steps | Phase::Heads)
            && ad.spent - it.work > ATTEMPT / 2
        {
            ad.conv.refuse(it.key, true);
        }
        return MOVE_NONE;
    }
    if cut(ad) {
        // the unfoldings have had their turn
        (ad.until, it.aside, it.resumed) = (it.until, it.until, it.rounds == 0);
        (ad.conv.epoch, ad.conv.wary) = (ad.conv.epoch + 1, true);
        if it.resumed {
            ad.conv.rest = ad.spent + 33 * ATTEMPT;
        }
        return attempt(ad, it, it.resumed);
    }
    match it.phase {
        Phase::Last | Phase::Moved => return MOVE_NONE,
        Phase::Before => {
            if !short {
                it.chain.look = u64::MAX;
            }
            return if it.waits == [false; 2] {
                at_rest(ad, it, g, a, b)
            } else {
                waiting(ad, it, g, a, b)
            };
        }
        Phase::Unit => {
            it.phase = Phase::Last;
            return MOVE_ETA;
        }
        Phase::Stuck if short => {
            ad.conv.wary = true;
            return at_rest(ad, it, g, a, b);
        }
        Phase::Stuck => {
            it.phase = Phase::Last;
            return if matches!(tag(crate::data::head(a)), DATA | RECORD) && it.way.flex {
                MOVE_NONE
            } else {
                by_type(it, a, b)
            };
        }
        Phase::Attempt if it.way.flex => {
            if it.way.tries == 0 || !it.way.exact && ad.conv.judged - it.judged > AT_ONCE {
                ad.conv.soft = true;
                return MOVE_NONE;
            }
            it.way.tries -= 1;
        }
        Phase::Attempt => {
            if it.rounds == 0 && !it.resumed {
                let left = if recurs(ad, g, a) {
                    &mut it.way.calls
                } else {
                    &mut it.way.tries
                };
                *left = left.saturating_sub(1);
            }
            if short || !it.resumed && it.rounds == 0 && ad.conv.soft && ad.spent >= ad.conv.rest {
                begin_trial(ad, (2 * ATTEMPT) << (3 * it.rounds.min(12)));
                (it.aside, it.rounds) = (ad.until, it.rounds + u8::from(short));
            }
        }
        Phase::Glance => {
            it.chain.look = if short {
                ad.spent + 3 * (ad.spent - it.chain.began)
            } else {
                u64::MAX
            }
        }
        _ if short && ad.spent > it.chain.look => it.phase = Phase::Glance,
        Phase::Heads if short => {
            let work = worth(ad, it.chain.layers);
            it.chain.wait = 2 * it.chain.layers + 3;
            ad.conv.trials = (ad.spent.saturating_add(work), work.saturating_mul(2));
        }
        Phase::Steps if short => {
            (it.chain.layers, it.chain.wait) = (it.chain.layers + 1, 0);
            ad.conv.trials.1 = ad.conv.trials.1.max(TRIAL << (2 * it.chain.layers.min(20)));
        }
        Phase::Steps => {
            let (phase, how) = if it.how == [BY_STEP; 2] {
                (Phase::Forced, BY_WHNF)
            } else {
                (Phase::Steps, BY_STEP)
            };
            return compute(ad, it, phase, [how; 2], u64::MAX);
        }
        Phase::Heads | Phase::Forced => return at_rest(ad, it, g, a, b),
    }
    it.below = it.way;
    unfold(ad, it, g, a, b)
}

/// Whether a yes is worth remembering.
#[inline(always)]
pub fn end(ad: &mut Advice, yes: bool) -> bool {
    let it = ad.conv.top();
    let (until, work, key, flex, resumed) = (it.until, it.work, it.key, it.way.flex, it.resumed);
    ad.conv.goals.pop();
    ad.until = until;
    let worth = ad.spent - work >= 8;
    if yes && resumed {
        ad.conv.rest = 0;
    } else if !yes && worth && !cut(ad) {
        ad.conv.refuse(key, flex);
    }
    worth
}
