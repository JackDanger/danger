// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lowering: a text that a task runs often becomes code for run.rs, a block when it is first reached.
//!
//! - Code computes the head form that eval.rs gives for the same text and values. It is the task's own, and is made for
//!   one list of levels and one set of symbols, so closed values stand in it as constants.
//! - A block runs in a frame of slots. It writes each slot once, and never one below the depth at which it began.
//! - A variable is made when a path first needs it. What is known of it (`Bind`) holds on that path alone.
//! - There is no join: what follows a case is lowered again in each branch, within `COPIES`, `FUEL` and `ENOUGH`. Past
//!   these a text becomes a thunk or an application, which has an entry of its own or is left to eval.rs.
//! - A body is opened and a constant is forced only where the code is sure to do so next.

mod lazy;

use crate::globals::{ConId, Data, DataId, DefId};
use crate::limit::Grown;
use crate::limit::{Limit, limit};
use crate::machine::{Exact, Machine};
use crate::native::{COMPARE, DIV as DIV_, LOG2, MOD as MOD_};
use crate::reads::Read;
use crate::shape::{APPLIES, is_closure};
use crate::term::{DIM, Labels, Name, Node, SYM as READS, Tm};
use crate::value::*;

macro_rules! instructions { ($($(#[$doc:meta])* $i:ident),*) => {
    #[allow(clippy::upper_case_acronyms, non_camel_case_types)] enum I { _Zero, $($i),* }
    $($(#[$doc])* pub const $i: u64 = I::$i as u64;)*
} }
// The first word: the instruction, `LAST` at bit 8, a slot `to` from bit 16, an operand or a count from bit 32. A target is
// one word.
instructions!(
    /// slot 0: so many words lie past the room of a record, a function and its arguments
    APPLY,
    /// the same of cases, a constructor's value and further arguments
    CHOOSE,
    /// x: the result
    GIVE,
    /// to, x: its head form. With `LAST` in `to` it is the result
    FORCE,
    /// to, n; entry, and where the call is counted; the frame: the same of a definition
    CALL,
    /// to, n; the same; target if the scrutinee is no constructor, or all ones: then as `ENTER`; the frame (cases,
    /// scrutinee, arguments)
    RECUR,
    /// to, n; two spare words; the frame (function, arguments)
    ENTER,
    /// to, x; first constructor and their number; targets, one more for what is none. The value (of `suc` its field) goes to `to`
    CASE,
    /// x; target unless x is a literal
    NUMERAL,
    /// x; target unless x is seen to end
    ENDS,
    /// x; the same, and unless its constructor recurs; target, for which it gives way from then on; text of the cases, how many arguments, and how often
    /// it has waited for a body to be read; levels and symbols
    RECURS,
    /// x; cases and how many arguments; targets: by the argument that is forced first as their values tell, then for none
    HELD,
    /// target
    JUMP,
    /// as `NATIVE`, then three targets
    ORDER,
    /// to, n; header; tag and flags; parts
    MAKE,
    /// to, x; constructor
    SUC,
    /// to, n; definition; levels and symbols; arguments: the call, folded
    FOLD,
    /// to, x; label; labels and place as last seen
    PROJ,
    /// the same of what may wait
    PICK,
    /// to, field; cases and sort
    HYP,
    /// to, n; sort and the scrutinee of the recursion that takes it; cases, field, arguments: force.rs `try_unroll`
    UNROLL,
    /// to, constructor's value; cases and field number
    HYP_OF,
    /// to, n; text and how; levels and symbols; values of its variables: by eval.rs
    TREE,
    /// plus the operation. to, x; y, how, and how many words on it goes on; target unless both are literals; reference
    NATIVE
);

/// How `NATIVE` goes: of a long numeral the quotient is the call, folded; or, with two words in all, it answers only at
/// numerals of one word, and else goes on at the `FOLD` that follows.
pub const QUOTIENT: u64 = 1;
pub const SOON: u64 = 2;

/// Above two bits: the place of a constant (0), a slot (1), or a slot under the number of a part of its object (3).
pub type X = u32;
pub const LAST: u64 = 1 << 23;
/// The code that every task begins with: nothing, then four words on slot 0.
pub const FIXED: [u64; 5] = [0, FORCE | 1 << 8 | 1 << 32, GIVE | 1 << 32, APPLY, CHOOSE];
/// How `TREE` goes: `eval`, `later`, or a thunk if the operand of the number above these is a closure.
pub const EVAL: u64 = 0;
pub const LATER: u64 = 1;
pub const MOST_SLOTS: u32 = 4096;
/// From so many on, texts become thunks.
const MANY_SLOTS: u32 = 320;
/// Of arguments and fields; of constructors; of captured values.
const MOST: usize = 256;
const MOST_CASES: usize = 1 << 10;
const MOST_PARTS: usize = (1 << 18) - 1;
/// Nodes and arguments that are lowered on a path from an entry; nothing is put in place in the last third. A unit
/// takes one slot at most, so that with arguments and hypotheses a frame stays within `MOST_SLOTS`.
const FUEL: u32 = 2000;
const PLAIN: u32 = FUEL / 3;
/// Words that all paths from an entry may take, and a sixteenth of what a task may take beside one for each unit of
/// work. From then on nothing is put in place or copied, so that a text is lowered once.
const ENOUGH: usize = 1 << 18;
/// How often what follows a case is copied on one path.
const COPIES: u32 = 6;
/// How often eval.rs runs a text before it gets an entry, in a warm task and before. What code calls gets one at once.
const FEW: u64 = if cfg!(antt_lower_at_once) { 0 } else { 2 };
const MANY: u64 = 16;

/// An entry is [how its calls were remembered (run.rs); aux, flag and kind of their keys; the argument that a closure
/// forces first, plus one, or first constructor and their number; targets]. The first two words stand before it once
/// more, for cases that are not called by a hypothesis.
#[derive(Clone, Copy, PartialEq)]
pub enum Entry {
    Thunk,
    Closure,
    Cases,
    Body,
}

/// A variable, by its place in `binds`. Number 0 is one that no text reads.
type B = u32;
/// Variables: a place in `lists`, and how many.
#[derive(Clone, Copy)]
struct Bs(u32, u32);
const NO: Bs = Bs(0, 0);

/// `depth` variables in `links`, then the free variables of `root`, which are neighbors from `first` on.
#[derive(Clone, Copy)]
struct Scope {
    link: u32,
    depth: u32,
    root: Tm,
    first: B,
    lv: Lenv,
}

/// What an operand holds.
#[derive(Clone, Copy, PartialEq)]
enum Is {
    /// any value
    Lazy,
    /// a numeral, or a folded division of two, which the remainder alone takes as it is
    Quotient,
    Head,
    Literal,
}

/// What is known of a variable.
#[derive(Clone, Copy)]
enum Bind {
    /// where it is, and where it was before it was forced: objects hold that word, as those made earlier do
    At(X, Is, X),
    Const(Val),
    /// not yet made
    Term(Tm, Scope),
    Con(ConId, Bs),
    Rec(Labels, Bs),
    /// the hypothesis of field k of `whole`
    Hyp {
        cases: Cases,
        whole: B,
        con: ConId,
        field: B,
        k: u32,
        /// where it is, once it is made; else 0
        made: X,
    },
}

/// The closure, its text, and its levels and symbols.
#[derive(Clone, Copy)]
struct Cases(B, Tm, Lenv);

/// What is done with a head form. In `konts` each has the number of the next; number 0 is `Done`.
#[derive(Clone, Copy)]
enum Kont {
    /// it is the frame's result
    Done,
    /// it is the value of this variable
    Set(B),
    Apply(Bs),
    Proj(Name),
    /// it is the scrutinee: text, indices, further arguments
    Case(Tm, Scope, Bs, Bs),
    /// it is the field of this hypothesis, which has these arguments
    Recur(B, Bs),
    /// it is the argument of this number, which the call forces first
    Before(Call, u32),
    /// it is the first of the operation's arguments, or the second, after this one
    First(DefId, Lenv, Bs),
    Second(DefId, Lenv, B),
}

#[derive(Clone, Copy)]
enum Call {
    Def(DefId, Lenv, Bs),
    /// scrutinee, arguments, and the application to make if it is no constructor
    Cases(Cases, B, Bs, (B, Bs)),
}

/// With what a block begins.
#[derive(Clone, Copy)]
enum Todo {
    /// text or definition, and how many arguments
    Entry(Entry, u32, Lenv, u32),
    Go(Tm, Scope, Bs),
    /// of these cases, with the key of the call
    Method(Tm, Scope, Bs),
    Bind(B, Bs),
    Enter(B, Bs),
    Fold(DefId, Lenv, Bs),
    Call(Call),
    Branch(B, Tm, Scope, Bs, Bs),
    Order(DefId),
    Def(DefId, Lenv, Bs),
    /// a method that recurs is about to run, and the scrutinee has been seen to end
    Ends(Call),
    Held(Call),
}

/// A place on a path.
#[derive(Clone, Copy)]
struct Block {
    todo: Todo,
    kont: u32,
    /// the last step in `sets`
    sets: u32,
    /// the entry, in `roots`
    root: u32,
    /// the first free slot
    depth: u32,
    copies: u32,
    fuel: u32,
}

pub struct Lowered {
    /// how often asked for, up to `MANY`; above that the place of the entry, or 0 for none
    entries: Exact<2>,
    /// what shape.rs found, plus one
    strict: Exact<2>,
    binds: Grown<Bind>,
    /// a variable, the link below, one farther below (as in a skew binary number), how many there are
    links: Grown<[u32; 4]>,
    lists: Grown<B>,
    konts: Grown<(Kont, u32)>,
    /// what was learned on a path: variable, new, old, the step before, how many before
    sets: Grown<(B, Bind, Bind, u32, u32)>,
    /// by entry: the step at which `binds` stands, and how many words its lowering has taken
    roots: Grown<(u32, usize)>,
    blocks: Grown<Block>,
    /// the words of these and of code that have been charged
    counted: usize,
}

impl Lowered {
    pub fn new() -> Lowered {
        let none = Bind::Const(Val::NONE);
        Lowered {
            entries: Exact::new(),
            strict: Exact::new(),
            binds: Grown(vec![none]),
            links: Grown(vec![[0; 4]]),
            lists: Grown(vec![]),
            konts: Grown(vec![(Kont::Done, 0)]),
            sets: Grown(vec![(0, none, none, 0, 0)]),
            roots: Grown(vec![]),
            blocks: Grown(vec![]),
            counted: 0,
        }
    }

    fn words(&self) -> usize {
        let small = 5 * self.binds.len() + 2 * self.links.len() + self.lists.len() / 2;
        small + 8 * self.konts.len() + 12 * self.sets.len() + 10 * self.blocks.len()
    }

    pub fn reset(&mut self) {
        if !(self.entries.is_empty() && self.strict.is_empty() && self.blocks.is_empty()) {
            *self = Lowered::new();
        }
    }
}

impl<'h> Machine<'h> {
    fn entry_key(what: Entry, id: u32, lv: Lenv, n: usize) -> [u64; 2] {
        [
            lv.word().0,
            u64::from(id) << 16 | (n.min(MOST + 1) as u64) << 2 | what as u64,
        ]
    }

    /// The entry, once it has been asked for a few times; else 0.
    #[inline(always)]
    pub(crate) fn hot(&mut self, what: Entry, id: u32, lv: Lenv, n: usize) -> usize {
        if !self.warm(32) {
            return 0;
        }
        let key = Self::entry_key(what, id, lv, n);
        match self.lowered.entries.get(key) {
            asked @ ..=MANY if asked < if self.warm(1) { FEW } else { MANY } => {
                self.lowered.entries.put(key, asked + 1);
                0
            }
            ..=MANY => self.entry(what, id, lv, n),
            known => (known - MANY - 1) as usize,
        }
    }

    /// 0: the text is left to eval.rs.
    #[cold]
    fn entry(&mut self, what: Entry, id: u32, lv: Lenv, n: usize) -> usize {
        let key = Self::entry_key(what, id, lv, n);
        if let Some(known) = self.lowered.entries.get(key).checked_sub(MANY + 1) {
            return known as usize;
        }
        let t = Tm(id);
        let fits = what == Entry::Body || self.free(t, false).nth(MOST_PARTS - 1).is_none();
        let (more, targets) = match what {
            Entry::Thunk => (
                0,
                usize::from(!self.terms.closed(t) && runs(self.terms.node(t))),
            ),
            Entry::Body => (0, 1),
            Entry::Closure => {
                let (lams, inner) = self.terms.lams(t);
                let forced = match lams as usize == n {
                    true => self.forced_by_body(inner, lv.held()),
                    false => 0,
                };
                let first = lams.saturating_sub(forced.trailing_zeros());
                (
                    u64::from(first * u32::from(forced != 0)),
                    usize::from(n >= lams as usize),
                )
            }
            Entry::Cases => {
                let data = self.data_decl(self.owner(t));
                let cons = data.cons.len();
                (
                    u64::from(data.first_con.0) | (cons as u64) << 32,
                    cons * usize::from(is_small(data)),
                )
            }
        };
        if !fits || targets == 0 || n > MOST {
            self.lowered.entries.put(key, MANY + 1);
            return 0;
        }
        let head = match what {
            Entry::Body => self.def_row(DefId(id)).sym() | Kind::Call as u64,
            _ => Kind::Memo as u64,
        };
        self.lowered.blocks.push(Block {
            todo: Todo::Entry(what, id, lv, n as u32),
            kont: 0,
            sets: 0,
            root: 0,
            depth: 0,
            copies: 0,
            fuel: FUEL,
        });
        let number = self.lowered.blocks.len() as u64 - 1;
        let head = u64::from(id) << 32 | head;
        let at = self.put_code(&[0, head, 0, head, more]) + 2;
        self.put_code(&vec![number; targets]);
        self.lowered.entries.put(key, MANY + 1 + at as u64);
        at
    }

    fn data_of(&self, cases: Tm) -> &'h Data {
        self.g.data(self.owner(cases))
    }

    pub(crate) fn owner(&self, cases: Tm) -> DataId {
        let (e, _) = self.terms.app(cases).expect("cases");
        let Node::Elim(d, ..) = self.terms.node(e) else {
            unreachable!()
        };
        d
    }

    /// Lowers part k of the block that the target at `at` names. The target is then the code's place, over whether
    /// the call is remembered.
    #[cold]
    #[inline(never)]
    pub(crate) fn lower(&mut self, at: usize, k: u32) {
        // (a lowering that was cut short has left what it took)
        self.count_lowered();
        let number = self.text.at(at).get() as u32 as usize;
        let block = self.lowered.blocks[number];
        let mut it = Lowering {
            m: self,
            out: Grown(vec![]),
            at: block,
            sure: true,
            remembered: true,
            plain: 0,
        };
        it.block(k, number);
        let (root, out, remembered) = (it.at.root as usize, it.out, it.remembered);
        let code = self.put_code(&out);
        (self.text.at(at)).set((code as u64) << 32 | u64::from(remembered));
        self.lowered.roots[root].1 += self.count_lowered();
    }

    /// Charges what lowering has taken since the last time; no trial pays for it.
    fn count_lowered(&mut self) -> usize {
        let held = self.lowered.words() + self.put_code(&[]);
        // (places in these lists have 32 bits)
        if held >> 30 != 0 {
            limit(Limit::Full)
        }
        let words = held - std::mem::replace(&mut self.lowered.counted, held);
        self.charge(words);
        self.meter.owe(words as u64 / 8);
        words
    }

    fn has_enough(&self) -> bool {
        self.lowered.counted as u64 > 16 * ENOUGH as u64 + self.meter.spent()
    }

    /// May a method use a hypothesis? Of a wide declaration it is not looked into.
    fn may_recur(&self, cases: Tm) -> bool {
        let (data, (_, shared)) = (self.data_of(cases), self.terms.app(cases).expect("cases"));
        let methods = &shared[data.params.len() + data.sorts.len()..];
        !is_small(data)
            || (data.info().cons.iter().zip(methods)).any(|(con, &method)| {
                let (lams, inner) = self.terms.lams(method);
                let (mut left, mask) = (Some(lams), self.terms.mask(inner));
                con.recs.iter().any(|rec| {
                    left = left.and_then(|n| n.checked_sub(1 + u32::from(rec.is_some())));
                    rec.is_some() && left.is_none_or(|n| mask >> n.min(63) & 1 == 1)
                })
            })
    }

    /// The text has no more than so many nodes that would be lowered in its place. A closed part that is no closure is a constant.
    /// What it finds outlasts the task, so it makes no row and notes no read.
    pub(crate) fn fits(&self, t: Tm, room: &mut u32) -> bool {
        self.meter.probe();
        let Some(less) = room.checked_sub(1) else {
            return false;
        };
        *room = less;
        match self.terms.node(t) {
            Node::Lam(_, x) | Node::The(_, x) | Node::Proj(x, _) => self.fits(x, room),
            _ if self.terms.closed(t) && !is_closure(self.terms, t) => true,
            Node::Let(_, x, body) => self.fits(x, room) && self.fits(body, room),
            Node::App(e, args) if let Node::Elim(d, .., n, _) = self.terms.node(e) => {
                let methods = args.len().saturating_sub(self.g.data(d).cons.len());
                args.len() < n as usize
                    || self.may_recur(t)
                    || args[methods..].iter().all(|&a| self.fits(a, room))
            }
            Node::App(f, args) => self.fits(f, room) && args.iter().all(|&a| self.fits(a, room)),
            Node::Con(_, xs) | Node::Rec(_, xs) => xs.iter().all(|&a| self.fits(a, room)),
            _ => true,
        }
    }

    /// Is anything applied in it? Of a long text it is not looked into.
    fn applies(&self, t: Tm) -> bool {
        self.meter.probe();
        self.terms.weight(t) > 24
            || self.terms.app(t).is_some()
            || self.terms.kids(t).any(|(kid, _)| self.applies(kid))
    }

    fn cases_key(t: Tm, lv: Lenv, further: usize) -> [u64; 2] {
        [
            u64::from(t.0) << 1,
            u64::from(lv.held().0) | (further as u64) << 32,
        ]
    }

    /// `forced_by_cases`, once a task, and again when a body has been read that might tell more; whether there is
    /// such a body. A method that recurs is about to run, and the scrutinee has been seen to end.
    pub(crate) fn strict_in_cases(&mut self, t: Tm, lv: Lenv, further: usize) -> (u32, bool) {
        let key = Self::cases_key(t, lv, further);
        let mut known = self.lowered.strict.get(key);
        let unread = ((known >> 32) as u32).checked_sub(1);
        if known == 0 || unread.is_some_and(|d| self.reads.has(Read::Body, d)) {
            let found = self.forced_by_cases(t, lv.held(), further, Val::NONE);
            let unread = self
                .shapes
                .unread
                .filter(|_| found == 0)
                .map_or(0, |d| d.0 + 1);
            known = u64::from(unread) << 32 | (u64::from(found) + 1);
            self.lowered.strict.put(key, known);
        }
        (known as u32 - 1, known >> 32 != 0)
    }

    /// The head form, if it is at hand.
    #[inline(always)]
    pub(crate) fn at_hand(&mut self, v: Val) -> Option<Val> {
        Some(self.furthest(v)).filter(|it| !it.waits())
    }

    /// The last on the way through cells that are filled. A long way is work.
    #[inline(always)]
    pub(crate) fn furthest(&mut self, mut v: Val) -> Val {
        let mut links = 0;
        while v.waits() && self.cell(v) != Val::NONE {
            (v, links) = (self.cell(v), links + 1);
        }
        if links >= 16 {
            self.meter.tick(links / 16);
        }
        v
    }
}

fn is_small(data: &Data) -> bool {
    data.cons.len() <= MOST_CASES && data.cons.iter().all(|c| c.fields.len() <= MOST)
}

fn runs(node: Node) -> bool {
    use Node::*;
    matches!(
        node,
        App(..) | Let(..) | The(..) | Proj(..) | Con(..) | Rec(..)
    )
}

fn at(x: X, is: Is) -> Bind {
    Bind::At(x, is, x)
}

fn slot(s: u32) -> X {
    s << 2 | 1
}

fn field(s: u32, k: u32) -> X {
    assert!(k as usize <= MOST_PARTS);
    (k * 4 * MOST_SLOTS) | (s << 2) | 3
}

struct Lowering<'a, 'h> {
    m: &'a mut Machine<'h>,
    out: Grown<u64>,
    at: Block,
    /// what is lowered next will run, since nothing in this block so far can be stuck
    sure: bool,
    /// the call that this block begins is looked for, and remembered
    remembered: bool,
    /// 0, or past the bounds the first variable of this block: older texts are not lowered again
    plain: B,
}

impl<'h> Lowering<'_, 'h> {
    /// Puts `binds` as they are on this path.
    fn stand(&mut self) {
        let it = &mut self.m.lowered;
        let root = &mut it.roots[self.at.root as usize].0;
        let (mut a, mut b, mut again) = (*root, self.at.sets, vec![]);
        while a != b {
            let (x, y) = (it.sets[a as usize], it.sets[b as usize]);
            if x.4 >= y.4 {
                it.binds[x.0 as usize] = x.2;
                a = x.3;
            } else {
                again.push((y.0, y.1));
                b = y.3;
            }
        }
        (again.into_iter().rev()).for_each(|(var, bind)| it.binds[var as usize] = bind);
        *root = self.at.sets;
    }

    fn get(&self, b: B) -> Bind {
        assert!(b != 0 && self.m.lowered.roots[self.at.root as usize].0 == self.at.sets);
        self.m.lowered.binds[b as usize]
    }

    fn set(&mut self, b: B, bind: Bind) {
        let old = self.get(b);
        let it = &mut self.m.lowered;
        it.binds[b as usize] = bind;
        let before = self.at.sets;
        it.sets
            .push((b, bind, old, before, it.sets[before as usize].4 + 1));
        self.at.sets = it.sets.len() as u32 - 1;
        it.roots[self.at.root as usize].0 = self.at.sets;
    }

    fn fresh(&mut self, bind: Bind) -> B {
        self.m.lowered.binds.push(bind);
        self.m.lowered.binds.len() as B - 1
    }

    fn bind(&mut self, scope: Scope, b: B) -> Scope {
        let links = &mut self.m.lowered.links;
        let [_, _, far, depth] = links[scope.link as usize];
        let [_, _, farther, between] = links[far as usize];
        let even = depth - between == between - links[farther as usize][3];
        let far = if even { farther } else { scope.link };
        links.push([b, scope.link, far, depth + 1]);
        Scope {
            link: self.m.lowered.links.len() as u32 - 1,
            depth: scope.depth + 1,
            ..scope
        }
    }

    fn var(&mut self, scope: Scope, x: u32) -> B {
        let Some(x) = x.checked_sub(scope.depth) else {
            let (links, depth) = (&self.m.lowered.links, scope.depth - x);
            let mut at = links[scope.link as usize];
            while at[3] > depth {
                let far = links[at[2] as usize];
                at = if far[3] >= depth {
                    far
                } else {
                    links[at[1] as usize]
                };
            }
            return at[0];
        };
        scope.first + self.m.place(scope.root, x)
    }

    /// The scope of a closure's text, whose k-th free variable is known so.
    fn captured(&mut self, root: Tm, lv: Lenv, known: impl Fn(u32) -> Bind) -> Scope {
        let first = self.m.lowered.binds.len() as B;
        let n = self.m.free(root, false).count() as u32;
        self.m.lowered.binds.extend((0..n).map(known));
        Scope {
            link: 0,
            depth: 0,
            root,
            first,
            lv,
        }
    }

    fn list(&mut self, all: impl IntoIterator<Item = B>) -> Bs {
        let at = self.m.lowered.lists.len();
        self.m.lowered.lists.extend(all);
        Bs(at as u32, (self.m.lowered.lists.len() - at) as u32)
    }

    fn listed(&self, Bs(at, n): Bs) -> Vec<B> {
        self.m.lowered.lists[at as usize..][..n as usize].to_vec()
    }

    fn of_term(&mut self, t: Tm, scope: Scope) -> B {
        match self.m.terms.var(t) {
            Some(x) => self.var(scope, x),
            None => self.fresh(Bind::Term(t, scope)),
        }
    }

    fn of_terms(&mut self, ts: &[Tm], scope: Scope) -> Vec<B> {
        self.at.fuel = self.at.fuel.saturating_sub(ts.len() as u32);
        ts.iter().map(|&t| self.of_term(t, scope)).collect()
    }

    fn constants(&mut self, values: Run) -> Vec<B> {
        self.at.fuel = self.at.fuel.saturating_sub(values.len() as u32);
        values.iter().map(|v| self.fresh(Bind::Const(v))).collect()
    }

    fn slots(&mut self, n: u32) -> Vec<B> {
        let from = self.take(n);
        (from..from + n)
            .map(|s| self.fresh(at(slot(s), Is::Lazy)))
            .collect()
    }

    fn take(&mut self, n: u32) -> u32 {
        self.at.depth += n;
        if self.at.depth >= MOST_SLOTS {
            limit(Limit::Rows)
        }
        self.at.depth - n
    }

    /// (No one reads a variable after the frame's result.)
    fn then(&mut self, k: Kont, kont: u32) -> u32 {
        if let (Kont::Apply(Bs(_, 0)), _) | (Kont::Set(_), 0) = (k, kont) {
            return kont;
        }
        self.m.lowered.konts.push((k, kont));
        self.m.lowered.konts.len() as u32 - 1
    }

    fn then_apply(&mut self, args: Vec<B>, kont: u32) -> u32 {
        let all = self.list(args);
        self.then(Kont::Apply(all), kont)
    }

    /// A target that goes on from here, beside another.
    fn later(&mut self, todo: Todo, kont: u32) -> u64 {
        self.m.lowered.blocks.push(Block {
            todo,
            kont,
            copies: self.at.copies + u32::from(kont != 0),
            ..self.at
        });
        self.m.lowered.blocks.len() as u64 - 1
    }

    /// The same, where no more is copied for it.
    fn alone(&mut self, todo: Todo, kont: u32) -> u64 {
        let number = self.later(todo, kont);
        self.m.lowered.blocks[number as usize].copies = self.at.copies;
        number
    }

    fn emit(&mut self, i: u64, to: u64, a: u32, words: &[u64], xs: &[X]) {
        // (operands that are laid out on the stack fit into the room above a frame)
        assert!(xs.len() < MOST_SLOTS as usize || matches!(i, MAKE | TREE));
        self.out
            .push(i | to >> 23 << 8 | (to % LAST) << 16 | u64::from(a) << 32);
        self.out.extend(words);
        let pair = |p: &[X]| u64::from(p[0]) | u64::from(p[p.len() - 1]) << 32;
        self.out.extend(xs.chunks(2).map(pair));
    }

    /// An instruction that fills a new slot.
    fn make(&mut self, i: u64, a: u32, words: &[u64], xs: &[X]) -> X {
        let to = self.take(1);
        self.emit(i, to.into(), a, words, xs);
        slot(to)
    }

    /// The same of one that computes a head form; goes on with it unless it is the result.
    fn run(&mut self, i: u64, a: u32, words: &[u64], xs: &[X], kont: u32) {
        if kont == 0 {
            return self.emit(i, u64::from(self.at.depth) | LAST, a, words, xs);
        }
        self.sure = false;
        let x = self.make(i, a, words, xs);
        let result = self.fresh(at(x, Is::Head));
        self.ret(result, kont)
    }

    /// A variable for an operand.
    fn operand(&mut self, x: X, is: Is) -> B {
        self.fresh(match x & 1 {
            0 => Bind::Const(self.named(x)),
            _ => at(x, is),
        })
    }

    /// The constant that an operand names.
    fn named(&self, x: X) -> Val {
        assert!(x & 1 == 0);
        Val(self.m.text.at(x as usize / 4).get())
    }

    fn constant(&mut self, v: Val) -> X {
        kept(SYM, v);
        (self.m.put_code(&[v.0]) as X) << 2
    }

    /// Their values on the stack, if all are constants.
    fn all_constant(&mut self, xs: &[X]) -> Option<Run<'h>> {
        let from = self.m.sp;
        xs.iter().all(|x| x & 1 == 0).then(|| {
            xs.iter().for_each(|&x| self.m.push(self.named(x)));
            let all = self.m.pushed(from);
            self.m.sp = from;
            all
        })
    }

    fn object(&mut self, kind: Kind, aux: u32, own: u64, xs: &[X]) -> X {
        if let Some(parts) = self.all_constant(xs) {
            let v = self.m.make(kind, kind.tag(), aux, own, parts.iter());
            return self.constant(v);
        }
        let words = [u64::from(aux) << 32 | kind as u64, kind.tag() as u64 | own];
        self.make(MAKE, xs.len() as u32, &words, xs)
    }

    fn block(&mut self, k: u32, number: usize) {
        if let Todo::Entry(what, id, lv, n) = self.at.todo {
            self.m.lowered.roots.push((0, 0));
            self.at.root = self.m.lowered.roots.len() as u32 - 1;
            self.begin(what, id, lv, n);
            self.m.lowered.blocks[number] = self.at;
        }
        let kont = self.at.kont;
        self.stand();
        if self.m.lowered.roots[self.at.root as usize].1 > ENOUGH || self.m.has_enough() {
            self.at.fuel = self.at.fuel.min(PLAIN);
            self.at.copies = self.at.copies.max(COPIES - 1);
            self.plain = self.m.lowered.binds.len() as B;
        }
        match self.at.todo {
            Todo::Entry(..) => unreachable!(),
            Todo::Go(t, scope, args) => self.go(t, scope, self.listed(args), kont),
            Todo::Method(t, scope, key) => {
                let (c, key) = (ConId(self.m.data_of(t).first_con.0 + k), self.listed(key));
                let (fields, row) = (self.fields(c), self.m.con_row(c));
                let method = self.m.terms.app(t).expect("cases").1[row.method as usize];
                let whole = self.m.terms.lams(method).0 as usize >= fields.len() + key.len() - 2;
                self.remembered =
                    row.takes as usize > fields.len() || !whole || self.m.applies(method);
                let more = self.list(key[2..].iter().copied());
                self.chosen(t, scope, c, fields, Some((key[0], key[1])), more, kont)
            }
            Todo::Bind(b, args) => self.go_bind(b, self.listed(args), kont),
            Todo::Enter(f, args) => self.enter(f, self.listed(args), kont),
            Todo::Fold(d, lv, args) => {
                let call = self.fold(d, lv, self.listed(args));
                self.run(FORCE, call, &[], &[], kont)
            }
            Todo::Call(call) => self.call(call, kont),
            Todo::Branch(on, t, scope, indices, more) => {
                let data = self.m.data_of(t);
                if k as usize == data.cons.len() {
                    let cases = self.fresh(Bind::Term(t, scope));
                    let args = [self.listed(indices), vec![on], self.listed(more)].concat();
                    return self.enter(cases, args, kont);
                }
                let c = ConId(data.first_con.0 + k);
                let fields = self.fields(c);
                self.chosen(t, scope, c, fields, None, more, kont)
            }
            Todo::Def(d, lv, args) => self.go_def(d, lv, self.listed(args), kont),
            Todo::Ends(call) => {
                let Call::Cases(cases, on, args, stuck) = call else {
                    unreachable!()
                };
                let (found, _) = self.m.strict_in_cases(cases.1, cases.2, args.1 as usize);
                self.recur(cases, on, args, (stuck, Some(found.into())), kont)
            }
            Todo::Held(call) => match call {
                Call::Cases(_, _, args, _) if k < args.1.min(8) => {
                    let kont = self.then(Kont::Before(call, k), kont);
                    self.go_bind(self.listed(args)[k as usize], vec![], kont)
                }
                _ => self.call(call, kont),
            },
            Todo::Order(d) => {
                let answer = self.m.def_row(d).answer(k.cmp(&1));
                let answer = self.fresh(Bind::Const(answer));
                self.ret(answer, kont)
            }
        }
    }

    /// The frame holds the key of the call, or the thunk.
    fn begin(&mut self, what: Entry, id: u32, lv: Lenv, n: u32) {
        let t = Tm(id);
        if what == Entry::Body {
            let row = self.m.def_row(DefId(id));
            let body = self.m.open_body(row, lv.held());
            let scope = self.captured(body, lv, |_| unreachable!());
            let args = self.slots(1 + u32::from(row.takes));
            self.at.todo = Todo::Go(body, scope, self.list(args[1..].iter().copied()));
            return;
        }
        let mut key = self.slots(1 + u32::from(what == Entry::Cases) + n);
        let scope = self.captured(t, lv, |k| at(field(0, 1 + k), Is::Lazy));
        let takes = 1 + self.m.terms.lams(t).0 as usize;
        self.at.todo = match what {
            Entry::Cases => Todo::Method(t, scope, self.list(key)),
            // what the closure makes of the arguments that it binds is shared
            Entry::Closure if key.len() > takes => {
                self.at.kont = self.then_apply(key.split_off(takes), 0);
                Todo::Enter(key[0], self.list(key[1..].iter().copied()))
            }
            _ => Todo::Go(t, scope, self.list(key[1..].iter().copied())),
        }
    }

    /// Those of the value in the next slot; of `suc` that slot holds the field.
    fn fields(&mut self, c: ConId) -> Vec<B> {
        let (s, suc) = (self.take(1), c.0 == self.m.zero.0 + 1);
        let part = |k| at(if suc { slot(s) } else { field(s, k) }, Is::Lazy);
        (0..self.m.g.con(c).fields)
            .map(|k| self.fresh(part(k)))
            .collect()
    }

    /// The method of c at its fields. `own`: the cases and the scrutinee, if hypotheses may be used.
    #[allow(clippy::too_many_arguments)]
    fn chosen(
        &mut self,
        t: Tm,
        scope: Scope,
        c: ConId,
        fields: Vec<B>,
        own: Option<(B, B)>,
        more: Bs,
        kont: u32,
    ) {
        let row = self.m.con_row(c);
        assert!(row.data == self.m.owner(t));
        let recs = &self.m.g.data(row.data).info().cons[row.at as usize].recs;
        let method = self.m.terms.app(t).expect("cases").1[row.method as usize];
        let mut args = vec![];
        for (k, (&field, rec)) in (0..).zip(fields.iter().zip(recs)) {
            args.push(field);
            args.extend(rec.as_ref().map(|_| match own {
                Some((cases, whole)) => self.fresh(Bind::Hyp {
                    cases: Cases(cases, t, scope.lv),
                    whole,
                    con: c,
                    field,
                    k,
                    made: 0,
                }),
                None => 0,
            }));
        }
        args.extend(self.listed(more));
        self.go(method, scope, args, kont)
    }

    /// Code for the head form of t at the arguments.
    fn go(&mut self, mut t: Tm, mut scope: Scope, mut args: Vec<B>, mut kont: u32) {
        self.m.meter.probe();
        let terms = self.m.terms;
        loop {
            let node = terms.node(t);
            let spent = self.at.fuel == 0 || self.at.depth > MANY_SLOTS;
            let copied = self.at.copies >= COPIES && args.is_empty() && kont != 0;
            if (spent || copied) && runs(node) && !is_closure(terms, t) && !terms.closed(t) {
                let thunk = self.close(Kind::Thunk, t, scope);
                let thunk = self.fresh(at(thunk, Is::Lazy));
                return self.enter(thunk, args, kont);
            }
            self.at.fuel = self.at.fuel.saturating_sub(1);
            match node {
                Node::Var(x) => {
                    let b = self.var(scope, x);
                    return self.go_bind(b, args, kont);
                }
                Node::Lam(_, body) if !args.is_empty() => {
                    (scope, t) = (self.bind(scope, args.remove(0)), body);
                }
                Node::Def(d, ls) => {
                    let lv = self.m.lenv_of(scope.lv, t, ls);
                    return self.go_def(d, lv, args, kont);
                }
                _ if terms.closed(t) && args.is_empty() => {
                    if !self.sure && terms.flags(t) & DIM != 0 {
                        let b = self.fresh(Bind::Term(t, scope));
                        return self.jump(Todo::Bind(b, NO), kont);
                    }
                    let v = self.m.later(
                        Env {
                            top: self.m.sp,
                            lv: scope.lv,
                        },
                        t,
                    );
                    self.stand();
                    let b = self.fresh(Bind::Const(v));
                    return self.go_bind(b, args, kont);
                }
                Node::App(..) if is_closure(terms, t) => {
                    let (_, indices, _) = terms.cases(t).expect("cases");
                    if args.len() <= indices {
                        let cases = self.fresh(Bind::Term(t, scope));
                        return match args.is_empty() {
                            true => self.ret(cases, kont),
                            false => self.enter(cases, args, kont),
                        };
                    }
                    let more = self.list(args.drain(indices + 1..));
                    let on = args.pop().expect("a scrutinee");
                    let indices = self.list(args);
                    let kont = self.then(Kont::Case(t, scope, indices, more), kont);
                    return self.go_bind(on, vec![], kont);
                }
                Node::App(f, xs)
                    if args.len() <= MOST
                        && !matches!(
                            terms.node(f),
                            Node::Data(..) | Node::Elim(..) | Node::Record(..) | Node::PathCon(..)
                        ) =>
                {
                    args.splice(0..0, self.of_terms(xs, scope));
                    t = f;
                }
                Node::Let(_, x, body) => {
                    let x = self.of_term(x, scope);
                    (scope, t) = (self.bind(scope, x), body);
                }
                Node::The(_, x) => t = x,
                Node::Proj(x, label) => {
                    self.at.fuel = self.at.fuel.saturating_sub(1);
                    kont = self.then_apply(std::mem::take(&mut args), kont);
                    (kont, t) = (self.then(Kont::Proj(label), kont), x);
                }
                Node::Con(c, xs) if xs.len() <= MOST => {
                    let fields = self.of_terms(xs, scope);
                    let fields = self.list(fields);
                    let b = self.fresh(Bind::Con(c, fields));
                    return self.ret(b, kont);
                }
                Node::Rec(labels, xs) if xs.len() <= MOST => {
                    let fields = self.of_terms(xs, scope);
                    let fields = self.list(fields);
                    let b = self.fresh(Bind::Rec(labels, fields));
                    return self.ret(b, kont);
                }
                Node::Lam(..) => {
                    let b = self.fresh(Bind::Term(t, scope));
                    return self.ret(b, kont);
                }
                _ => {
                    let v = self.tree(t, scope, EVAL);
                    let b = self.fresh(at(v, Is::Lazy));
                    return self.enter(b, args, kont);
                }
            }
        }
    }

    fn jump(&mut self, todo: Todo, kont: u32) {
        let target = self.alone(todo, kont);
        self.emit(JUMP, self.at.depth.into(), 0, &[target], &[])
    }

    fn is_closed(&self, b: B) -> bool {
        match self.get(b) {
            Bind::Term(t, _) => self.m.terms.closed(t) && self.m.terms.flags(t) & DIM == 0,
            known => matches!(known, Bind::Const(_)),
        }
    }

    /// The same of a reference.
    fn go_def(&mut self, d: DefId, lv: Lenv, mut args: Vec<B>, mut kont: u32) {
        let row = self.m.def_row(d);
        let open = row.op == 0 && self.m.unfolds(row, lv.held());
        // what has not been read is read when the code is about to run
        let key = [u64::from(d.0) << 1 | 1, lv.held().0.into()];
        let read = match row.op {
            0 => {
                self.m.reads.has(Read::Body, d.0)
                    && (row.small() || self.m.lowered.strict.get(key) != 0)
            }
            _ => self.m.reads.has(Read::Native, d.0),
        };
        if !self.sure && !read && (open || row.op != 0 || !row.sealed()) {
            let args = self.list(args);
            return self.jump(Todo::Def(d, lv, args), kont);
        }
        // (one that has no body is found out where a whole one is opened)
        let bare = row.op == 0 && !row.sealed() && !open && !self.m.found_wanting(row);
        let body = (open || bare).then(|| self.m.open_body(row, lv.held()));
        let takes = row.needs();
        while args.len() < takes
            && let (Kont::Apply(more), next) = self.m.lowered.konts[kont as usize]
        {
            args.extend(self.listed(more));
            kont = next;
        }
        kont = self.then_apply(args.split_off(args.len().min(MOST)), kont);
        if (1..LOG2).contains(&row.op) && args.len() == 2 {
            self.m.answered(d);
            let all = self.list(args.iter().copied());
            let kont = self.then(Kont::First(d, lv, all), kont);
            return self.go_bind(args[0], vec![], kont);
        }
        let Some(body) = body.filter(|_| args.len() >= takes) else {
            let call = self.fold(d, lv, args);
            return self.run(FORCE, call, &[], &[], kont);
        };
        let alias = row.alias() && !args.is_empty();
        let closed = !alias && args[..takes].iter().all(|&b| self.is_closed(b));
        if !closed && row.small() && self.at.fuel > PLAIN {
            let scope = self.captured(body, lv, |_| unreachable!());
            return self.go(body, scope, args, kont);
        }
        let rest = args.split_off(takes);
        if closed || alias {
            let call = self.fold(d, lv, args);
            let call = self.fresh(Bind::Const(self.named(call)));
            return self.go_bind(call, rest, kont);
        }
        let kont = self.then_apply(rest, kont);
        if self.sure && self.m.lowered.strict.get(key) == 0 {
            let found = self.m.strict(row, lv.held());
            self.m.lowered.strict.put(key, u64::from(found) + 1);
        }
        let strict = self.m.lowered.strict.get(key).saturating_sub(1);
        let call = Call::Def(d, lv, self.list(args.iter().copied()));
        match args.get(strict.trailing_zeros() as usize) {
            Some(&arg) if strict != 0 && self.waits(arg) => {
                let kont = self.then(Kont::Before(call, strict.trailing_zeros()), kont);
                self.go_bind(arg, vec![], kont)
            }
            _ => self.call(call, kont),
        }
    }

    /// May it take work to find its head form?
    fn waits(&self, b: B) -> bool {
        match self.get(b) {
            Bind::Term(t, _) => !is_closure(self.m.terms, t) && self.m.terms.nat(t).is_none(),
            Bind::Const(v) => v.waits(),
            known => matches!(
                known,
                Bind::At(_, Is::Lazy | Is::Quotient, _) | Bind::Hyp { .. }
            ),
        }
    }

    fn call(&mut self, call: Call, kont: u32) {
        match call {
            Call::Def(d, lv, args) => {
                let entry = self.m.entry(Entry::Body, d.0, lv, 0);
                assert!(entry != 0);
                let at = self.constant(lv.word());
                let xs = [vec![at], self.values(self.listed(args))].concat();
                let word = entry as u64 * (1 << 32 | 1);
                self.run(CALL, xs.len() as u32, &[word], &xs, kont)
            }
            Call::Cases(Cases(cases, t, lv), on, args, (f, all)) => {
                let entry = self.m.entry(Entry::Cases, t.0, lv, args.1 as usize);
                let sorts = &self.m.data_of(t).sorts;
                let whole = matches!(&sorts[..], [sort] if sort.indices.is_empty());
                if entry == 0 || !whole && !self.branches(kont) {
                    return self.enter(f, self.listed(all), kont);
                }
                (self.listed(args).into_iter()).for_each(|arg| self.unroll(arg, on));
                let front = vec![self.value(cases), self.value(on)];
                let xs = [front, self.values(self.listed(args))].concat();
                let stuck = match whole {
                    true => u64::MAX,
                    false => self.later(Todo::Enter(f, all), kont),
                };
                let word = entry as u64 | (entry as u64 - 2 * u64::from(f == cases)) << 32;
                self.run(RECUR, xs.len() as u32, &[word, stuck], &xs, kont)
            }
        }
    }

    /// As `go`, of a variable.
    fn go_bind(&mut self, b: B, args: Vec<B>, kont: u32) {
        self.m.meter.probe();
        if let ([], (Kont::Apply(more), next)) = (&args[..], self.m.lowered.konts[kont as usize]) {
            return self.go_bind(b, self.listed(more), next);
        }
        match self.get(b) {
            Bind::Term(t, scope) if is_closure(self.m.terms, t) => match args.is_empty() {
                true => self.ret(b, kont),
                false
                    if self.at.fuel > PLAIN || self.m.terms.lams(t).0 == 0 && self.may_recur(t) =>
                {
                    self.go(t, scope, args, kont)
                }
                false => self.enter(b, args, kont),
            },
            Bind::Term(t, _) if self.is_closed(b) && self.m.terms.def(t).is_none() => {
                self.value(b);
                self.go_bind(b, args, kont)
            }
            Bind::Term(t, scope) if self.is_closed(b) => self.go(t, scope, args, kont),
            Bind::Term(..) if b < self.plain => self.enter(b, args, kont),
            Bind::Term(t, scope) => {
                let kont = self.then_apply(args, kont);
                let kont = self.then(Kont::Set(b), kont);
                self.go(t, scope, vec![], kont)
            }
            Bind::Hyp { made: 1.., .. } if args.is_empty() => self.enter(b, args, kont),
            Bind::Hyp { con, field, k, .. } if self.rec(con, k).doms == 0 => {
                let kont = match args.is_empty() {
                    true => self.then(Kont::Set(b), kont),
                    false => kont,
                };
                let all = self.list(args);
                let kont = self.then(Kont::Recur(b, all), kont);
                self.go_bind(field, vec![], kont)
            }
            Bind::Const(v) => self.go_const(b, v, args, kont),
            Bind::At(_, Is::Lazy | Is::Quotient, _) | Bind::Hyp { .. } => self.enter(b, args, kont),
            _ if args.is_empty() => self.ret(b, kont),
            _ => self.enter(b, args, kont),
        }
    }

    fn rec(&mut self, c: ConId, k: u32) -> &'h crate::data::RecInfo {
        let row = self.m.con_row(c);
        let recs = &self.m.g.data(row.data).info().cons[row.at as usize].recs;
        recs[k as usize].as_ref().expect("a recursive field")
    }

    /// A constant is forced here, where the code is about to force it.
    fn go_const(&mut self, b: B, v: Val, args: Vec<B>, kont: u32) {
        let call = !args.is_empty() && v.tag() == Tag::Call && self.m.kind(v) == Kind::Call;
        let read = call && (self.sure || self.m.reads.has(Read::Body, self.m.aux(v)));
        let head = match self.m.at_hand(v) {
            _ if read && self.m.parts(v).len() <= self.m.def_row(DefId(self.m.aux(v))).needs() => v,
            Some(head) => head,
            None if self.sure => {
                let head = self.m.force(v);
                self.stand();
                head
            }
            None => {
                let args = self.list(args);
                return self.jump(Todo::Bind(b, args), kont);
            }
        };
        let known = self.fresh(Bind::Const(head));
        if args.is_empty() {
            return self.ret(known, kont);
        }
        let (aux, parts) = (self.m.aux(head), self.m.parts(head));
        match self.m.kind(head) {
            _ if parts.len() as u32 > self.at.fuel => self.enter(known, args, kont),
            Kind::Call | Kind::Rigid => {
                let all = [self.constants(parts.from(1)), args].concat();
                self.go_def(DefId(aux), Lenv::of(parts.get(0)), all, kont)
            }
            kind @ (Kind::Clo | Kind::Cases)
                if self.at.fuel > PLAIN
                    && (kind == Kind::Cases
                        || self.m.fits(Tm(aux), &mut { crate::shape::SMALL })) =>
            {
                let lv = Lenv::of(parts.get(0));
                self.at.fuel -= parts.len() as u32;
                let scope = self.captured(Tm(aux), lv, |k| Bind::Const(parts.get(1 + k as usize)));
                self.go(Tm(aux), scope, args, kont)
            }
            _ => self.enter(known, args, kont),
        }
    }

    /// By the general road.
    fn enter(&mut self, f: B, mut args: Vec<B>, kont: u32) {
        let kont = self.then_apply(args.split_off(args.len().min(MOST)), kont);
        if args.is_empty() {
            let (x, kont) = (self.value(f), self.then(Kont::Set(f), kont));
            return self.run(FORCE, x, &[], &[], kont);
        }
        let xs = [vec![self.value(f)], self.values(args)].concat();
        self.run(ENTER, xs.len() as u32, &[0, 0], &xs, kont)
    }

    /// Goes on with a head form.
    fn ret(&mut self, b: B, kont: u32) {
        self.m.meter.probe();
        let (k, next) = self.m.lowered.konts[kont as usize];
        let known = self.get(b);
        let literal = match known {
            Bind::Const(v) => matches!(v.tag(), Tag::Nat | Tag::Lit),
            _ => matches!(known, Bind::At(_, Is::Literal | Is::Quotient, _)),
        };
        match (k, known) {
            (Kont::Done, _) => {
                let x = self.value(b);
                self.emit(GIVE, 0, x, &[], &[])
            }
            (Kont::Set(var), _) => {
                let known = match (known, self.get(var)) {
                    (
                        Bind::At(x, is, _),
                        Bind::At(.., came)
                        | Bind::Hyp {
                            made: came @ 1.., ..
                        },
                    ) => Bind::At(x, is, came),
                    _ => known,
                };
                self.set(var, known);
                self.ret(var, next)
            }
            (Kont::Apply(args), _) => self.go_bind(b, self.listed(args), next),
            (Kont::Proj(label), _) => {
                let field = self.field(b, label).unwrap_or_else(|| {
                    let x = self.value(b);
                    let x = self.make(PROJ, x, &[label.0.into(), 0], &[]);
                    self.fresh(at(x, Is::Lazy))
                });
                self.go_bind(field, vec![], next)
            }
            (Kont::Case(t, scope, indices, more), _) => self.case(b, t, scope, indices, more, next),
            (Kont::Recur(hyp, args), _) => {
                let Bind::Hyp { cases, .. } = self.get(hyp) else {
                    unreachable!()
                };
                self.recur(cases, b, args, ((hyp, args), None), next)
            }
            (Kont::Before(mut call, k), _) => {
                let (Call::Def(.., args) | Call::Cases(_, _, args, _)) = &mut call;
                let (mut all, x) = (self.listed(*args), self.value(b));
                all[k as usize] = self.operand(x, Is::Head);
                *args = self.list(all);
                self.call(call, next)
            }
            (Kont::First(d, lv, args), _) => {
                let second = self.listed(args)[1];
                if !literal && !matches!(known, Bind::At(..)) || !self.branches(next) {
                    let call = self.fold(d, lv, vec![b, second]);
                    return self.run(FORCE, call, &[], &[], next);
                }
                if let (Bind::At(x, Is::Head, came), true) = (known, self.waits(second)) {
                    let both = self.list([b, second]);
                    let stuck = self.later(Todo::Fold(d, lv, both), next);
                    self.emit(NUMERAL, self.at.depth.into(), x, &[stuck], &[]);
                    self.set(b, Bind::At(x, Is::Literal, came));
                    self.sure = false;
                }
                let kont = self.then(Kont::Second(d, lv, b), next);
                self.go_bind(second, vec![], kont)
            }
            (Kont::Second(d, lv, a), _) => {
                let (op, x, y) = (self.m.def_row(d).op, self.value(a), self.value(b));
                if let Some(both) = self.all_constant(&[x, y])
                    && let Some(answer) = self.m.answer_at_sight(op, d, both)
                {
                    let answer = self.fresh(Bind::Const(answer));
                    return self.ret(answer, next);
                }
                if !self.branches(next) || op == COMPARE && next != 0 && self.plain != 0 {
                    let call = self.fold(d, lv, vec![a, b]);
                    return self.run(FORCE, call, &[], &[], next);
                }
                let both = self.list([a, b]);
                let mut words = [
                    u64::from(y),
                    self.later(Todo::Fold(d, lv, both), next),
                    d.0.into(),
                    lv.word().0,
                ];
                self.sure = false;
                for b in [a, b] {
                    if let Bind::At(x, Is::Head, came) = self.get(b) {
                        self.set(b, Bind::At(x, Is::Literal, came));
                    }
                }
                let mut user = self.m.lowered.konts[next as usize];
                while let (Kont::Set(_), after) = user {
                    user = self.m.lowered.konts[after as usize];
                }
                if op == COMPARE {
                    let target = match user {
                        (Kont::Case(..), 0) => self.alone(Todo::Order(d), next),
                        _ => self.later(Todo::Order(d), next),
                    };
                    self.emit(ORDER, self.at.depth.into(), x, &words, &[]);
                    return self.out.extend([target; 3]);
                }
                let (how, is) = match user.0 {
                    Kont::First(d, ..) if op == DIV_ && self.m.def_row(d).op == MOD_ => {
                        (QUOTIENT, Is::Quotient)
                    }
                    _ => (0, Is::Literal),
                };
                words[0] |= (how | 5 << 8) << 32;
                let answer = self.make(NATIVE + u64::from(op), x, &words, &[]);
                let answer = self.fresh(at(answer, is));
                self.ret(answer, next)
            }
        }
    }

    /// The field of a record that is known.
    fn field(&mut self, b: B, label: Name) -> Option<B> {
        match self.get(b) {
            Bind::Rec(labels, fields) => {
                let at = self.m.terms.labels(labels).iter().position(|&l| l == label);
                Some(self.listed(fields)[at.expect("a field")])
            }
            Bind::Const(v) => {
                let r = self.m.at_hand(v).filter(|r| r.tag() == Tag::Rec)?;
                let field = self.m.proj(r, label);
                Some(self.fresh(Bind::Const(field)))
            }
            _ => None,
        }
    }

    fn may_recur(&mut self, cases: Tm) -> bool {
        let cons = &self.m.data_of(cases).cons;
        let fields = cons.iter().take(MOST_CASES).map(|con| 1 + con.fields.len());
        self.m.meter.owe(fields.sum::<usize>() as u64 / 256);
        self.m.may_recur(cases)
    }

    /// The cases `t` at the head form `b`.
    fn case(&mut self, b: B, t: Tm, scope: Scope, indices: Bs, more: Bs, kont: u32) {
        let cons = self.m.data_decl(self.m.owner(t)).cons.len();
        self.at.fuel = self.at.fuel.saturating_sub(cons as u32 / 8);
        let recurs = self.may_recur(t);
        match self.get(b) {
            Bind::Con(c, fields) if !recurs => {
                self.chosen(t, scope, c, self.listed(fields), None, more, kont)
            }
            Bind::Const(v)
                if !recurs
                    && !v.neutral()
                    && let Some((c, fields)) = self.m.as_con(v) =>
            {
                let fields = self.constants(fields);
                self.chosen(t, scope, c, fields, None, more, kont);
            }
            _ if recurs || !self.branches(kont) || kont != 0 && self.plain != 0 => {
                let cases = self.fresh(Bind::Term(t, scope));
                let all = self.list([self.listed(indices), vec![b], self.listed(more)].concat());
                let lv = Machine::trim(scope.lv, self.m.terms.flags(t));
                self.recur(Cases(cases, t, lv), b, more, ((cases, all), None), kont)
            }
            _ => {
                let x = self.value(b);
                let target = self.later(Todo::Branch(b, t, scope, indices, more), kont);
                let first = u64::from(self.m.data_of(t).first_con.0) | (cons as u64) << 32;
                self.emit(CASE, self.at.depth.into(), x, &[first], &[]);
                self.out.extend(vec![target; cons + 1]);
            }
        }
    }

    /// May what follows be lowered once more for each case?
    fn branches(&self, kont: u32) -> bool {
        self.at.fuel > 0 && (kont == 0 || self.at.copies < COPIES)
    }

    /// The call, after the argument that it is known to force first.
    fn recur(
        &mut self,
        cases: Cases,
        on: B,
        args: Bs,
        (stuck, found): ((B, Bs), Option<u64>),
        kont: u32,
    ) {
        let call = Call::Cases(cases, on, args, stuck);
        let key = Machine::cases_key(cases.1, cases.2, args.1 as usize);
        let all = self.listed(args);
        let cons = &self.m.data_of(cases.1).info().cons;
        let may_end = cons.len() <= 4 && cons.iter().any(|con| matches!(*con.recs, [Some(_)]));
        if !may_end || !self.branches(kont) || !all.iter().any(|&arg| self.waits(arg)) {
            return self.call(call, kont);
        }
        let known = self.m.lowered.strict.get(key).checked_sub(1);
        let known = found.or(known.filter(|known| known >> 32 == 0));
        if known == Some(APPLIES.into()) {
            let xs = [self.value(on), self.value(cases.0)];
            let word = u64::from(xs[1]) | u64::from(args.1) << 32;
            let target = self.later(Todo::Held(call), kont);
            self.emit(HELD, self.at.depth.into(), xs[0], &[word], &[]);
            return self.out.extend([target; 9]);
        }
        let arg = known.map(|strict| {
            all.get(strict.trailing_zeros() as usize)
                .filter(|_| strict != 0)
        });
        if arg.is_some_and(|arg| arg.is_none_or(|&arg| !self.waits(arg))) {
            return self.call(call, kont);
        }
        let (x, lazy) = (self.value(on), self.later(Todo::Call(call), kont));
        let Some(Some(&arg)) = arg else {
            let known = self.alone(Todo::Ends(call), kont);
            let what = u64::from(cases.1.0) | u64::from(args.1) << 32;
            let words = [lazy, known, what, cases.2.word().0];
            return self.emit(RECURS, self.at.depth.into(), x, &words, &[]);
        };
        if !matches!(self.get(on), Bind::At(_, Is::Literal, _)) {
            self.emit(ENDS, self.at.depth.into(), x, &[lazy], &[]);
            self.sure = false;
        }
        let k = known.unwrap_or(0).trailing_zeros();
        let kont = self.then(Kont::Before(call, k), kont);
        self.go_bind(arg, vec![], kont)
    }
}
