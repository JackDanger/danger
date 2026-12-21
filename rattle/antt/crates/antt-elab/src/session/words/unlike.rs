// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one pair of subterms in which the normal forms of a refusal's two sides differ, if there is one.
//!
//! A comparison that fails does not say where. The session computes the two sides' normal forms for the refusal's words, and those
//! can run to many thousands of bytes that differ in one small place.
//!
//! This walk evaluates nothing and knows nothing of conversion, which is typed: two terms that look unlike can be equal (η, the order
//! of a system's faces). So the FIRST place at which two terms look unlike may be a harmless one. What it gives is therefore only
//! this: a pair `p`, `q` such that the two terms are alike in all but places where one has `p` and the other has `q`. The two
//! sides were compared and not found equal ([`crate::elab::NfSide::differ`]), and each is equal to its normal form. Were `p` and `q` equal at every such
//! place, the two would be equal too. So the pair is a difference that counts. (An argument, not a proof.)

use antt_terms::syntax::{ConRef, DataId, Ix, Terms, Tm, TmId};
use antt_terms::{Globals, StackBudget};

/// How many pairs of nodes a walk looks at. Past this many it gives nothing.
const LOOKS: usize = 1 << 19;

/// At how many places a walk keeps an unlike pair. With more it gives nothing.
const KEPT: usize = 64;

/// Two calls of one function that are unlike in several arguments are taken whole if the two have no more nodes than this
/// between them.
const SMALL: usize = 40;

/// What [`unlike`] gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::session) struct Unlike {
    /// the first side's half, and the second's: terms over the context that the two sides share
    pub one: TmId,
    pub other: TmId,
    /// beneath how many binders of the sides the two stand. (They mention none of those: to read them over the context, bind so
    /// many variables more.)
    pub under: usize,
    /// at how many places the two sides have this pair
    pub places: usize,
}

/// A place at which the two sides look unlike.
struct Pair {
    one: TmId,
    other: TmId,
    under: u32,
}

struct Walk<'a> {
    globals: &'a Globals,
    ts: &'a Terms,
    stack: StackBudget,
    looked: usize,
    /// the walk has left something unseen
    cut: bool,
}

/// What `t` is made of, each part with how many variables `t` binds around it. An application is taken apart whole, into its head and
/// all that the head is applied to.
fn parts(ts: &Terms, t: TmId) -> Vec<(TmId, u32)> {
    match ts.get(t) {
        Tm::App(..) => {
            let (mut head, mut all) = (t, Vec::new());
            while let Tm::App(f, a) = ts.get(head) {
                all.push((a, 0));
                head = f;
            }
            all.push((head, 0));
            all.reverse();
            all
        }
        _ => ts.children_under(t),
    }
}

/// Whether the nodes `a` and `b` are of one kind and name one thing, their [`parts`] apart. They stand beneath `bound` binders of the two
/// terms that are compared. Those terms stand beneath `depths.0` and `depths.1` binders of the two sides: a variable that is free in
/// them counts as one thing only if it is bound outside all of those, in the context that the two sides share.
fn of_one_kind(ts: &Terms, a: TmId, b: TmId, bound: u32, depths: (u32, u32)) -> bool {
    match (ts.get(a), ts.get(b)) {
        (Tm::Var(Ix(i)), Tm::Var(Ix(j))) if i < bound || j < bound => i == j,
        (Tm::Var(Ix(i)), Tm::Var(Ix(j))) => {
            let (i, j) = (i - bound, j - bound);
            i >= depths.0 && j >= depths.1 && i - depths.0 == j - depths.1
        }
        _ => crate::elab::termmap::of_one_kind(ts, a, b),
    }
}

impl Walk<'_> {
    /// Counts a look. False once the walk has to stop.
    fn look(&mut self) -> bool {
        self.looked += 1;
        if self.looked > LOOKS || self.stack.exhausted() {
            self.cut = true;
        }
        !self.cut
    }

    /// Whether `a`, beneath `depths.0` binders of its side, and `b`, beneath `depths.1` of its own, are one term over the context that the
    /// sides share. (False too where the walk has to stop.)
    fn same(&mut self, a: TmId, b: TmId, depths: (u32, u32)) -> bool {
        let mut todo = vec![(a, b, 0u32)];
        while let Some((a, b, bound)) = todo.pop() {
            if !self.look() {
                return false;
            }
            let (xs, ys) = (parts(self.ts, a), parts(self.ts, b));
            if !of_one_kind(self.ts, a, b, bound, depths) || xs.len() != ys.len() {
                return false;
            }
            for ((x, k), (y, l)) in xs.into_iter().zip(ys) {
                if k != l {
                    return false;
                }
                todo.push((x, y, bound + k));
            }
        }
        true
    }

    /// How many nodes `t` has, counted up to `most`.
    fn size(&self, t: TmId, most: usize) -> usize {
        let (mut n, mut todo) = (0, vec![t]);
        while let Some(t) = todo.pop() {
            n += 1;
            if n > most {
                break;
            }
            self.ts.each_child(t, &mut |c| todo.push(c));
        }
        n
    }

    /// Whether `q` is the pair `p` again, at another place.
    fn again(&mut self, p: &Pair, q: &Pair) -> bool {
        let depths = (p.under, q.under);
        self.same(p.one, q.one, depths) && self.same(p.other, q.other, depths)
    }

    /// Whether every pair of `pairs` is the first of them again. (So is a first one that is alone, if it mentions no variable
    /// that is bound on the way down to it.)
    fn all_one(&mut self, pairs: &[Pair]) -> bool {
        match pairs.first() {
            Some(first) => pairs.iter().all(|p| self.again(first, p)),
            None => true,
        }
    }

    /// If `t` is headed by a constructor of a type that is shaped like the natural numbers: the type, how many successors `t` begins with,
    /// what stands under them, and whether that is the zero, so that `t` is printed as one numeral (`antt_text::copy::unary_shape`).
    #[expect(
        clippy::disallowed_methods,
        reason = "asked in a run of a group that is refused, for the words of the refusal. If a later run admits the group, the words are dropped; a refusal that is kept has read what this looks at"
    )]
    fn successors(&mut self, t: TmId) -> Option<(DataId, usize, TmId, bool)> {
        let Tm::Con(c, _) = self.ts.get(t) else {
            return None;
        };
        let (zero, suc) = antt_text::copy::unary_shape(self.globals.data(c.data)?)?;
        let [zero, suc] = [zero, suc].map(|con| ConRef { data: c.data, con });
        let (mut n, mut under) = (0, t);
        loop {
            match self.ts.get(under) {
                Tm::Con(k, args) if k == suc && args.len() == 1 && self.look() => {
                    (n, under) = (n + 1, self.ts.arg(args, 0));
                }
                Tm::Con(k, args) => return Some((c.data, n, under, k == zero && args.is_empty())),
                _ => return Some((c.data, n, under, false)),
            }
        }
    }

    /// The places at which `a` and `b`, which stand beneath `under` binders, look unlike, in the order of the text ([`unlike`] has the
    /// rules).
    fn go(&mut self, a: TmId, b: TmId, under: u32) -> Vec<Pair> {
        // ([`Walk::look`] asks this too, but tools/recursion-audit does not see through that helper: so it is asked here by name, first.
        // Here it also stops a walk that runs out of stack at two parts that are one node, which never came to `look`.)
        if self.stack.exhausted() {
            self.cut = true;
        }
        if a == b || !self.look() {
            return Vec::new();
        }
        let whole = || {
            vec![Pair {
                one: a,
                other: b,
                under,
            }]
        };
        // (a numeral is printed as one thing, so it is not taken apart; and successors are passed by a loop: such a term is as deep as
        // a number is large)
        if let (Some((d, m, x, closed)), Some((e, n, y, shut))) =
            (self.successors(a), self.successors(b))
            && d == e
        {
            return match (closed, shut) {
                (true, true) if m == n => Vec::new(),
                (false, false) if m == n => self.go(x, y, under),
                _ => whole(),
            };
        }
        self.apart(a, b, under)
    }

    /// [`Walk::go`] for two terms that are taken apart as any are.
    fn apart(&mut self, a: TmId, b: TmId, under: u32) -> Vec<Pair> {
        let whole = || {
            vec![Pair {
                one: a,
                other: b,
                under,
            }]
        };
        let (xs, ys) = (parts(self.ts, a), parts(self.ts, b));
        let alike = of_one_kind(self.ts, a, b, 0, (0, 0))
            && xs.len() == ys.len()
            && xs.iter().zip(&ys).all(|(x, y)| x.1 == y.1);
        if !alike {
            return whole();
        }
        let call = matches!(self.ts.get(a), Tm::App(..));
        let (mut all, mut unlike_parts) = (Vec::new(), 0usize);
        for (at, ((x, k), (y, _))) in xs.iter().zip(&ys).enumerate() {
            let found = self.go(*x, *y, under + k);
            // (the two heads are themselves unlike. A head that is a call or a projection may instead hold an unlike pair inside it)
            if call && at == 0 && matches!(&found[..], [p] if p.one == *x && p.other == *y) {
                return whole();
            }
            unlike_parts += usize::from(!found.is_empty());
            let room = KEPT.saturating_sub(all.len());
            self.cut |= found.len() > room;
            all.extend(found.into_iter().take(room));
        }
        let function = call && matches!(self.ts.get(xs[0].0), Tm::Def(..) | Tm::Elim(..));
        if function
            && unlike_parts > 1
            && self.size(a, SMALL) + self.size(b, SMALL) <= SMALL
            && !self.all_one(&all)
        {
            return whole();
        }
        all
    }
}

/// The one pair in which `a` and `b` differ. `None`: they look alike; they look unlike in more than one way; the pair mentions a variable
/// that is bound on the way down to it, which has no name that both sides' readers know; or the walk did not see all.
///
/// The two are walked side by side as long as their nodes are of one kind, name one thing and have as many parts. A pair of nodes
/// that do not is an UNLIKE PAIR. Three rules make a pair larger than that, so that it reads as what was written:
/// - A closed numeral of a type shaped like the natural numbers is not taken apart: `3` against `2`, not `1` against `0`.
/// - Two calls whose heads are themselves unlike are one pair: `2 ^ suc n` against `(2 ^ n) * 2`, not `◌^◌` against `◌*◌`.
/// - Two calls of one function, a definition or an eliminator, that are unlike in several arguments are one pair if they are
///   small ([`SMALL`]) and what is unlike beneath them is not one pair over and over: `(i + j) + 0` against `i + j`, not `i + j`
///   against `i`.
///
/// None of the three bears on the argument at the head of this file, which holds however the unlike places are cut out.
pub(in crate::session) fn unlike(
    globals: &Globals,
    stack: StackBudget,
    a: TmId,
    b: TmId,
) -> Option<Unlike> {
    let mut walk = Walk {
        globals,
        ts: globals.terms(),
        stack,
        looked: 0,
        cut: false,
    };
    let pairs = walk.go(a, b, 0);
    let one = walk.all_one(&pairs);
    let first = pairs.first()?;
    (one && !walk.cut).then_some(Unlike {
        one: first.one,
        other: first.other,
        under: first.under as usize,
        places: pairs.len(),
    })
}
