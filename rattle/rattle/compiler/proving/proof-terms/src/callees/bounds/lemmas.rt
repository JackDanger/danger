// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! That an impl keeps a default guarantee or an allowance, proved once for each call.
//!
//! Each method of an impl rests on that impl's bounds. An impl that is reached again gets a lemma, or
//! else a proof would grow exponentially with the depth of a type.

use crate::builder::Builder;
use crate::callees::bounds::allowances::{by_allowance_or, for_other_operations};
use crate::terms::expr::{Binder, Expr, Exprs, Hole, Node, plus};
use crate::terms::instances::Type;

#[derive(Clone, Copy, PartialEq)]
#[total]
pub(super) enum Guarantee {
    Ends,
    NeverPanics,
    /// Apart from panics, it does only what the function may.
    KeepsAllowance,
}

/// An impl's witness, whose methods are being visited.
#[derive(Drop)]
struct Begun<'a> {
    witness: Type<'a>,
    below: Below,
}

/// What a proof has come to so far.
#[derive(Clone, Copy)]
struct Below {
    method_count: u32,
    needs_own_bound: bool,
    /// What an opened `dyn` promises can't be stated apart from the call.
    needs_promise: bool,
}

const NOTHING: Below = Below {
    method_count: 0,
    needs_own_bound: false,
    needs_promise: false,
};

#[derive(Drop)]
struct Ended<'a> {
    begun: Begun<'a>,
    proof: Expr<'a>,
    /// What each use has in place of the proof.
    cited: Hole,
    is_reused: bool,
}

#[derive(Drop)]
pub(super) struct Lemmas<'a> {
    guarantee: Guarantee,
    /// The `this-call` of the callee's guarantee.
    pub(super) call: Expr<'a>,
    /// Each is reached from the one before it.
    begun: Vec<Begun<'a>>,
    /// Each cites only earlier ones.
    ended: Vec<Ended<'a>>,
}

impl Guarantee {
    /// A trait's definition, and what joins those of several bounds.
    fn parts(self) -> (&'static str, &'static str) {
        match self {
            Guarantee::Ends => ("AlwaysEnds", "AllOf"),
            Guarantee::NeverPanics => ("MayPanic", "AnyOf"),
            Guarantee::KeepsAllowance => ("MayDo", "any_among"),
        }
    }

    /// Binds the variables that a proof starts from.
    fn from_premises<'a>(self, x: &'a Exprs, proof: Expr<'a>) -> Expr<'a> {
        match self {
            Guarantee::Ends => x.function(&["total"], proof),
            Guarantee::NeverPanics => x.function(&["cause"], proof),
            Guarantee::KeepsAllowance => for_other_operations(x, proof),
        }
    }
}

impl<'a> Lemmas<'a> {
    pub(super) fn new(guarantee: Guarantee, call: Expr<'a>) -> Self {
        Lemmas {
            guarantee,
            call,
            begun: Vec::new(),
            ended: Vec::new(),
        }
    }

    pub(super) fn begin(&mut self, witness: &Type<'a>) {
        self.begun.push(Begun {
            witness: witness.clone(),
            below: NOTHING,
        });
    }

    pub(super) fn note_method(&mut self) {
        self.add(Below {
            method_count: 1,
            ..NOTHING
        });
    }

    pub(super) fn note_own_bound(&mut self) {
        self.add(Below {
            needs_own_bound: true,
            ..NOTHING
        });
    }

    pub(super) fn note_promise(&mut self) {
        self.add(Below {
            needs_promise: true,
            ..NOTHING
        });
    }

    fn add(&mut self, more: Below) {
        if let Some(latest) = self.begun.last_mut() {
            let below = latest.below;
            latest.below = Below {
                method_count: plus(below.method_count, more.method_count),
                needs_own_bound: below.needs_own_bound || more.needs_own_bound,
                needs_promise: below.needs_promise || more.needs_promise,
            };
        }
    }

    /// Takes the proof about the latest witness, and gives what cites it.
    pub(super) fn end(&mut self, x: &'a Exprs, proof: Expr<'a>) -> Expr<'a> {
        let Some(begun) = self.begun.pop() else {
            return proof;
        };
        let (below, cited) = (begun.below, x.hole());
        self.ended.push(Ended {
            begun,
            proof,
            cited,
            is_reused: false,
        });
        self.add(below);
        x.at(cited)
    }
}

/// A lemma holds of any call, and binds this. Outside the lemmas it stands for the callee's call.
fn call_binder<'a>(x: &'a Exprs) -> Binder<'a> {
    x.common("any-call")
}

pub(super) fn any_call<'a>(x: &'a Exprs) -> Expr<'a> {
    x.bound(call_binder(x))
}

impl<'a> Builder<'a> {
    /// What cites the proof about this witness, if there is one already.
    pub(super) fn cite_lemma(
        &self,
        lemmas: &mut Lemmas<'a>,
        witness: &Type<'a>,
    ) -> Option<Expr<'a>> {
        let mut found = None;
        for it in &mut lemmas.ended {
            if self.is_same_type(&it.begun.witness, witness) {
                it.is_reused = true;
                found = Some((it.cited, it.begun.below));
                break;
            }
        }
        let (cited, below) = found?;
        lemmas.add(Below {
            method_count: 1,
            ..below
        });
        Some(self.exprs.at(cited))
    }

    /// Puts the lemmas around the proof that cites them. A proof with one use or one method stays in place.
    pub(super) fn with_lemmas(&mut self, lemmas: &Lemmas<'a>, mut whole: Expr<'a>) -> Expr<'a> {
        let (x, guarantee) = (self.exprs, lemmas.guarantee);
        for it in lemmas.ended.iter().rev() {
            if it.is_reused
                && it.begun.below.method_count > 1
                && !it.begun.below.needs_promise
                && let Some(claim) = self.lemma_claim(guarantee, &it.begun)
            {
                let binder = x.fresh("kept");
                let proof = x.lambda(call_binder(x), guarantee.from_premises(x, it.proof));
                let lemma = x.call("as_typed", &[claim, proof]);
                x.fill(it.cited, used(x, guarantee, &it.begun, binder));
                whole = x.add(Node::Let(binder, lemma, whole));
            } else {
                x.fill(it.cited, it.proof);
            }
        }
        x.add(Node::Given(call_binder(x), lemmas.call, whole))
    }

    fn lemma_claim(&mut self, guarantee: Guarantee, begun: &Begun<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        let of_impl = self.claim_of_methods(guarantee, &begun.witness)?;
        let mut each = Vec::new();
        if begun.below.needs_own_bound {
            let own = self.itself();
            for witness in &self.witnesses_of(&own)? {
                each.push(self.claim_of_methods(guarantee, witness)?);
            }
        }
        let join = self.import(&statements::logic(guarantee.parts().1), &[]);
        let of_own = x.apply(join, &[x.list(&each)]);
        let claim = match guarantee {
            Guarantee::Ends => x.arrow(of_own, of_impl),
            Guarantee::NeverPanics => x.arrow(of_impl, of_own),
            Guarantee::KeepsAllowance => x.call(
                "DoesNoOther",
                &[of_impl, self.allowed_with(of_own)],
            ),
        };
        Some(x.pi(call_binder(x), x.library("ThisCall"), claim))
    }

    /// What a contract says of the witness's methods.
    fn claim_of_methods(&self, guarantee: Guarantee, witness: &Type<'a>) -> Option<Expr<'a>> {
        let (x, part) = (self.exprs, guarantee.parts().0);
        let name = match self.unassumed_of(witness).first() {
            Some(first) => format!("{part}-before-{}", first.item().name()),
            None => String::from(part),
        };
        let summary = self.cite_of_members(witness, &name)?;
        Some(x.apply(summary, &[any_call(x)]))
    }
}

fn used<'a>(x: &'a Exprs, guarantee: Guarantee, begun: &Begun<'a>, lemma: Binder<'a>) -> Expr<'a> {
    let at_call = x.apply(x.bound(lemma), &[any_call(x)]);
    let (needs_own_bound, cause) = (begun.below.needs_own_bound, x.the("cause"));
    match guarantee {
        Guarantee::Ends if needs_own_bound => x.apply(at_call, &[x.the("total")]),
        Guarantee::Ends => x.apply(at_call, &[x.unit()]),
        Guarantee::NeverPanics if needs_own_bound => x.apply(at_call, &[cause]),
        Guarantee::NeverPanics => x.call("from_never", &[x.apply(at_call, &[cause])]),
        Guarantee::KeepsAllowance => {
            let does = x.apply(at_call, &[x.the("operation"), x.the("is_other"), cause]);
            let by_own_bounds = if needs_own_bound { "inr" } else { "from_never" };
            by_allowance_or(x, does, x.call(by_own_bounds, &[cause]))
        }
    }
}
