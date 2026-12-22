// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a read-back of values and the printers of its terms have in common.

use antt_terms::published::Items;
use antt_terms::syntax::{Terms, Tm, TmId};

/// How many steps the read-back of one value for a refusal's message is granted. A value that needs more is not shown. The bound is needed
/// because read-back walks a shared part once for each mention: a value of forty shared nodes can take 2⁴⁰ steps.
pub const SHOWN_STEPS: u64 = 65_536;

/// Once a clause of a function has been taken, its recursive call is the eliminator's induction hypothesis, and a match that is left over is a stuck eliminator. Neither has a name.
/// A hypothesis at a constructor runs wherever it is read, under binders too, so written out it can double with each constructor. So a reading that leaves definitions folded
/// writes such a hypothesis as the function's call, if it is still a function, and so a stuck eliminator whose cases name one.
///
/// This is the table that a session carries for that (`Globals::carrying`). It maps a motive, with a digest of the eliminator's own arguments if the reader has one, to a call, but only where the call unfolds wherever
/// it stands and [`EliminatorOf::holds_no_more`].
#[allow(clippy::type_complexity)]
pub struct CallsTold(
    pub Box<dyn Fn(&Terms, Items<'_>, (TmId, Option<u64>)) -> Option<EliminatorOf> + Send + Sync>,
);

/// How a definition is a function by cases.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ByCases {
    /// its body computes to its eliminator
    Plainly,
    /// its body hands a step that holds the eliminator to the data type's `rec_below`: it recurses two constructors down
    ThroughAMemo,
}

/// An eliminator in a function's body: its own, or one inside a case. A stuck eliminator's motive is a closure over that body's term, whose environment
/// holds what the function was called with. A hypothesis or a Kan operation goes on with the same closure, so the environment is out of date for
/// what the eliminator is applied to and for what hangs on that.
#[derive(Clone, Debug)]
pub struct EliminatorOf {
    pub function: antt_terms::syntax::DefId,
    /// how many entries the motive's environment has
    pub env: u32,
    /// how many arguments the eliminator takes after what it eliminates
    pub after: u32,
    /// The arguments of the function's call that the stuck eliminator is, as steps that each put one term on a stack. What is left there at the
    /// end are the arguments, the first at the bottom.
    pub args: Vec<ArgumentFrom>,
    /// The call is only PROPOSED: nothing has been argued from the function's body. It is shown only where the evaluator finds that it computes to the stuck value.
    pub proposed: bool,
    /// For each of `args`, whether nothing has been argued of its type. If any is marked, the call is shown only if its values are found to have the declared types.
    /// Empty: the call was argued, or proposed where no type can move.
    pub unsure: Vec<bool>,
    /// The call is not only proposed, and holds nothing that the eliminator's own text does not name: each argument from the environment is named there, or is a field whose hypothesis is.
    /// (To compute the cases can still drop what they name.)
    pub holds_no_more: bool,
    /// of each hypothesis that the eliminator's text names, where it and its field stand in the environment
    pub recurses_on: Vec<(u32, u32)>,
}

/// Where an argument of an [`EliminatorOf`]'s call, or a part of one, is found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgumentFrom {
    /// in the environment of the motive, counted from the outermost
    Env(u32),
    /// what the eliminator is stuck on
    StuckOn,
    /// among the arguments that the stuck eliminator is applied to, counted from the first
    After(u32),
    /// a constructor at as many fields, which are the last terms on the stack
    Con(antt_terms::syntax::ConRef, u32),
}

/// A call that has come to a stuck eliminator that the match would not show as a call, or a pattern's call that has come to constructors. It stands written in the value, or is read off the eliminator's closure.
#[derive(Clone, Copy, Debug)]
pub struct WrittenCall {
    /// what the call has come to: a part of the term that was read
    pub computed: TmId,
    /// The call: a definition applied to arguments. One that `computed` holds too, or that is stuck itself, is read as the rest of the value is,
    /// and any other as it was written, but for a pattern's call, whose arguments are all computed. It is a term of the context in which `computed` stands, and no part of the term that was read.
    pub call: TmId,
    /// what the outermost eliminator that waits in `computed` is stuck on: a part of `computed`; none for constructors
    pub stuck_on: Option<TmId>,
    /// how many variables the context has in which the three stand
    pub depth: u32,
}

/// Hashes what the node `t` holds beside its children and the name of its binder.
pub fn hash_the_node(ts: &antt_terms::syntax::Terms, t: TmId, h: &mut impl std::hash::Hasher) {
    use std::hash::Hash;
    let node = ts.get(t);
    std::mem::discriminant(&node).hash(h);
    match node {
        Tm::Var(i) => i.hash(h),
        Tm::Type(l) => l.hash(h),
        Tm::Lit(l) => l.hash(h),
        Tm::Def(d, _) | Tm::CofSym(d) => d.hash(h),
        Tm::DataTy(s, _) | Tm::Elim(s, _) => s.hash(h),
        Tm::Con(c, _) | Tm::PathCon(c, _) => c.hash(h),
        Tm::RecordTy(r, _) => r.hash(h),
        Tm::Proj(_, f) => f.hash(h),
        Tm::Rec(fs) | Tm::RecTy(fs) => (0..fs.len()).for_each(|j| ts.field(fs, j).0.hash(h)),
        _ => {}
    }
    if let Tm::Def(_, ls)
    | Tm::DataTy(_, ls)
    | Tm::Elim(_, ls)
    | Tm::PathCon(_, ls)
    | Tm::RecordTy(_, ls) = node
    {
        (0..ls.len()).for_each(|j| ts.level_arg_id(ls, j).hash(h));
    }
}

/// Where a value stands whose computed form is shown.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Stands {
    /// a goal's type, the result of a Π that stands so, or a component of a Σ or a record type that stands so
    AsAGoal,
    /// the type of a field or of a hypothesis that is too wide for its line, or the result of a Π that stands so: rule 4 applies to it, and not to its components
    AsAHypothesis,
    /// anywhere else, and the type of a hypothesis that fits its line: rule 4 does not apply
    Inside,
}

/// The line of a `tcoe` that is written `X p̄`, if `applied` begins with the name of a data type.
pub fn spec_of(ts: &Terms, mut applied: TmId) -> Option<TmId> {
    let mut parts = Vec::new();
    while let Tm::App(f, p) = ts.get(applied) {
        parts.push(p);
        applied = f;
    }
    parts.push(applied);
    parts.reverse();
    matches!(ts.get(applied), Tm::DataTy(..)).then(|| ts.add(Tm::Spec(ts.args(&parts))))
}

/// The term `X p̄` for the line of a `tcoe` whose parts are `run`.
pub fn spec_as_a_term(ts: &Terms, run: antt_terms::syntax::Args) -> TmId {
    let parts = ts.arg_vec(run);
    (parts[1..].iter()).fold(parts[0], |f, &p| ts.add(Tm::App(f, p)))
}
