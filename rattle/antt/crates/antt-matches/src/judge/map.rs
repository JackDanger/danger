// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A refusal carried from one family of types to another, for whoever words it (18.2). Nothing is decided here, and no yes is carried.

use super::{Differs, NotBefore};
use crate::sem::{Bound, Derived, FaceKind, SegEntry, Segment, Typed, Types};
use crate::state::{
    Carried, CubeOrigin, Equation, Label, Parts, SlotRow, TargetPath, TargetPlace, TargetStep,
};
use crate::text::{FieldLabel, Labels, PatPlace, PatStep};
use crate::why::{
    Across, Arose, Barred, CallAt, ClauseAt, Column, FaceAt, Failed, Fault, Hypothesis,
    HypothesisOf, Misfit, MutualWhy, NoArgument, Passed, Placed, Pulls, ReachStart, Stuck, StuckAt,
    Why, WhyEntry,
};

/// What each of `T`'s data is among `U`'s.
pub trait Map<T: Types, U: Types> {
    /// a value
    fn v(&mut self, it: &T::V) -> U::V;
    /// a cofibration
    fn cof(&mut self, it: &T::Cof) -> U::Cof;
    /// a data type
    fn sort(&mut self, it: &T::Sort) -> U::Sort;
    /// a constructor
    fn con(&mut self, it: &T::Con) -> U::Con;
    /// a declared record
    fn record(&mut self, it: &T::Record) -> U::Record;
    /// a label
    fn field(&mut self, it: &T::Field) -> U::Field;
    /// something open
    fn meta(&mut self, it: &T::Meta) -> U::Meta;
    /// a place
    fn at(&mut self, it: &T::At) -> U::At;
    /// a level
    fn lv(&mut self, it: &T::Lv) -> U::Lv;
    /// a binder
    fn var(&mut self, it: &T::Var) -> U::Var;
    /// a limit
    fn limit(&mut self, it: &T::Limit) -> U::Limit;
    /// a refusal of the kernel's
    fn kernel(&mut self, it: &T::Kernel) -> U::Kernel;
}

/// A refusal without its context and the nodes above it.
pub struct Taken<T: Types> {
    /// why
    pub why: Why<T>,
    /// the label as it stood
    pub label: Label<T>,
    /// the span of text
    pub at: T::At,
    live: Option<Vec<T::Var>>,
    places: Vec<Placed<T>>,
    hypotheses: Vec<Hypothesis<T>>,
    equations: Vec<(T::Var, T::V)>,
}

impl<T: Types> Taken<T> {
    /// With the context in which it was made.
    pub fn of<H>(it: Failed<T, H>) -> (Taken<T>, H) {
        let (live, places) = (it.live().map(<[_]>::to_vec), it.places().to_vec());
        let (hypotheses, equations) = (it.hypotheses().to_vec(), it.equations().to_vec());
        let (why, label, at, here) = it.into_parts();
        let taken = Taken {
            why,
            label,
            at,
            live,
            places,
            hypotheses,
            equations,
        };
        (taken, here)
    }

    /// The same among `U`'s data.
    pub fn mapped<U: Types>(&self, m: &mut dyn Map<T, U>) -> Taken<U> {
        self.to(m)
    }

    /// As a refusal in this context.
    pub fn failed<H>(self, here: H) -> Failed<T, H> {
        let made = Failed::new(self.why, self.label, self.at, here)
            .placed(self.places)
            .with_hypotheses(self.hypotheses)
            .with_equations(self.equations);
        match self.live {
            Some(live) => made.among(live),
            None => made,
        }
    }
}

trait To<T: Types, U: Types> {
    type To;
    fn to(&self, m: &mut dyn Map<T, U>) -> Self::To;
}

macro_rules! by {
    ($m:ident, same, $x:expr) => {
        $x.clone()
    };
    ($m:ident, it, $x:expr) => {
        $x.to($m)
    };
    ($m:ident, typed, $x:expr) => {
        Typed {
            value: $m.v(&$x.value),
            ty: $m.v(&$x.ty),
        }
    };
    ($m:ident, [$k:tt], $x:expr) => {
        $x.iter().map(|y| by!($m, $k, y)).collect()
    };
    ($m:ident, {$k:tt}, $x:expr) => {
        $x.as_ref().map(|y| by!($m, $k, y))
    };
    ($m:ident, (box $k:tt), $x:expr) => {
        Box::new(by!($m, $k, (&**$x)))
    };
    ($m:ident, (two $k:tt), $x:expr) => {
        $x.each_ref().map(|y| by!($m, $k, y))
    };
    ($m:ident, ($a:tt, $b:tt), $x:expr) => {
        (by!($m, $a, (&$x.0)), by!($m, $b, (&$x.1)))
    };
    ($m:ident, ($a:tt, $b:tt, $c:tt), $x:expr) => {
        (
            by!($m, $a, (&$x.0)),
            by!($m, $b, (&$x.1)),
            by!($m, $c, (&$x.2)),
        )
    };
    ($m:ident, $k:ident, $x:expr) => {
        $m.$k($x)
    };
}

macro_rules! maps {
    ($(struct $s:ident { $($f:ident: $k:tt),* })*
     $(enum $e:ident { $($v:ident $({ $($vf:ident: $vk:tt),* })? $(($($x:ident: $xk:tt),*))?,)* })*) => {
        $(impl<T: Types, U: Types> To<T, U> for $s<T> {
            type To = $s<U>;
            fn to(&self, m: &mut dyn Map<T, U>) -> $s<U> {
                $s { $($f: by!(m, $k, (&self.$f))),* }
            }
        })*
        $(impl<T: Types, U: Types> To<T, U> for $e<T> {
            type To = $e<U>;
            fn to(&self, m: &mut dyn Map<T, U>) -> $e<U> {
                match self {
                    $($e::$v $({ $($vf),* })? $(($($x),*))? =>
                        $e::$v $({ $($vf: by!(m, $vk, $vf)),* })? $(($(by!(m, $xk, $x)),*))?,)*
                }
            }
        })*
    };
}

maps! {
    struct Taken { why: it, label: it, at: at, live: {[var]}, places: [(var, it)], hypotheses: [(var, it)], equations: [(var, v)] }
    struct PatPlace { column: same, path: [it] }
    struct WhyEntry { var: var, slot: same, ty: {v}, kind: same }
    struct ClauseAt { id: same, at: at }
    struct CallAt { id: same, at: at, of: same }
    struct Column { place: it, does: same, barred_by: {it} }
    struct Passed { candidate: it, why: same }
    struct Barred { place: it, bar: same }
    struct Across { from: it, from_barred: same, to: same, to_barred: same }
    struct Pulls { call: it, caller: same, descends: [it] }
    struct FaceAt { cube: it, copy_of: same, face: cof, kind: it }
    struct Stuck { equation: it, constructor: {con}, split: at, arose: it, chosen: {it}, at_a_record: same, solved_whole: [it], at: it }
    struct Equation { ty: v, target: typed, scrutinee: typed, place: {it}, level: lv, later_fields: [it], index: same, put_by: same }
    struct TargetPlace { index: same, path: it }
    struct SlotRow { held: it, own: {var}, implicit: same, parts: it }
    struct Bound { var: var, value: v, ty: v }
    struct Segment { entries: [it] }
    struct Differs { a: v, b: v, at: {v} }
    struct NotBefore { asked_of: same, differs: it, w: var, by: same, last: {var}, copies: it, told: {(it, {it})} }
    enum HypothesisOf {
        Field(a: {it}),
        Below,
    }
    enum Misfit {
        Hidden(a: record, b: [field]),
        NamesAHiddenOne(a: record, b: field),
        Twice(a: it),
        NoSuchField(a: it),
        LeftOut(a: field),
        TakesImplicits(a: field),
    }
    enum Arose {
        Split,
        RecNode,
        Opening(a: [field]),
        LocalElim,
        Statement,
    }
    enum ReachStart {
        Call { call: it, place: it, one_element: same },
        Index(a: it),
        Block,
    }
    enum NoArgument {
        None { rest: v, head: same },
        Dimension,
        Cofibration,
        Proof,
        AtNoDataType { ty: v, head: same },
    }
    enum MutualWhy {
        Signature,
        Parameters(a: it, b: same),
        LevelArguments,
        ParameterKinds { position: same, cannot_be_shared: same },
        Stays(a: it),
        Universes { differs: same, first: same },
    }
    enum StuckAt {
        Stays { entry: it, not_before: (box it) },
        Field { not_before: (box it), near: same },
        LeftOut { entry: it, not_before: (box it) },
        CrossesACube { variable: it, cube: it, to_move: [it] },
        BinderType { not_before: (box it) },
        BinderCrossing { not_before: (box it), near: same },
        ASideMayBecomeAVariable { side: same, could_be: it, part: {typed} },
        NoStep { ty_head: same, target_head: same, scrutinee_head: same, near: same },
    }
    enum Fault {
        KernelRefused { asked: same, state: [it], refusal: kernel },
        StateBroken { invariant: same, state: [it] },
        NoWitness { value: typed, before: var, client: same, part: typed, headed_by: {var} },
        WitnessNames { witness: typed, names: var },
        WitnessDiffers(a: it),
        IllTypedToAJudgment { value: typed, asked: same },
        DerivedLacks { family: sort, wanted: it },
        WalkAndTreeDiffer { clause: it, case: (box it), tree_refutes: same },
        LeafDiffers { differs: it, name: same },
        NothingStopped,
    }
    enum Why {
        Arity { clauses: [it], counts: same, declared: {(same, v)} },
        TooFewDimensions { clauses: [it], writes: same, dimensions: same, left: v },
        NonLinear { variable: same, places: [at] },
        Scope { named: same, place: at },
        Overlap { clauses: [it], names: [(same, v, same)], whole_from: same },
        CoversNothing { clause: it },
        NotExactSplit { column: same, with_a_constructor: [it], with_a_variable: [it], with_a_tuple: [it] },
        WrongConstructor { candidates: [con], place: at, family: sort, ty: v },
        ConstructorOfTwoTypes { candidates: (two con), place: at },
        ConstructorArity { constructor: con, found: same, fields: same, dimensions: same, place: at },
        NoSuchField { constructor: con, name: at, place: at },
        FieldNamedAgain { constructor: con, field: same, name: at, place: at },
        NamedOutOfOrder { constructor: con, name: at, place: at, too_late: same },
        Inaccessible { slot: typed, pattern: at },
        MissingCase { state: [it], absurd: same },
        CaseLeftOut { family: sort, left_out: [con] },
        Unreachable { clause: it, case: (box it), refuted_by: {(box it)}, step: same, dropped_by: [typed] },
        NotData { x: {it}, scrutinee: typed, pattern: at, head: same },
        ExpectedRecord { x: {it}, slot: typed, pattern: at, head: same, labeled: same },
        LabelsDoNotFit { slot: typed, pattern: at, fields: [field], misfit: it },
        ArgumentOfACallAtNoRecord { call: it, value: typed, head: same },
        TupleArity { x: {it}, slot: typed, pattern: at, found: same, wanted: same },
        GoalIsAPretype { goal: v, node: same },
        StaysOver { entry: it, not_before: (box it) },
        SplitInsideACube { x: it, cube: it, face: cof, kind: it },
        PatternAtAPretype { pattern: at, entry: it },
        NotDesigned { entry: {it}, what: same },
        Stuck(a: (box it)),
        NotStructural { call: it, columns: [it], passed: [it], bound_by_a_local_elim: same },
        NoBelow { call: it, pattern: at, depth: same, family: sort, closed_by: same },
        ParametersInTheReach { y: it, first_of_the_reach: it, starts_there_for: it, parameter: same, not_before: (box it) },
        ReachNotMovable { starts_there_for: it, y: it, first_of_the_reach: it, entry: it },
        IndexLeaf { y: it, path: it, leaf: typed },
        CallHasNoHead { call: it, path: it, value: typed, wanted: con },
        CallDiffers { call: it, place: it, differs: it, blank: same, above: same },
        CallsEquationFails { call: it, position: same, type_at: {it}, differs: it, to_write_out: same },
        NoRecursionVariable { member: same, barred: [it], calls: same, called: same },
        NoChoiceServes { calls: [it] },
        MutualBlock { members: same, variables: [it], which: it },
        NoExpectedType,
        GoalIsNoFunction { goal: v, head: same },
        GoalHasNoArgument { goal: v, lacks: it },
        HypothesisOnANestedPattern { named: same, pattern: at },
        HypothesisOfNoRecursiveField { named: same, field: it },
        HypothesisWhereNoMotiveIsWritten { named: same, field: it },
        HypothesisBlank { call: it, column: same, field: typed, wanted: v },
        ClauseNotConfirmed { clause: it, over: [it], left: v, right: v, ty: v },
        FaceNotMet { at: it, differs: it, entries: [it] },
        WaitsOn { meta: meta, asked: same, values: [typed], under: {cof} },
        Limit { limit: limit, asked: same, stage: same },
        RestsOn { sort: sort, wanted: it, asked: same },
        Internal(a: it),
        RefusedOutside,
    }
    enum CubeOrigin {
        Constructor(a: con),
        Goal,
        Argument,
    }
    enum TargetStep {
        Con(a: con, b: same),
        Field(a: field),
    }
    enum Parts {
        Whole,
        Con(a: con, b: same),
        Tuple(a: same, b: it),
    }
    enum SegEntry {
        Variable(a: it),
        Cube(a: [(var, v)]),
    }
    enum Derived {
        NoConfusion,
        NoConfusionAt(a: con),
        Ap(a: con),
        Below,
        RecBelow,
    }
    enum FaceKind {
        Neighbor(a: con),
        Hypothesis,
        Composite,
        Coercion,
        Goal,
    }
    enum PatStep {
        Con(a: con, b: same),
        Tuple(a: same, b: it),
    }
    enum FieldLabel {
        Place(a: same),
        Word(a: field),
    }
}

impl<T: Types, U: Types> To<T, U> for TargetPath<T> {
    type To = TargetPath<U>;
    fn to(&self, m: &mut dyn Map<T, U>) -> TargetPath<U> {
        (self.steps().iter()).fold(TargetPath::empty(), |path, step| path.then(step.to(m)))
    }
}

impl<T: Types, U: Types> To<T, U> for Labels<T> {
    type To = Labels<U>;
    fn to(&self, m: &mut dyn Map<T, U>) -> Labels<U> {
        let labels = match self.written() {
            Some(written) => by!(m, [(it, at)], written),
            None => Labels::places(),
        };
        labels.with_a_rest(self.rest())
    }
}

impl<T: Types, U: Types> To<T, U> for Carried<T> {
    type To = Carried<U>;
    fn to(&self, m: &mut dyn Map<T, U>) -> Carried<U> {
        let (value, ty) = self.as_held();
        Carried::as_it_stood(m.v(&value), by!(m, { v }, ty))
    }
}

impl<T: Types, U: Types> To<T, U> for Label<T> {
    type To = Label<U>;
    fn to(&self, m: &mut dyn Map<T, U>) -> Label<U> {
        Label {
            form: self.form,
            columns: self.columns.clone(),
            rows: by!(m, [it], self.rows),
            trail: Vec::new(),
            plain: by!(m, [var], self.plain),
            reached: self.reached,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::text::Form;

    struct Numbers;
    impl Types for Numbers {
        type V = u32;
        type Cof = u32;
        type Sort = u32;
        type Con = u32;
        type Record = u32;
        type Field = u32;
        type Meta = u32;
        type At = u32;
        type Clo = u32;
        type Lv = u32;
        type Tm = u32;
        type Var = u32;
        type Limit = u32;
        type Kernel = u32;
    }

    struct Next;
    macro_rules! next {
        ($($f:ident $by:literal)*) => { $(fn $f(&mut self, it: &u32) -> u32 { it + $by })* };
    }
    impl Map<Numbers, Numbers> for Next {
        next!(v 1 cof 2 sort 3 con 4 record 5 field 6 meta 7 at 8 lv 9 var 10 limit 11 kernel 12);
    }

    #[test]
    fn each_datum_goes_by_its_own_kind() {
        let why = Why::WrongConstructor {
            candidates: vec![0, 100],
            place: 0,
            family: 0,
            ty: 0,
        };
        let place = PatPlace::column(1).then(PatStep::Con(0, 2));
        let failed = Failed::<Numbers, _>::new(why, Label::empty(Form::Clauses), 0, "here")
            .among(vec![0])
            .placed(vec![(0, place)]);
        let (taken, here) = Taken::of(failed);
        let made = taken.mapped(&mut Next).failed(here);
        assert_eq!(made.live(), Some(&[10][..]));
        assert!(matches!(made.places(), [(10, it)] if matches!(it.path[..], [PatStep::Con(4, 2)])));
        let (why, _, at, here) = made.into_parts();
        assert_eq!((at, here), (8, "here"));
        assert!(
            matches!(why, Why::WrongConstructor { candidates, place: 8, family: 3, ty: 1 }
            if candidates == [4, 104])
        );
    }
}
