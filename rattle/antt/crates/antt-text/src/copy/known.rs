// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of the parts of a term that is being copied, as far as the declared types tell them.
//!
//! antt reads some forms by the type that it holds them against, and a kernel term states few types. So the walk follows the types beside the term, as a
//! bidirectional checker does. Only heads are computed ([`Walk::shape`]), by the kernel's own rules: a λ that is applied, a variable for which a term was put in or
//! that a `let` of the term binds, a `let`, a definition that unfolds, a V type at an end of its dimension, a path at dimensions that make a face of its type true,
//! a system at a face that holds, a field of what comes to a record literal or a tuple, an eliminator at a constructor or a native literal.
//! Whatever else stands at a head is stuck, and the type counts as not known. So of a well-typed term an answer may be missing, and is never wrong.

use super::{Names, Part, Referent, TypeHead, Walk};
use antt_terms::syntax::{ConRef, DefId, Fields, Ix, LitId, Name, RecordId, SortRef, Tm, TmId};

/// What stands for the free variables of a term, the innermost first: the index, plus one, of its first cell in [`Walk::put_in`], and 0 for the empty list. A
/// variable past the end belongs to the context in which the term was met. Which binder of that context it is, is known if the list says how many were
/// open there ([`PutIn::Met`]); past the end of the empty list nothing is known of it. (An index and not an `Rc`: a list can be as long as
/// the term is deep, and dropping a linked list recurses that deep, where running out of stack can't be reported.)
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(super) struct Env(u32);

/// What the head of a type is eliminated by, while that head is computed ([`Walk::shape`]).
#[derive(Clone, Copy)]
enum Frame {
    /// it is applied to an argument or a dimension: what that is, if it is known
    To(Option<Closed>),
    /// this field of it is taken
    Field(Name),
}

/// A cell of such a list.
#[derive(Clone, Copy)]
pub(super) enum PutIn {
    /// what stands for the variable, if that is known, and the list for the variables further out
    For { what: Option<Closed>, rest: Env },
    /// The list ends here. The term was met under `open` names ([`Walk::met`]), so its next variable is the binder at the position `open - 1`.
    Met { open: usize },
}

/// What a variable of a term is, under an [`Env`].
enum Variable {
    /// this was put in for it
    Is(Closed),
    /// the binder at this position among the names
    At(usize),
}

/// A term with what stands for its free variables.
#[derive(Clone, Copy, Debug)]
pub(super) struct Closed(pub(super) TmId, pub(super) Env);

impl Closed {
    /// `t` with nothing known of its variables. (A part of the term that is being copied says
    /// where it was met: [`Walk::met`].)
    pub(super) fn with_nothing_known(t: TmId) -> Closed {
        Closed(t, Env::default())
    }
}

/// A type, as far as it is known.
#[derive(Clone, Copy, Debug)]
pub(super) enum Known {
    Whole(Closed),
    /// all that a caller knows of the type of a variable of the scope ([`super::Variables::record`])
    Headed(TypeHead),
}

/// A type whose head has been computed ([`Walk::shape`]), or the constructor or the literal that an eliminator's scrutinee comes to.
pub(super) enum Shape {
    /// `(x : A) → B`: `x`, `A`, and `B`, in which the variable 0 is `x`
    Pi(Name, Closed, Closed),
    /// an instance of a declared record, at these parameters, as far as they are known
    Record(RecordId, Vec<Option<Closed>>),
    /// a record type that is written out in place, such as a tuple's: field `k` stands under the fields before it
    Fields(Fields, Env),
    /// an instance of a data type, at these parameters and then these indices
    Data(SortRef, Vec<Option<Closed>>),
    /// an extension type: what stands under its first dimension, which is the variable 0 there
    Ext(Closed),
    /// no type: a point constructor at these fields, which is what an eliminator on the way asks for
    Con(ConRef, Vec<Option<Closed>>),
    /// no type: a native extension's literal, which stands for a constructor's term ([`Walk::peeled`])
    Literal(LitId),
}

/// How many steps [`Walk::shape`] takes before it gives up, which bounds what a print costs. A type that needs more counts as not known.
const STEPS: usize = 256;

impl Walk<'_, '_> {
    /// `env` with `what` for one more variable, the innermost.
    fn with(&self, env: Env, what: Option<Closed>) -> Env {
        let mut cells = self.put_in.borrow_mut();
        cells.push(PutIn::For { what, rest: env });
        Env(cells.len() as u32)
    }

    /// The list for a term that is met under `open` names, with nothing put in. (One cell serves every term that is met at one depth in a row.)
    pub(super) fn met_under(&self, open: usize) -> Env {
        if let (at, env) = self.last_met.get()
            && at == open
            && env != Env::default()
        {
            return env;
        }
        let mut cells = self.put_in.borrow_mut();
        cells.push(PutIn::Met { open });
        let env = Env(cells.len() as u32);
        self.last_met.set((open, env));
        env
    }

    /// `t`, a part of the term that is being copied, which stands under `names`. It is asked about only while the binders that are open now stay open.
    pub(super) fn met(&self, names: &Names, t: TmId) -> Closed {
        Closed(t, self.met_under(names.len()))
    }

    /// `body`, which stands under `names`, the last of which is a dimension, taken at `end` of that dimension (`Tm::I0` or `Tm::I1`).
    pub(super) fn at_an_end(&self, names: &Names, body: TmId, end: Tm) -> Known {
        let outside = self.met_under(names.len() - 1);
        let end = Closed::with_nothing_known(self.ts.add(end));
        Known::Whole(Closed(body, self.with(outside, Some(end))))
    }

    /// The type line `line`, which stands under `names`, at the dimension `r`, which stands there too. `None` if it is no binder.
    pub(super) fn line_at(&self, names: &Names, line: TmId, r: TmId) -> Option<Known> {
        self.line_in(self.met_under(names.len()), line, r)
    }

    /// [`Self::line_at`] for a line and a dimension under `env`.
    fn line_in(&self, env: Env, line: TmId, r: TmId) -> Option<Known> {
        let Tm::Bind(_, body) = self.ts.get(line) else {
            return None;
        };
        let at_r = self.with(env, Some(Closed(r, env)));
        Some(Known::Whole(Closed(body, at_r)))
    }

    /// `env` with each of `what` in turn, the last of them the innermost.
    fn with_all(&self, env: Env, what: impl IntoIterator<Item = Option<Closed>>) -> Env {
        what.into_iter().fold(env, |env, what| self.with(env, what))
    }

    /// What the variable `i` is under `env`, if anything is known of it.
    fn variable(&self, mut env: Env, mut i: u32) -> Option<Variable> {
        let cells = self.put_in.borrow();
        loop {
            match *cells.get(env.0.checked_sub(1)? as usize)? {
                PutIn::For { what, .. } if i == 0 => return what.map(Variable::Is),
                PutIn::For { rest, .. } => (env, i) = (rest, i - 1),
                PutIn::Met { open } => return open.checked_sub(1 + i as usize).map(Variable::At),
            }
        }
    }

    /// Whether `ty`, the type of a value of the constructor `c`, has for its first levels and parameters those of the blocks that declare it and that the place lies in. `None`: it is not known.
    pub(super) fn at_the_blocks(&self, ty: Option<Known>, c: ConRef) -> Option<bool> {
        let Shape::Data(sort, given) = self.shape(ty?)? else {
            return None;
        };
        let (levels, variables) = self.of.silent.as_ref()?(Referent::Sort(sort));
        let own = |(k, mut it): (usize, Option<Closed>)| loop {
            let Closed(t, env) = it?;
            let Tm::Var(i) = self.ts.get(t) else {
                return Some(false);
            };
            match self.variable(env, i.0)? {
                Variable::Is(what) => it = Some(what),
                Variable::At(position) => return Some(position == self.floor + k),
            }
        };
        let level = |j: u32| {
            let given = self.ts.level_arg(self.levels_met.get()?, j as usize);
            Some(given == super::own_level(&self.of.level_bounds, j))
        };
        let given = given.into_iter().take(variables as usize).enumerate();
        let all = Vec::from_iter(given.map(own).chain((0..levels).map(level)));
        match sort.data == c.data && !all.contains(&Some(false)) {
            true => (!all.contains(&None)).then_some(true),
            false => Some(false),
        }
    }

    /// Whether a term under `env` is a part of what is being copied or of its context, so that its levels are the place's.
    fn was_met(&self, mut env: Env) -> bool {
        let cells = self.put_in.borrow();
        while let Some(cell) = env.0.checked_sub(1).map(|at| cells[at as usize]) {
            match cell {
                PutIn::For { rest, .. } => env = rest,
                PutIn::Met { .. } => return true,
            }
        }
        false
    }

    /// What stands for the variable `i` under `env`: what was put in for it, or the value of the `let` of the term that binds it ([`Walk::defined`]).
    fn put_in_for(&self, env: Env, i: u32) -> Option<Closed> {
        match self.variable(env, i)? {
            Variable::Is(what) => Some(what),
            Variable::At(position) => self.defined_at(position),
        }
    }

    /// The value of the binder at `position`, if that is an open `let` of the term.
    fn defined_at(&self, position: usize) -> Option<Closed> {
        let k = (self.defined).binary_search_by_key(&position, |(at, _)| *at);
        k.ok().map(|k| self.defined[k].1)
    }

    /// Which end of the interval the dimension `r` is, if it is one, in itself or under the faces around the walk ([`Walk::at_ends`]): `false` for 0.
    fn end(&self, Closed(mut r, mut env): Closed) -> Option<bool> {
        loop {
            match self.ts.get(r) {
                Tm::I0 => return Some(false),
                Tm::I1 => return Some(true),
                Tm::Var(i) => match self.variable(env, i.0)? {
                    Variable::Is(what) => Closed(r, env) = what,
                    // (the innermost face that speaks of it: under a true face no two disagree)
                    Variable::At(position) => {
                        let set = self.at_ends.iter().rev().find(|(at, _)| *at == position);
                        return set.map(|(_, end)| *end);
                    }
                },
                _ => return None,
            }
        }
    }

    /// Whether the cofibration `phi` is seen to hold, by its `∧`s and `∨`s: a `⊤` holds, and an equation between two dimensions that are the same end. Of whatever else stands in
    /// it nothing is seen. (No recursion: a formula can be as deep as a text is long. And it can be a graph.)
    fn holds(&self, Closed(phi, env): Closed) -> bool {
        enum Next {
            Look(TmId),
            Join(TmId),
        }
        let (mut next, mut seen) = (vec![Next::Look(phi)], Vec::new());
        let mut known = crate::hashed::Map::<TmId, bool>::default();
        while let Some(step) = next.pop() {
            let holds = match step {
                Next::Look(p) => match self.ts.get(p) {
                    _ if let Some(&it) = known.get(&p) => it,
                    Tm::CofAnd(a, b) | Tm::CofOr(a, b) => {
                        next.extend([Next::Join(p), Next::Look(a), Next::Look(b)]);
                        continue;
                    }
                    Tm::CofTop => true,
                    Tm::CofEq(r, s) => {
                        let ends = (self.end(Closed(r, env)), self.end(Closed(s, env)));
                        matches!(ends, (Some(r), Some(s)) if r == s)
                    }
                    _ => false,
                },
                // (both are taken off, whatever the first says)
                Next::Join(whole) => {
                    let (p, q) = (seen.pop() == Some(true), seen.pop() == Some(true));
                    let it = match self.ts.get(whole) {
                        Tm::CofAnd(..) => p && q,
                        _ => p || q,
                    };
                    known.insert(whole, it);
                    it
                }
            };
            seen.push(holds);
        }
        seen.pop() == Some(true)
    }

    /// A stuck term of the type `ty` is applied to `args` and projected by them, the first of them last. If, on the way along them, the dimensions that a path is applied to make a face of its
    /// type's boundary true, the whole computes to what stands at that face, applied to the arguments that `args` then still holds. Nothing is looked
    /// at unless an argument is an end of the interval: an equation is seen to hold only between two ends.
    fn at_a_face(
        &self,
        ty: impl FnOnce() -> Option<Known>,
        args: &mut Vec<Frame>,
        steps: &mut usize,
    ) -> Option<Closed> {
        let ts = self.ts;
        let an_end = |frame: &Frame| matches!(frame, Frame::To(Some(u)) if self.end(*u).is_some());
        if !args.iter().any(an_end) {
            return None;
        }
        let mut ty = ty()?;
        while let Some(frame) = args.pop() {
            let u = match frame {
                Frame::To(u) => u,
                // (a field of a stuck value has the type that the value's type gives it; of the fields before it nothing is known here)
                Frame::Field(f) => {
                    ty = self.field_within(ty, f, &|_| None, steps)?.0;
                    continue;
                }
            };
            let (b, env) = match self.shape_within(ty, steps)? {
                Shape::Pi(_, _, Closed(b, env)) => (b, self.with(env, u)),
                Shape::Ext(Closed(mut b, mut env)) => {
                    env = self.with(env, u);
                    while let Tm::Ext(_, inner) = ts.get(b) {
                        let Frame::To(u) = args.pop()? else {
                            return None;
                        };
                        (b, env) = (inner, self.with(env, u));
                    }
                    let Tm::ExtBody(a, boundary) = ts.get(b) else {
                        return None;
                    };
                    if let Tm::Sys(faces) = ts.get(boundary) {
                        let faces = ts.arg_vec(faces);
                        let holds = |face: &&[TmId; 2]| self.holds(Closed(face[0], env));
                        if let Some(face) = faces.as_chunks::<2>().0.iter().find(holds) {
                            return Some(Closed(face[1], env));
                        }
                    }
                    (a, env)
                }
                _ => return None,
            };
            ty = Known::Whole(Closed(b, env));
        }
        None
    }

    /// The type `ty` with its head computed, if it comes to one of [`Shape`]'s forms. A definition is seen through if it unfolds everywhere
    /// ([`super::Copier::reading_definitions`]), or the caller sees through seals ([`super::Copier::seeing_through_seals`]). A
    /// subtype `A [ φ ↦ u ]` counts as its `A`: antt puts `in_s` and `out_s` in itself. Never inlined: [`Walk::go`]'s frame is paid once for each level of a term.
    #[inline(never)]
    pub(super) fn shape(&self, ty: Known) -> Option<Shape> {
        self.shape_within(ty, &mut { STEPS })
    }

    /// [`Self::shape`] in at most `steps` steps, which it counts down. The types that it asks for on the way are computed within the same steps ([`Self::at_a_face`]), each after a step
    /// of this one's, and so is an eliminator's scrutinee: so this function and that one call themselves and each other no deeper than [`STEPS`].
    fn shape_within(&self, ty: Known, steps: &mut usize) -> Option<Shape> {
        let ts = self.ts;
        let body = |d| {
            (self.of.definitions.as_ref()?)(d, Part::Body)
                .or_else(|| (self.of.behind_seals.as_ref()?)(d))
        };
        // (the arguments of a type former, the first of them first)
        let given = |args: Vec<Frame>| {
            let arguments = args.into_iter().rev().map(|frame| match frame {
                Frame::To(u) => Some(u),
                Frame::Field(_) => None,
            });
            arguments.collect::<Option<Vec<_>>>()
        };
        // (what the head is applied to and projected by, the first of them last)
        let (Closed(mut tm, mut env), mut args) = match ty {
            Known::Whole(ty) => (ty, Vec::new()),
            Known::Headed(TypeHead::Record(record)) => {
                let parameters = self.of.items.record(record)?.nparams();
                return Some(Shape::Record(record, vec![None; parameters]));
            }
            Known::Headed(TypeHead::Definition(d, given)) => {
                let body = Closed::with_nothing_known(body(d)?);
                (body, vec![Frame::To(None); given])
            }
            Known::Headed(TypeHead::Whole(ty, over)) if self.floor + over <= self.given => {
                (Closed(ty, self.met_under(self.floor + over)), Vec::new())
            }
            // (a term under fewer of the scope's variables has binders of its own at those positions)
            Known::Headed(TypeHead::Whole(ty, _)) => (Closed::with_nothing_known(ty), Vec::new()),
        };
        while let Some(left) = steps.checked_sub(1) {
            *steps = left;
            // (The arguments cost no step: there are no more of them than the term has nodes. A variable is looked up here, where it is put in: else the parameter
            // of a list's type would stand one look-up further off at each element.)
            while let Tm::App(f, u) = ts.get(tm) {
                args.push(Frame::To(match ts.get(u) {
                    Tm::Var(i) => self.put_in_for(env, i.0).or(Some(Closed(u, env))),
                    _ => Some(Closed(u, env)),
                }));
                tm = f;
            }
            match ts.get(tm) {
                Tm::Lam(_, b)
                | Tm::ILam(_, b)
                | Tm::CLam(_, b)
                | Tm::LamP(_, b)
                | Tm::ExtLam(_, b)
                    if matches!(args.last(), Some(Frame::To(_))) =>
                {
                    let Some(Frame::To(u)) = args.pop() else {
                        return None;
                    };
                    env = self.with(env, u);
                    tm = b;
                }
                Tm::Var(i) => {
                    Closed(tm, env) = match self.variable(env, i.0)? {
                        Variable::Is(what) => what,
                        Variable::At(position) => match self.defined_at(position) {
                            Some(value) => value,
                            None => {
                                let ty = || self.type_of_the_binder_at(position);
                                self.at_a_face(ty, &mut args, steps)?
                            }
                        },
                    }
                }
                Tm::Def(d, _) => {
                    Closed(tm, env) = match body(d) {
                        Some(body) => Closed::with_nothing_known(body),
                        None => {
                            let declared =
                                || (self.of.definitions.as_ref()?)(d, Part::DeclaredType);
                            let ty = || Some(Known::Whole(Closed::with_nothing_known(declared()?)));
                            self.at_a_face(ty, &mut args, steps)?
                        }
                    };
                }
                Tm::Let(_, _, value, b) => {
                    env = self.with(env, Some(Closed(value, env)));
                    tm = b;
                }
                // (`in_s` and `out_s` move a value into a subtype and out of it, and a subtype counts as its base)
                Tm::The(_, u) | Tm::InS(u) | Tm::OutS(u) => tm = u,
                // (a coercion or a composition is stuck here; at a face of its type it is what stands there)
                Tm::Coe(..) | Tm::HCom(_) => {
                    let stuck = Closed(tm, env);
                    let ty = || self.type_at_the_base(stuck);
                    Closed(tm, env) = self.at_a_face(ty, &mut args, steps)?;
                }
                // (the dimensions are arguments like the others, the first of them last)
                Tm::ExtApp(run) => {
                    let (path, dimensions) = ts.ext_app_parts(run);
                    let dimensions = dimensions.into_iter().rev();
                    args.extend(dimensions.map(|r| Frame::To(Some(Closed(r, env)))));
                    tm = path;
                }
                Tm::V(r, a, b, _) if args.is_empty() => {
                    tm = match self.end(Closed(r, env))? {
                        false => a,
                        true => b,
                    }
                }
                // (what the kernel keeps at a face that is a disjunction: it is whatever stands at a face that holds)
                Tm::Sys(faces) => {
                    let faces = ts.arg_vec(faces);
                    let holds = |face: &&[TmId; 2]| self.holds(Closed(face[0], env));
                    tm = faces.as_chunks::<2>().0.iter().find(holds)?[1];
                }
                // (a field of a value that comes to a record literal or a tuple: `d.T` where `d` is a `let` of one, a definition that unfolds to one, or itself such a field)
                Tm::Proj(whole, f) => {
                    args.push(Frame::Field(f));
                    tm = whole;
                }
                Tm::Rec(fields) => {
                    let Some(Frame::Field(f)) = args.pop() else {
                        return None;
                    };
                    let k = (0..fields.len()).find(|k| ts.field(fields, *k).0 == f)?;
                    tm = ts.field(fields, k).1;
                }
                Tm::SubTy(a, _, _) | Tm::ExtBody(a, _) if args.is_empty() => tm = a,
                Tm::Pi(x, a, b) if args.is_empty() => {
                    return Some(Shape::Pi(x, Closed(a, env), Closed(b, env)));
                }
                Tm::RecTy(fields) if args.is_empty() => return Some(Shape::Fields(fields, env)),
                Tm::Ext(_, b) if args.is_empty() => return Some(Shape::Ext(Closed(b, env))),
                Tm::RecordTy(record, _) => return Some(Shape::Record(record, given(args)?)),
                Tm::DataTy(sort, levels) => {
                    (self.levels_met).set(self.was_met(env).then_some(levels));
                    return Some(Shape::Data(sort, given(args)?));
                }
                // (a point constructor's term holds its fields itself, so no arguments stand on the list)
                Tm::Con(c, fields) if args.is_empty() => {
                    let fields = ts.arg_vec(fields).into_iter();
                    return Some(Shape::Con(
                        c,
                        fields.map(|u| Some(Closed(u, env))).collect(),
                    ));
                }
                // (An eliminator at a point constructor is that constructor's case at the fields: `F zero`, where `F` is a function by clauses into a universe. Its arguments: the
                // parameters, a motive for each sort of the block, a case for each constructor, the indices, the scrutinee. A case binds each field, and after a recursive one
                // its hypothesis, of which nothing is known here: a type that hangs on one stays unknown.)
                Tm::Elim(sort, _) => {
                    let looked_at = |item| (self.of.telescopes.as_ref()).map(|of| drop(of(item)));
                    looked_at(Referent::Sort(sort))?;
                    let data = self.of.items.data(sort.data)?;
                    let indices = data.sorts.get(sort.sort as usize)?.nindices as usize;
                    let rest = args.len().checked_sub(data.elim_prefix(sort.sort) + 1)?;
                    // (the argument number `k`: the first of them stands last)
                    let argument = |args: &[Frame], k: usize| args[args.len() - 1 - k];
                    let Frame::To(Some(scrutinee)) = args[rest] else {
                        return None;
                    };
                    let at_a_constructor = match self.shape_within(Known::Whole(scrutinee), steps) {
                        Some(Shape::Con(c, fields)) => Some((c, fields)),
                        Some(Shape::Literal(l)) => self.peeled(sort, l),
                        _ => None,
                    };
                    let Some((c, fields)) = at_a_constructor else {
                        // (The scrutinee is not seen to be a point constructor. Whatever it is, the eliminator's type is its own type's motive at the indices and the scrutinee, and at
                        // a face of that type it is what stands there. The type is written over variables for which those are put in: the motive is the outermost, the scrutinee the
                        // variable 0. It is made only if it is asked for.)
                        let put_in = |frame: &Frame| match frame {
                            Frame::To(u) => *u,
                            Frame::Field(_) => None,
                        };
                        let motive = argument(&args, data.nparams() + sort.sort as usize);
                        let at: Vec<_> = args[rest..=rest + indices]
                            .iter()
                            .rev()
                            .map(put_in)
                            .collect();
                        let ty = || {
                            let over = [put_in(&motive)].into_iter().chain(at);
                            let over = self.with_all(Env::default(), over);
                            let var = |i: usize| ts.add(Tm::Var(Ix(i as u32)));
                            let applied = (0..=indices).rev();
                            let applied =
                                applied.fold(var(indices + 1), |f, i| ts.add(Tm::App(f, var(i))));
                            Some(Known::Whole(Closed(applied, over)))
                        };
                        args.truncate(rest);
                        Closed(tm, env) = self.at_a_face(ty, &mut args, steps)?;
                        continue;
                    };
                    looked_at(Referent::Con(c))?;
                    let con = data.cons.get(c.con as usize)?;
                    if c.data != sort.data || con.dims != 0 || fields.len() != con.kinds.len() {
                        return None;
                    }
                    let case = data.nparams() + data.nsorts() + con.method_index as usize;
                    let Frame::To(Some(case)) = argument(&args, case) else {
                        return None;
                    };
                    args.truncate(rest);
                    for (field, kind) in fields.into_iter().zip(&con.kinds).rev() {
                        if let antt_terms::data::FieldKind::Rec { .. } = kind {
                            args.push(Frame::To(None));
                        }
                        args.push(Frame::To(field));
                    }
                    Closed(tm, env) = case;
                }
                Tm::Lit(l) if args.is_empty() => return Some(Shape::Literal(l)),
                _ => return None,
            }
        }
        None
    }

    /// One constructor's layer of the literal `l`, which is the scrutinee of the eliminator of `sort`: `0` is `zero`, and `3` is `suc 2`, as the kernel opens it where a rule matches on
    /// a constructor. `None` unless the literal's extension is the one that is bound to `sort`'s declaration (in a well-typed term it is), and each
    /// field of the constructor that it opens to is again a literal of it.
    fn peeled(&self, sort: SortRef, l: LitId) -> Option<(ConRef, Vec<Option<Closed>>)> {
        use antt_terms::native::Field;
        let (ts, natives) = (self.ts, self.of.items.natives());
        let (ext, peeled) = ts.with_lit(l, |lit| {
            let bound = natives.ext_of_data(sort.data) == Some(lit.ext);
            let peeled = natives.scalar(lit.ext).filter(|_| bound)?.peel(&lit.bytes);
            Some((lit.ext, peeled))
        })?;
        let shape = natives.scalar(ext)?.shape().get(peeled.con as usize)?;
        if shape.len() != peeled.fields.len() || shape.iter().any(|field| *field != Field::Own) {
            return None;
        }
        let literal = |bytes: Vec<u8>| {
            let bytes = bytes.into();
            let field = ts.add(Tm::Lit(ts.lit(antt_terms::syntax::Lit { ext, bytes }).0));
            Some(Closed::with_nothing_known(field))
        };
        let c = ConRef {
            data: sort.data,
            con: peeled.con,
        };
        Some((c, peeled.fields.into_iter().map(literal).collect()))
    }

    /// Of a type that a λ of some kind is held against: the type of the λ's variable, if it has one that is a term (a dimension of an extension type has
    /// none), and the type of the λ's body. `open`: how many names are open outside the λ. The λ's own variable is put in for the type's: a later binder's type may name it,
    /// `(p : Path (Type 1) A B) (s : (i : 𝕀) → p i) → …`. Never inlined, as [`Self::shape`].
    #[inline(never)]
    pub(super) fn under_a_binder(&self, ty: Known, open: usize) -> Option<(Option<Known>, Known)> {
        let (domain, Closed(b, env)) = match self.shape(ty)? {
            Shape::Pi(_, a, b) => (Some(Known::Whole(a)), b),
            Shape::Ext(b) => (None, b),
            _ => return None,
        };
        let its_variable = Closed(self.ts.add(Tm::Var(Ix(0))), self.met_under(open + 1));
        let env = self.with(env, Some(its_variable));
        Some((domain, Known::Whole(Closed(b, env))))
    }

    /// Whether the two are seen to be one instance of a declared record: their parts compute to one head, or are the same variables, applications, projections and
    /// definitions with no level argument, all the way down. The parts share the steps of four looks.
    pub(super) fn one_record_type(&self, one: Known, other: Known) -> bool {
        let both = (self.shape(one).zip(self.shape(other)))
            .filter(|(one, _)| matches!(one, Shape::Record(..)));
        let Some(mut pairs) = both.and_then(|both| self.side_by_side(both)) else {
            return false;
        };
        let mut steps = 4 * STEPS;
        while let Some((Closed(t, e), Closed(u, f))) = pairs.pop() {
            let mut shape = |t, env| {
                let mut own = steps.min(STEPS);
                steps -= own;
                let shape = self.shape_within(Known::Whole(Closed(t, env)), &mut own);
                steps += own;
                shape
            };
            let mut of_one_head = || {
                let both = shape(t, e).and_then(|one| Some((one, shape(u, f)?)));
                both.and_then(|both| self.side_by_side(both))
            };
            match (self.ts.get(t), self.ts.get(u)) {
                (Tm::Def(a, ls), Tm::Def(b, _)) if a == b && ls.is_empty() => {}
                (Tm::Var(i), _) if let Some(Variable::Is(it)) = self.variable(e, i.0) => {
                    pairs.push((it, Closed(u, f)))
                }
                (_, Tm::Var(j)) if let Some(Variable::Is(it)) = self.variable(f, j.0) => {
                    pairs.push((Closed(t, e), it))
                }
                _ if let Some(parts) = of_one_head() => pairs.extend(parts),
                _ if steps == 0 => return false,
                (Tm::Var(i), Tm::Var(j)) => match (self.variable(e, i.0), self.variable(f, j.0)) {
                    (Some(Variable::At(p)), Some(Variable::At(q))) if p == q => {}
                    _ => return false,
                },
                (Tm::App(g, x), Tm::App(h, y)) => {
                    pairs.extend([(Closed(g, e), Closed(h, f)), (Closed(x, e), Closed(y, f))])
                }
                (Tm::Proj(x, a), Tm::Proj(y, b)) if a == b => {
                    pairs.push((Closed(x, e), Closed(y, f)))
                }
                _ => return false,
            }
        }
        true
    }

    /// The parts of two shapes that have one head, in pairs: if those are equal, so are the two. `None`: the heads differ, a part is not known, or a level may differ.
    fn side_by_side(&self, both: (Shape, Shape)) -> Option<Vec<(Closed, Closed)>> {
        let (ts, items) = (self.ts, &self.of.items);
        // (a type is at one level, so a level that stands as an argument's `Type ℓ` goes by that argument)
        let by_the_types = |mut former: TmId, levels: u32, given: usize| {
            let mut told = vec![false; levels as usize];
            for _ in 0..given {
                let Tm::Pi(_, a, b) = ts.get(former) else {
                    break;
                };
                if let Tm::Type(l) = ts.get(a) {
                    super::mark_bare(&ts.get_level(l), &mut told);
                }
                former = b;
            }
            told.into_iter().all(|told| told).then_some(())
        };
        let labels = |fields: Fields| (0..fields.len()).map(move |k| ts.field(fields, k).0);
        let (ps, qs) = match both {
            (Shape::Record(r, ps), Shape::Record(s, qs)) if r == s => {
                let record = items.record(r)?;
                by_the_types(record.formation_ty, record.level_params, ps.len())?;
                (ps, qs)
            }
            (Shape::Data(r, ps), Shape::Data(s, qs)) if r == s => {
                let data = items.data(r.data)?;
                let former = data.sorts.get(r.sort as usize)?.formation_ty;
                by_the_types(former, data.level_params, ps.len())?;
                (ps, qs)
            }
            (Shape::Con(c, ps), Shape::Con(d, qs)) if c == d => (ps, qs),
            (Shape::Literal(l), Shape::Literal(m)) if l == m => Default::default(),
            // (of a field's type that names an earlier field nothing is seen)
            (Shape::Fields(fs, e), Shape::Fields(gs, f)) if labels(fs).eq(labels(gs)) => {
                let types = |fields: Fields, env| {
                    let under = std::iter::successors(Some(env), |env| Some(self.with(*env, None)));
                    let each = (0..fields.len()).zip(under);
                    each.map(|(k, env)| Some(Closed(ts.field(fields, k).1, env)))
                        .collect::<Vec<_>>()
                };
                (types(fs, e), types(gs, f))
            }
            _ => return None,
        };
        (ps.len() == qs.len()).then_some(())?;
        ps.into_iter().zip(qs).map(|(p, q)| p.zip(q)).collect()
    }

    /// The declared record that `ty` is an instance of.
    pub(super) fn record_at(&self, ty: Known) -> Option<RecordId> {
        match self.shape(ty)? {
            Shape::Record(record, _) => Some(record),
            _ => None,
        }
    }

    /// The type of the field `f` of a value of the type `ty`, and for a declared record that record and the field's number in it. `earlier` gives what is known to stand in
    /// the value's field of a given name, for the fields before `f`, which the type of `f` may mention.
    pub(super) fn field_at(
        &self,
        ty: Known,
        f: Name,
        earlier: &dyn Fn(Name) -> Option<Closed>,
    ) -> Option<(Known, Option<(RecordId, u32)>)> {
        self.field_within(ty, f, earlier, &mut { STEPS })
    }

    /// [`Self::field_at`] within `steps` steps ([`Self::shape_within`]).
    fn field_within(
        &self,
        ty: Known,
        f: Name,
        earlier: &dyn Fn(Name) -> Option<Closed>,
        steps: &mut usize,
    ) -> Option<(Known, Option<(RecordId, u32)>)> {
        let ts = self.ts;
        let (fields, env, k, of) = match self.shape_within(ty, steps)? {
            Shape::Fields(fields, env) => {
                let k = (0..fields.len()).find(|k| ts.field(fields, *k).0 == f)?;
                (fields, env, k, None)
            }
            Shape::Record(record, parameters) => {
                let k = self.field_in(record, f)?.0;
                let fields = self.of.items.record(record)?.fields;
                let env = self.with_all(Env::default(), parameters);
                (fields, env, k as usize, Some((record, k)))
            }
            _ => return None,
        };
        let env = self.with_all(env, (0..k).map(|j| earlier(ts.field(fields, j).0)));
        Some((Known::Whole(Closed(ts.field(fields, k).1, env)), of))
    }

    /// The types of the fields of the point constructor `c`, applied to `given`, which stand under `names`, where it is held against the type `ty`, if that is known. The
    /// type tells the data type's parameters. Where it tells none, the fields' declared types are followed with nothing known of the parameters: many a field's type
    /// mentions none. Empty if `ty` shows another data type.
    pub(super) fn fields_of_a_constructor(
        &self,
        names: &Names,
        ty: Option<Known>,
        c: ConRef,
        given: &[TmId],
    ) -> Vec<Known> {
        let ts = self.ts;
        let types = || {
            let mut args = match ty.and_then(|ty| self.shape(ty)) {
                Some(Shape::Data(sort, args)) if sort.data == c.data => args,
                Some(Shape::Data(..)) => return None,
                _ => Vec::new(),
            };
            // (Called for its effect: the caller records that what is printed now depends on the constructor's declaration.)
            drop((self.of.telescopes.as_ref()?)(Referent::Con(c)));
            let data = self.of.items.data(c.data)?;
            let fields = data.cons.get(c.con as usize)?.fields;
            args.resize(data.params.len(), None);
            let mut env = self.with_all(Env::default(), args);
            let mut types = Vec::with_capacity(given.len());
            for (k, u) in given.iter().enumerate().take(fields.len()) {
                types.push(Known::Whole(Closed(ts.field(fields, k).1, env)));
                env = self.with(env, Some(self.met(names, *u)));
            }
            Some(types)
        };
        types().unwrap_or_default()
    }

    /// The type of `t`, where antt synthesizes one and the declared types tell it: `t` is a variable whose type is known ([`Walk::types`],
    /// [`super::Variables::record`]), a global, an ascription, a coercion or a composition; or such a term applied, projected from, applied to dimensions, or under `let`s.
    ///
    /// The way from `t` down to its base is followed however long it is, without recursion. The walk asks this at each application of a field and at each
    /// argument that is read by its type, so a term on the way is answered once while the same binders stay open ([`super::Followed`]).
    pub(super) fn type_of(&self, names: &Names, t: TmId) -> Option<Known> {
        self.type_under(names.len(), t)
    }

    /// [`Self::type_of`] of `def` applied to `args`, which stand under `names`. `None` is an argument that is not known.
    pub(super) fn type_of_a_call(
        &self,
        names: &Names,
        def: DefId,
        mut args: impl Iterator<Item = Option<TmId>>,
    ) -> Option<Known> {
        let declared = (self.of.definitions.as_ref()?)(def, Part::DeclaredType)?;
        let (head, here) = (
            Closed::with_nothing_known(declared),
            self.met_under(names.len()),
        );
        args.try_fold(Known::Whole(head), |ty, u| match self.shape(ty)? {
            Shape::Pi(_, _, Closed(b, env)) => {
                let env = self.with(env, u.map(|u| Closed(u, here)));
                Some(Known::Whole(Closed(b, env)))
            }
            _ => None,
        })
    }

    /// [`Self::type_of`] of a term under `open` names.
    pub(super) fn type_under(&self, open: usize, t: TmId) -> Option<Known> {
        let ts = self.ts;
        let mut followed = self.followed.borrow_mut();
        let now = (open, self.types_moved);
        if (followed.open, followed.moved) != now {
            followed.types.clear();
            (followed.open, followed.moved) = now;
        }
        // (An answer is kept for a term that stands under those names alone. Under a `let` on the way the same node may stand for something else.)
        let here = self.met_under(open);
        let (mut base, mut env, mut way) = (t, here, Vec::new());
        let mut ty = loop {
            if let (true, Some(known)) = (env == here, followed.types.get(&base)) {
                break *known;
            }
            let below = match ts.get(base) {
                Tm::App(f, _) | Tm::Proj(f, _) | Tm::OutS(f) => f,
                Tm::ExtApp(args) => ts.arg(args, 0),
                // (A `let` has the type of its body, with its value for the variable. The value is put in under the type that the `let` shows, which is what is asked for
                // if the body comes down to the variable: antt writes a composition so, `let x : A = hcom … in x`.)
                Tm::Let(_, a, value, body) => {
                    env = self.with(env, Some(Closed(ts.add(Tm::The(a, value)), env)));
                    base = body;
                    continue;
                }
                _ => {
                    let ty = self.type_at_the_base(Closed(base, env));
                    if env == here {
                        followed.types.insert(base, ty);
                    }
                    break ty;
                }
            };
            way.push((base, env));
            base = below;
        };
        for (value, env) in way.into_iter().rev() {
            ty = ty.and_then(|ty| self.type_after(ty, value, env));
            if env == here {
                followed.types.insert(value, ty);
            }
        }
        ty
    }

    /// [`Self::type_of`] of `value`, an application, a projection, an application to dimensions or an `out_s`, where what it is made from has the type `ty`. `here`: the list for
    /// a part of `value` ([`Self::met_under`]).
    fn type_after(&self, ty: Known, value: TmId, here: Env) -> Option<Known> {
        let ts = self.ts;
        match ts.get(value) {
            Tm::App(_, u) => match self.shape(ty)? {
                Shape::Pi(_, _, Closed(b, env)) => {
                    let env = self.with(env, Some(Closed(u, here)));
                    Some(Known::Whole(Closed(b, env)))
                }
                _ => None,
            },
            // (the type of a later field may name an earlier one, which is that field of the same value)
            Tm::Proj(whole, f) => {
                let earlier = |g| Some(Closed(ts.add(Tm::Proj(whole, g)), here));
                Some(self.field_at(ty, f, &earlier)?.0)
            }
            Tm::ExtApp(args) => (1..args.len()).try_fold(ty, |ty, k| match self.shape(ty)? {
                Shape::Ext(Closed(b, env)) => {
                    let env = self.with(env, Some(Closed(ts.arg(args, k), here)));
                    Some(Known::Whole(Closed(b, env)))
                }
                _ => None,
            }),
            // ([`Self::shape`] takes a subtype for its base)
            Tm::OutS(_) => Some(ty),
            _ => None,
        }
    }

    /// The type of the binder at `position` among the names, if it is known: one of the term's own by [`Walk::types`], one of the scope by what the caller tells.
    fn type_of_the_binder_at(&self, position: usize) -> Option<Known> {
        match position >= self.given {
            true => (self.types)
                .binary_search_by_key(&position, |(at, _)| *at)
                .ok()
                .map(|k| self.types[k].1),
            false => (position.checked_sub(self.floor))
                .and_then(|level| self.written.record(level))
                .map(Known::Headed),
        }
    }

    /// [`Self::type_of`] of `base`, which is no application, projection or `let`.
    fn type_at_the_base(&self, Closed(base, env): Closed) -> Option<Known> {
        let items = &self.of.items;
        // (Called for its effect: the caller records that what is printed now depends on this item's declaration.)
        let looked_at = |item| (self.of.telescopes.as_ref()).map(|of| drop(of(item)));
        let declared = match self.ts.get(base) {
            Tm::Var(i) => {
                return match self.variable(env, i.0)? {
                    Variable::At(position) => self.type_of_the_binder_at(position),
                    // (the variable of a `let` on the way, for which [`Self::type_of`] put its value in under its type)
                    Variable::Is(Closed(value, env)) => match self.ts.get(value) {
                        Tm::The(a, _) => Some(Known::Whole(Closed(a, env))),
                        _ => None,
                    },
                };
            }
            Tm::The(a, _) => return Some(Known::Whole(Closed(a, env))),
            // (what a coercion gives has the type of its line at the end that it moves to)
            Tm::Coe(_, s, line, _) | Tm::FCoe(_, s, line, _) => return self.line_in(env, line, s),
            // (the run is `r, s, A, cap, …`)
            Tm::HCom(run) => return Some(Known::Whole(Closed(self.ts.arg(run, 2), env))),
            Tm::Def(d, _) => (self.of.definitions.as_ref()?)(d, Part::DeclaredType)?,
            Tm::DataTy(s, _) => {
                looked_at(Referent::Sort(s))?;
                items.data(s.data)?.sorts.get(s.sort as usize)?.formation_ty
            }
            Tm::RecordTy(r, _) => {
                looked_at(Referent::Record(r))?;
                items.record(r)?.formation_ty
            }
            Tm::Elim(s, _) => {
                looked_at(Referent::Sort(s))?;
                items.data(s.data)?.sorts.get(s.sort as usize)?.elim_ty
            }
            Tm::PathCon(c, _) => {
                looked_at(Referent::Con(c))?;
                let con = items.data(c.data)?.cons.get(c.con as usize)?;
                // (as a function of its dimensions too, which is what the kernel infers for it)
                con.path.as_ref().map_or(con.ctor_ty, |path| path.fn_ty)
            }
            _ => return None,
        };
        Some(Known::Whole(Closed::with_nothing_known(declared)))
    }
}
