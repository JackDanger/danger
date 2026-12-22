// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition at the head of a pattern (spec §4.10): what it stands for, for the words of matches and for proposals.

use super::error::{EResult, ElabError};
use super::{Cx, Elab, KernelRef};
use crate::ast::{ArgPat, BinderId, GlobalId, ImplicitBinder, Pat, PatHead};
use crate::directory::DataInfo as _;
use crate::elab::shows::kcx::*;
pub(crate) use crate::elab::written_out::*;
use crate::matter::ShownTerm;
use crate::matter::scope::{Finding, NoPattern};
use crate::span::Span;
use antt_terms::syntax::{Ix, Terms, Tm as K, TmId};
use std::collections::BTreeMap;
use std::rc::Rc;

/// The arguments that a pattern gives, at which the call computes to `t`, as far as its text shows.
fn arguments_in(parts: &[Part], ts: &Terms, t: TmId) -> Option<Vec<TmId>> {
    let takes = parts.iter().filter(|it| matches!(it, Part::Argument(_)));
    let (mut todo, mut args) = (vec![t], vec![t; takes.count()]);
    for part in parts {
        let t = todo.pop()?;
        match (part, ts.get(t)) {
            (Part::Argument(k), _) => args[*k] = t,
            (Part::Tuple(0) | Part::Again(_), _) => {}
            (Part::Tuple(n), K::Rec(fields)) if fields.len() == *n => {
                todo.extend((0..*n).rev().map(|k| ts.field(fields, k).1));
            }
            (Part::Con(c, _, explicit), K::Con(its, fields)) if *c == its => {
                todo.extend(explicit.iter().rev().map(|k| ts.arg(fields, *k as usize)));
            }
            _ => return None,
        }
    }
    Some(args)
}

/// The steps that [`Elab::with_patterns_folded`] has for all the prints of a declaration. Past them it begins nothing more.
pub(super) const FOLDING_STEPS: u64 = 16 * super::SHOWN_STEPS;

impl Elab<'_> {
    /// `t`, which is to be shown, with the call of one of [`Elab::patterns`] for each constructor that the kernel finds equal to it, at the type that its place gives it.
    pub(super) fn with_patterns_folded(&self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        let (from, left) = (st.steps(), self.folding_left.get());
        if left == 0 || self.patterns.is_empty() {
            return t;
        }
        if !self.may_be_folded(t) {
            return t;
        }
        // (as `tidy`: no more than a sixteenth of what the declaration has left)
        let share = self.seen.max_steps().saturating_sub(from) / 16;
        if share < left {
            self.seen.limit_felt(super::error::Limit::Steps);
        }
        let folded = self.folded(
            k,
            st,
            (t, None),
            from + left.min(share).min(st.steps_left() / 16),
        );
        (self.folding_left).set(left.saturating_sub(st.steps() - from));
        folded
    }

    fn may_be_folded(&self, t: TmId) -> bool {
        let (ts, mut may) = (self.terms(), false);
        ts.for_each_reachable(&[t], |node, _| {
            may |= (self.patterns.iter()).any(|it| arguments_in(&it.parts, ts, node).is_some());
        });
        may
    }

    fn folded(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        (t, ty): (TmId, Option<Val>),
        until: u64,
    ) -> TmId {
        st.step();
        st.probe_stack();
        let ts = self.terms();
        if st.steps() > until {
            return t;
        }
        let along = |st: &mut Reader<'_, '_>, mut tele: Tele, parts: Vec<TmId>| {
            let each = parts.into_iter().map(|part| {
                let ty = tele.next_type(st);
                let value = k.lazy(st, part);
                tele = tele.advance(value);
                self.folded(k, st, (part, ty), until)
            });
            each.collect::<Vec<TmId>>()
        };
        match (ts.get(t), ty.map(|ty| view(st, ty))) {
            (K::Con(c, fields), Some(View::Data { app, .. })) => {
                let at = (t, ty.expect("viewed"), &app);
                if let Some(call) =
                    (self.patterns.iter()).find_map(|it| self.call_for(k, st, (it, 0), at))
                {
                    return self.folded(k, st, (call, None), until);
                }
                let tele = Tele::of_con(app.whole, c);
                let parts = (0..fields.len()).map(|n| ts.arg(fields, n)).collect();
                ts.add(K::Con(c, ts.args(&along(st, tele, parts))))
            }
            (K::Rec(fields), Some(View::RecTy(tele))) if tele.remaining(st) == fields.len() => {
                let (names, parts): (Vec<_>, _) =
                    (0..fields.len()).map(|n| ts.field(fields, n)).unzip();
                let fields: Vec<_> = names.into_iter().zip(along(st, tele, parts)).collect();
                ts.add(K::Rec(ts.fields(&fields)))
            }
            (K::Pi(x, dom, cod), _) => {
                let value = k.eval(st, dom);
                let under = k.bind(st, x, value);
                let dom = self.folded(k, st, (dom, None), until);
                ts.add(K::Pi(x, dom, self.folded(&under, st, (cod, None), until)))
            }
            (K::Proj(of, field), _) => {
                ts.add(K::Proj(self.folded(k, st, (of, None), until), field))
            }
            (K::App(..), _) => {
                let (mut head, mut args) = (t, Vec::new());
                while let K::App(f, a) = ts.get(head) {
                    args.push(a);
                    head = f;
                }
                let named = matches!(
                    ts.get(head),
                    K::Var(_) | K::Def(..) | K::DataTy(..) | K::RecordTy(..)
                );
                let mut of = named.then(|| k.infer(st, head).ok()).flatten();
                for arg in args.into_iter().rev() {
                    let pi = of.and_then(|of| match view(st, of) {
                        View::Pi { dom, cod, .. } => Some((dom, cod)),
                        _ => None,
                    });
                    let value = k.lazy(st, arg);
                    of = pi.map(|(_, cod)| st.inst(cod, value));
                    let arg = self.folded(k, st, (arg, pi.map(|(dom, _)| dom)), until);
                    head = ts.add(K::App(head, arg));
                }
                head
            }
            _ => t,
        }
    }

    /// The call of `it` that is equal to `t` at the type `ty`, which is `app`. The first `shared` arguments are the first entries of `k`; the others that no pattern gives are read off `app`.
    fn call_for(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        (it, shared): (&StandsFor, u32),
        (t, ty, app): (TmId, Val, &App),
    ) -> Option<TmId> {
        let ts = self.terms();
        let mut given = (arguments_in(&it.parts, ts, t).filter(|_| !it.at_levels)?).into_iter();
        let mut args: Vec<_> = (it.given.iter())
            .map(|is| is.then(|| given.next()).flatten())
            .collect();
        for (arg, level) in args.iter_mut().zip(0..shared) {
            *arg = Some(ts.add(K::Var(Ix(k.lvl().0.checked_sub(level + 1)?))));
        }
        let (mut under, mut its) = (k.clone(), k.eval(st, self.def_read(it.def)?.ty));
        for _ in &args {
            let View::Pi { name, dom, cod } = view(st, its) else {
                return None;
            };
            under = under.bind(st, name, dom);
            let x = under.value(st, 0);
            its = st.inst(cod, x);
        }
        let View::Data { app: its, .. } = view(st, its) else {
            return None;
        };
        let mut todo = Vec::new();
        for (&one, &other) in its.args.iter().zip(&app.args) {
            todo.push((under.quote(st, one), k.quote(st, other)));
        }
        read_off(ts, todo, &mut args);
        let head = ts.add(K::Def(it.def, ts.level_args(&[])));
        let call = (args.into_iter()).try_fold(head, |f, a| Some(ts.add(K::App(f, a?))))?;
        k.check(st, call, ty).ok()?;
        let (one, other) = (k.eval(st, call), k.eval(st, t));
        (k.conv_at(st, ty, one, other)).then_some(call)
    }

    /// If `p` is what a definition was written out to: the patterns that the text gave the definition.
    pub(crate) fn arguments_as_written<'p>(&self, p: &'p Pat) -> Option<Vec<&'p Pat>> {
        let Pat::Con {
            con: PatHead::As(g, _),
            ..
        } = p
        else {
            return None;
        };
        let it = self.known(*g)?;
        let (mut todo, mut args) = (vec![p.within_its_name()], vec![p; it.takes()]);
        for part in &it.parts {
            match (part, todo.pop()?) {
                (Part::Argument(k), arg) => args[*k] = arg,
                (Part::Con(..), Pat::Con { pats, .. }) => {
                    let (written, _) = ArgPat::written_and_passed_over(pats);
                    todo.extend(written.iter().rev().map(ArgPat::pattern));
                }
                (Part::Tuple(0) | Part::Again(_), _) => {}
                (Part::Tuple(_), Pat::Tuple(parts)) => todo.extend(parts.iter().rev()),
                _ => return None,
            }
        }
        Some(args)
    }

    /// The type that a definition declares for the argument which the binder `x` stands for in a pattern, if that converts with `ty`, the variable's own. For a goal's lines.
    pub(super) fn as_declared(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        x: BinderId,
        ty: Val,
    ) -> Option<Val> {
        let (ts, from, left) = (self.terms(), st.steps(), self.folding_left.get());
        let &(_, def, place) = (self.arguments_of_patterns.iter()).rfind(|it| it.0 == x)?;
        let def = self
            .def_read(def)
            .filter(|def| def.level_params == 0 && left > 0)?;
        let (mut under, mut its) = (k.clone(), k.eval(st, def.ty));
        let dom = loop {
            let View::Pi { name, dom, cod } = view(st, its) else {
                return None;
            };
            if (under.lvl().0 - k.lvl().0) as usize == place {
                break dom;
            }
            under = under.bind(st, name, dom);
            let x = under.value(st, 0);
            its = st.inst(cod, x);
        };
        let [one, other] = [dom, ty].map(|v| st.head_in_a_share(v));
        let (both, mut args) = (
            (under.quote(st, one), k.quote(st, other)),
            vec![None; place],
        );
        read_off(ts, vec![both], &mut args);
        // (`*` for an argument that was not read off: the check refuses a type that needs it)
        let args: Vec<TmId> = (args.into_iter().map(|a| a.unwrap_or(ts.add(K::Prf)))).collect();
        let declared = under.quote(st, dom);
        let declared = super::termmap::instantiate(ts, st, declared, &args);
        let is_a_type = matches!(k.check_sort(st, declared), Ok(Sort::Kan));
        let declared = (is_a_type.then(|| k.eval(st, declared)))
            .filter(|declared| k.conv_tp(st, *declared, ty));
        (self.folding_left).set(left.saturating_sub(st.steps() - from));
        declared
    }
}

/// Where the first term of a pair has one of the `args.len()` innermost variables, records what the second has there. It walks the applications and constructors that the two share.
fn read_off(ts: &Terms, mut todo: Vec<(TmId, TmId)>, args: &mut [Option<TmId>]) {
    while let Some((one, other)) = todo.pop() {
        match (ts.get(one), ts.get(other)) {
            (K::Var(i), _) if (i.0 as usize) < args.len() => {
                let n = args.len() - 1 - i.0 as usize;
                args[n] = args[n].or(Some(other));
            }
            (K::App(f, a), K::App(g, b)) => todo.extend([(f, g), (a, b)]),
            (K::Con(c, xs), K::Con(d, ys)) if c == d => {
                todo.extend((0..xs.len()).map(|n| (ts.arg(xs, n), ts.arg(ys, n))));
            }
            _ => {}
        }
    }
}

impl Elab<'_> {
    /// `g` among [`Elab::patterns`].
    pub(super) fn known(&self, g: GlobalId) -> Option<&StandsFor> {
        let (KernelRef::Def(d) | KernelRef::Sealed(d)) = self.seen.kernel_of(g) else {
            return None;
        };
        self.patterns.iter().find(|it| it.def == d)
    }

    /// What `head`, in the argument at `at` of a recursive call, stands for: none if it is not marked `pattern`, or could head no pattern here. `met`: the answers so far.
    pub(crate) fn what_a_call_passes(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (head, at): (&crate::ast::Head, Span),
        met: &mut BTreeMap<GlobalId, Option<Rc<StandsFor>>>,
    ) -> Option<Rc<StandsFor>> {
        let &crate::ast::Head::Global(g, _) = head else {
            return None;
        };
        let it = met.entry(g).or_insert_with(|| {
            self.seen.row(g).pattern.then_some(())?;
            let known = self.known(g).cloned();
            (known.or_else(|| self.what_it_stands_for(cx, st, g, at).ok())).map(Rc::new)
        });
        it.clone()
    }

    pub(super) fn no_pattern(&self, g: GlobalId, at: Span, why: NoPattern) -> ElabError {
        let (definition, why) = (self.named_by_its_row(g), Box::new(why));
        ElabError::of(at, Finding::DefinitionIsNoPattern { definition, why })
    }

    /// A pattern gives the explicit arguments of `g`, but for the parameters of its blocks.
    pub(super) fn what_it_stands_for(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        g: GlobalId,
        at: Span,
    ) -> EResult<StandsFor> {
        let row = self.seen.row(g);
        let checked = |d| self.seen.stands_by_its_signature(d).is_none();
        let Some(d) = (match row.kernel {
            KernelRef::Def(d) | KernelRef::Sealed(d) => Some(d).filter(|d| checked(*d)),
            _ => None,
        }) else {
            return Err(self.finds_to_rest_on(at, row.name, || {
                let item = self.named_bare(row.name, None);
                crate::matter::depends_on_unadmitted::Finding::NotAdmitted { item }
            }));
        };
        let (ts, def) = (self.terms(), self.def_read(d).expect("admitted"));
        let zero = ts.level(antt_terms::level::Level::constant(0));
        let levels = ts.level_args(&vec![zero; def.level_params as usize]);
        let head = ts.add(K::Def(d, levels));
        let ty = (cx.k.infer(st, head)).map_err(|no| {
            ElabError::internal(
                at,
                format!("the type of this pattern's head was not found ({no})"),
            )
        })?;
        let of_its_blocks = row.module.parameters() as usize;
        let each = |(k, implicit): (usize, &Option<ImplicitBinder>)| {
            implicit.is_none() && k >= of_its_blocks
        };
        let given: Vec<bool> = row.telescope.iter().enumerate().map(each).collect();
        let (parts, _) = (self.parts_of(cx, st, (head, ty), &given))
            .map_err(|why| self.no_pattern(g, at, why))?;
        Ok(StandsFor {
            def: d,
            at_levels: def.level_params > 0,
            given,
            parts,
        })
    }

    /// What the function `head`, of type `ty`, computes to at a variable for each argument; and whether an argument stands in it again.
    fn parts_of(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (head, mut ty): (TmId, Val),
        given: &[bool],
    ) -> Result<(Vec<Part>, bool), NoPattern> {
        let (mut cx, mut call, mut explicit) = (cx.clone(), cx.k.eval(st, head), Vec::new());
        for &given in given {
            let View::Pi { name, dom, cod } = view(st, ty) else {
                break;
            };
            // (under a face the call computes only where the face holds)
            if let View::PrfType(_) = view(st, dom) {
                break;
            }
            // (shown by the name that the clause gives it)
            let lambda = st.peek(call);
            let its = match st.m.view(lambda) {
                Form::Lam(..) => st.name(st.m.terms.binder(st.m.text_in(lambda))),
                _ => self.anon(),
            };
            let name = if its == self.anon() { name } else { its };
            cx = cx.bind_unwritten(st, name, dom);
            let x = cx.k.value(st, 0);
            (call, ty) = (st.m.app(call, x), st.inst(cod, x));
            if given {
                explicit.push((x, false));
            }
        }
        let shown = |st: &mut Reader<'_, '_>, v: Val| ShownTerm::of(&self.show_val(&cx, st, &v));
        let is_a_tuple = |st: &Reader<'_, '_>, labels| {
            let all = st.m.terms.labels(labels);
            all.len() != 1
                && (all.iter().enumerate()).all(|(k, &it)| st.m.text_of(it) == k.to_string())
        };
        let (mut parts, mut todo, data) = (Vec::new(), vec![call], self.seen.directory());
        let mut again = false;
        while let Some(v) = todo.pop() {
            st.step();
            let stuck = st.head_by_a_direct_run(v);
            let under: Vec<Val> = match st.m.view(stuck) {
                Form::Con(c, args) => {
                    let c = st.con(c);
                    let con = data.global_of_conref(c).expect("a constructor has a row");
                    let fields = &data.constructors_of_any(con).expect("and fields").fields;
                    let written =
                        (0..fields.len() as u32).filter(|&k| fields[k as usize].implicit.is_none());
                    let written: Vec<u32> = written.collect();
                    let under = written.iter().map(|&k| args.get(k as usize)).collect();
                    parts.push(Part::Con(c, con, written));
                    under
                }
                Form::Rec(labels, fields) if is_a_tuple(st, labels) => {
                    parts.push(Part::Tuple(fields.len()));
                    fields.to_vec()
                }
                Form::Var(_) if !parts.is_empty() => {
                    let found = explicit.iter().position(|(x, _)| *x == stuck);
                    let Some(k) = found else {
                        return Err(NoPattern::Stops { at: shown(st, v) });
                    };
                    parts.push(match std::mem::replace(&mut explicit[k].1, true) {
                        false => Part::Argument(k),
                        true => {
                            again = true;
                            Part::Again(k)
                        }
                    });
                    Vec::new()
                }
                form => {
                    let at = shown(st, stuck);
                    return Err(match form {
                        Form::Nat(_) | Form::Big | Form::Char(_) | Form::Str => {
                            NoPattern::StopsAtALiteral { at }
                        }
                        _ => NoPattern::Stops { at },
                    });
                }
            };
            todo.extend(under.into_iter().rev());
        }
        match explicit.iter().position(|(_, met)| !met) {
            None => Ok((parts, again)),
            Some(k) => {
                let argument = k as u32 + 1;
                Err(NoPattern::Leaves { argument })
            }
        }
    }
}

impl Elab<'_> {
    /// For a proposal: the marked definitions that the file can write bare, each with its name, the shorter patterns first.
    pub(crate) fn patterns_to_propose(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
    ) -> Vec<(String, GlobalId, StandsFor)> {
        let (nowhere, place, mut found) = (Span::default(), self.place(), Vec::new());
        // (the refusal rests on none of them)
        let noted = self.not_admitted.borrow().clone();
        for (name, g) in self.seen.patterns_by_name() {
            let hidden = self.seen.means_something_of_the_declaration(&place, &name)
                || self.seen.names_a_part_at(&place, &name);
            if !hidden
                && let Ok(it) = self.known_as_a_pattern(cx, st, g, nowhere)
                && matches!(it.parts[0], Part::Con(..))
            {
                found.push((name, g, it));
            }
        }
        *self.not_admitted.borrow_mut() = noted;
        found.sort_by_key(|it| it.2.parts.len());
        found
    }

    /// The case at `place` as a pattern, with a blank for whatever is no constructor and no tuple.
    pub(crate) fn as_a_pattern<P: Copy>(
        &self,
        st: &mut Reader<'_, '_>,
        place: P,
        at: &dyn Fn(P) -> Holds<P>,
    ) -> Pat {
        st.probe_stack();
        let mut each = |under: Vec<P>| -> Vec<Pat> {
            (under.into_iter().map(|it| self.as_a_pattern(st, it, at))).collect()
        };
        match at(place) {
            Holds::Con(c, under) => Pat::Con {
                con: PatHead::Con(
                    self.seen
                        .directory()
                        .global_of_conref(c)
                        .into_iter()
                        .collect(),
                ),
                span: Span::default(),
                pats: each(under).into_iter().map(ArgPat::Explicit).collect(),
            },
            Holds::Tuple(under) => Pat::Tuple(each(under)),
            Holds::Anything | Holds::Itself => Pat::Tuple(Vec::new()),
        }
    }

    /// [`Self::known`], where it is put if it is not there yet.
    fn known_as_a_pattern(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        g: GlobalId,
        at: Span,
    ) -> EResult<StandsFor> {
        if let Some(known) = self.known(g) {
            return Ok(known.clone());
        }
        let it = self.what_it_stands_for(cx, st, g, at)?;
        self.patterns = self.patterns.iter().chain([&it]).cloned().collect();
        Ok(it)
    }

    /// Whether what the pattern `it`, which `g` heads, matches at `ty` is its call, at the parameters of the blocks that it shares with this place.
    pub(crate) fn fits_at(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        (g, it): (GlobalId, &StandsFor),
        ty: Val,
    ) -> bool {
        let mut any = AnyOf::over(k);
        let Some(value) = any.pattern(self, st, &it.at_blanks(), ty) else {
            return false;
        };
        any.at_their_types(self, st);
        let [value, ty] = [value, ty].map(|v| any.put(st, v));
        let (View::Data { app, .. }, t) = (view(st, ty), any.k.quote(st, value)) else {
            return false;
        };
        let shared = self
            .module_prefix_of(&self.seen.row(g))
            .map_or(0, |it| it.1);
        match it.at_levels {
            true => self.type_names_each_level(st, it.def),
            false => self
                .call_for(&any.k, st, (it, shared), (t, ty, &app))
                .is_some(),
        }
    }

    /// A pattern gives no level arguments, so each has to follow from the type.
    fn type_names_each_level(&self, st: &mut Reader<'_, '_>, d: antt_terms::syntax::DefId) -> bool {
        use antt_terms::level::Level;
        let (ts, Some(def)) = (self.terms(), self.def_read(d)) else {
            return false;
        };
        let at = |one| {
            Vec::from_iter((0..def.level_params).map(|p| Level::constant((Some(p) == one).into())))
        };
        let mut at = |one| super::termmap::at_levels(ts, st, def.ty, &at(one));
        let (zero, mut free) = (
            at(None),
            super::termmap::Uncounted::in_a_task(self.seen.stack()),
        );
        (0..def.level_params)
            .all(|p| !super::termmap::alike_where_read(ts, &mut free, zero, at(Some(p))))
    }
}

/// The values of a pattern, with new variables, some of which index equations solve.
struct AnyOf {
    k: KCxt,
    first: Lvl,
    solved: Vec<[Val; 2]>,
}

impl AnyOf {
    fn over(k: &KCxt) -> AnyOf {
        let (k, first, solved) = (k.clone(), k.lvl(), Vec::new());
        AnyOf { k, first, solved }
    }

    fn put(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
        (self.solved.iter()).fold(v, |v, &[x, to]| {
            let mut puts = antt_values::Puts::default();
            puts.add(st.m, x, to);
            st.m.put(v, &mut puts, &mut Default::default())
        })
    }

    /// The new variables that stay are bound again, at what the equations have made of their types.
    fn at_their_types(&mut self, el: &Elab<'_>, st: &mut Reader<'_, '_>) {
        for level in self.first.0..self.k.lvl().0 {
            let it = self
                .k
                .lookup(st, self.k.lvl().0 - 1 - level)
                .expect("in scope");
            let x = self.k.value(st, self.k.lvl().0 - 1 - level);
            if self.put(st, x) == x {
                let ty = self.put(st, it.ty);
                self.k = self.k.bind(st, el.anon(), ty);
                self.solved.push([x, self.k.value(st, 0)]);
            }
        }
    }

    /// `None`: two constructors clash.
    fn equation(&mut self, st: &mut Reader<'_, '_>, both: [Val; 2]) -> Option<()> {
        st.step();
        let [a, b] = both.map(|v| {
            let v = self.put(st, v);
            st.head_in_a_share(v)
        });
        let own = |v| st.var_lvl(v).is_some_and(|l| l >= self.first);
        let built = |v| matches!(st.m.view(v), Form::Con(..) | Form::Nat(_));
        match (own(a), own(b)) {
            _ if a == b => {}
            (true, _) => self.solved.push([a, b]),
            (_, true) => self.solved.push([b, a]),
            _ if built(a) && built(b) => {
                let [(c, xs), (d, ys)] = [a, b].map(|v| st.m.as_con(v).expect("built"));
                (c == d).then_some(())?;
                for (x, y) in xs.to_vec().into_iter().zip(ys.to_vec()) {
                    self.equation(st, [x, y])?;
                }
            }
            _ => {}
        }
        Some(())
    }

    /// `None`: it has no value at `ty`.
    fn pattern(&mut self, el: &Elab<'_>, st: &mut Reader<'_, '_>, p: &Pat, ty: Val) -> Option<Val> {
        st.m.meter.probe();
        let (ty, data) = (self.put(st, ty), el.seen.directory());
        let any = |of: &mut AnyOf, st: &mut Reader<'_, '_>, ty| {
            of.k = of.k.bind(st, el.anon(), ty);
            of.k.value(st, 0)
        };
        match (p, view(st, ty)) {
            (
                Pat::Con {
                    con: PatHead::Con(g),
                    pats,
                    ..
                },
                View::Data { sort, app },
            ) => {
                let (c, info) = (data.con_ref(g[0])?, data.constructors_of_any(g[0])?);
                let decl = el.data_read(c.data).filter(|_| c.data == sort.data)?;
                let (mut tele, mut fields) = (Tele::of_con(app.whole, c), Vec::new());
                while let Some(ty) = tele.next_type(st) {
                    let x = any(self, st, ty);
                    fields.push((x, ty));
                    tele = tele.advance(x);
                }
                let (params, indices) = app.args.split_at(decl.nparams());
                let xs = Vec::from_iter(fields.iter().map(|it| it.0));
                let (its, all) = (st.m.con_id(c.data.0, c.con), [params, &xs].concat());
                let at = Env::empty(antt_values::Lenv::of(st.m.part(app.whole, 0)));
                for (&target, &index) in st.m.con_of(its).3.target.iter().zip(indices) {
                    let target = st.m.eval_with(at, &all, target);
                    self.equation(st, [target, index])?;
                }
                let written =
                    (fields.iter().zip(&info.fields)).filter(|it| it.1.implicit.is_none());
                for ((&(x, ty), _), p) in written.zip(pats) {
                    let part = self.pattern(el, st, p.pattern(), ty)?;
                    self.equation(st, [part, x])?;
                }
                Some(st.m.con_value(its, &xs))
            }
            (Pat::Tuple(parts), View::RecTy(mut tele)) if tele.remaining(st) == parts.len() => {
                for p in parts {
                    let ty = tele.next_type(st)?;
                    tele = tele.advance(self.pattern(el, st, p, ty)?);
                }
                Some(tele.record(st))
            }
            _ => Some(any(self, st, ty)),
        }
    }
}

/// Whether the patterns `case` and `name` agree; if so, the first blank (a tuple of no parts) of `case` at which `name` has more: the way to it, and what `name` has.
fn beside<'n>(case: &Pat, name: &'n Pat) -> Option<Option<(Vec<usize>, &'n Pat)>> {
    fn parts(p: &Pat) -> Vec<&Pat> {
        match p {
            Pat::Con { pats, .. } => pats.iter().map(ArgPat::pattern).collect(),
            Pat::Tuple(parts) | Pat::Record(.., parts) => parts.iter().collect(),
            Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => Vec::new(),
        }
    }
    let (mut todo, mut more) = (vec![(case, name, Vec::new())], None);
    while let Some((p, n, way)) = todo.pop() {
        match (p, n) {
            (_, Pat::Tuple(blank)) if blank.is_empty() => {}
            (Pat::Tuple(blank), _) if blank.is_empty() => _ = more.get_or_insert((way, n)),
            (Pat::Con { con, .. }, Pat::Con { con: its, .. }) if con != its => return None,
            _ => {
                let both = parts(p).into_iter().zip(parts(n)).enumerate().rev();
                todo.extend(both.map(|(k, (p, n))| (p, n, [&way[..], &[k]].concat())));
            }
        }
    }
    Some(more)
}

/// For a proposal: those of the patterns `names` that share out all the values of `case`, a pattern at `ty`, each value to one; `None` if they do not. `case` is split
/// wherever a name has more, and a part whose index equations clash has no values.
pub(crate) fn names_that_cover(
    el: &Elab<'_>,
    st: &mut Reader<'_, '_>,
    k: &KCxt,
    (case, ty): (Pat, Val),
    names: &[Pat],
) -> Option<Vec<usize>> {
    let blanks = |n: usize| vec![Pat::Tuple(Vec::new()); n];
    let (mut todo, mut used) = (vec![case], Vec::new());
    while let Some(case) = todo.pop() {
        st.step_by(names.len() as u64);
        let beside: Vec<_> = names.iter().map(|name| beside(&case, name)).collect();
        if let Some(whole) = beside.iter().position(|it| matches!(it, Some(None))) {
            used.extend(Some(whole).filter(|k| !used.contains(k)));
            continue;
        }
        let (way, more) = beside.into_iter().flatten().flatten().next()?;
        let split = match more {
            Pat::Con {
                con: PatHead::Con(c),
                span,
                ..
            } => {
                let crate::scope::GlobalKind::Con { sort } = el.seen.row(c[0]).kind else {
                    unreachable!("written out")
                };
                let each = |c: &crate::directory::ConInfo| Pat::Con {
                    con: PatHead::Con(vec![c.global]),
                    span: *span,
                    pats: (blanks(c.fields.iter().filter(|f| f.implicit.is_none()).count())
                        .into_iter())
                    .map(ArgPat::Explicit)
                    .collect(),
                };
                el.seen
                    .directory()
                    .constructors(sort)
                    .iter()
                    .map(each)
                    .collect()
            }
            Pat::Tuple(parts) => vec![Pat::Tuple(blanks(parts.len()))],
            _ => unreachable!("written out"),
        };
        for part in split.into_iter().rev() {
            let mut whole = case.clone();
            *way.iter().fold(&mut whole, |p, k| match p {
                Pat::Con { pats, .. } => {
                    let (ArgPat::Explicit(p) | ArgPat::Named(_, p)) = &mut pats[*k];
                    p
                }
                Pat::Tuple(parts) => &mut parts[*k],
                _ => unreachable!("the way leads to a blank"),
            }) = part;
            if AnyOf::over(k).pattern(el, st, &whole, ty).is_some() {
                todo.push(whole);
            }
        }
    }
    let apart = |a: &usize, b: &usize| a <= b || beside(&names[*a], &names[*b]).is_none();
    (used.iter().all(|a| used.iter().all(|b| apart(a, b)))).then_some(used)
}
