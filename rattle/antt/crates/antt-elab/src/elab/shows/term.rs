// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words on terms (spec §4.2 to §4.8): hints for refusals, and the records of holes.
use super::determined::How;
use super::error::{ElabError, ElabErrorKind as EK};
use super::{Cx, Elab, Goal, KernelRef, View, view, view_unless_defined};
use super::{FaceIs, PFace};
use crate::ast::{Arg, Head, ImplicitBinder, LamBinder, Tm, TmRef};
use crate::elab::shows::kcx::*;
use crate::matter::{
    ShownTerm, constructor_of_wrong_type, depends_on_unadmitted, expected_function_type,
    expected_record, type_mismatch, unsupported,
};
use crate::report::{Note, NoteKind};
use crate::span::Span;
use antt_terms::syntax::{Name, SortRef, Tm as K, TmId};

/// The largest numeral that may be checked against a data type shaped like the natural numbers
/// (spec §4.5 "numerals"). The term is that many constructors deep. The bound is near where
/// `antt_terms::STACK_BYTES` of stack ends, for the kernel's check and for read-back.
pub(super) const UNARY_NUMERAL_MAX: u64 = 700_000;

/// Which of a type's leading binders its declaration has in `{ }` or `⦃ ⦄` (spec §4.11). A type does not show that, so whoever checks a part against the same type hands it on.
pub(crate) type Positions<'p> = &'p [Option<ImplicitBinder>];

impl<'a> Elab<'a> {
    // ------------------------------------------------------------------ types

    /// Adds advice to `refusal` if it says that `a` in `a [ φ ↦ u ]`, an application or a variable's or definition's name, is no type.
    #[cold]
    #[inline(never)]
    pub(super) fn of_what_is_restricted(&self, a: TmRef, mut refusal: ElabError) -> ElabError {
        if refusal.span == self.span(a)
            && matches!(refusal.kind, EK::ExpectedType)
            && matches!(
                self.ast.get(a),
                Tm::App(..) | Tm::Head(Head::Local(_) | Head::Global(..) | Head::Where(_))
            )
        {
            (refusal.message).advise_perhaps(crate::matter::scope::A_SYSTEM_AS_AN_ARGUMENT);
        }
        refusal
    }

    // ------------------------------------------------------------------ checking

    /// Adds to `refusal`, which lies in the text or type `e`, the hint of the innermost application that has one. [`Self::cut_off_by_a_call`]'s advice replaces the refusal's own.
    #[cold]
    #[inline(never)]
    pub(super) fn perhaps_left_by_a_call(&self, mut e: TmRef, refusal: &mut ElabError) {
        let (at, mut hint, mut parts) = (refusal.span, None, Vec::new());
        let (mut elims, mut instead) = (Vec::new(), None);
        let holds = |t: &&TmRef| self.span(**t).start <= at.start && at.end <= self.span(**t).end;
        // (false: `e` is the function of the application above it)
        let mut is_whole = true;
        loop {
            let ahead = self.ahead_of_an_elim.get(&self.node_key(e));
            elims.extend(ahead.map(|ahead| (e, &**ahead)));
            hint = (is_whole.then(|| self.left_by_a_call(e, refusal)).flatten())
                .or_else(|| self.a_call_is_applied(e, refusal))
                .or_else(|| {
                    (elims.iter()).find_map(|&it| self.given_to_a_hypothesis(e, it, refusal))
                })
                .or(hint);
            instead = instead.or_else(|| self.cut_off_by_a_call(e, refusal));
            parts.clear();
            self.ast.children(e, &mut parts);
            let Some(&part) = parts.iter().find(holds) else {
                break;
            };
            is_whole = !matches!(self.ast.get(e), Tm::App(f, _) if *f == part);
            e = part;
        }
        if let Some(hint) = hint.filter(|_| refusal.blames_the_text())
            && !refusal.words().contains(&hint[" — ".len()..])
        {
            // (the hint `(name …)` corrects the tactic's advice on how to call it, so it goes after that advice)
            match hint.ends_with(" …)`") && refusal.message.advice().is_some() {
                true => refusal.message.advise(hint[" — ".len()..].to_string()),
                false => refusal.hint(hint),
            }
        }
        if let Some(advice) = instead.filter(|it| !refusal.words().contains(it)) {
            refusal.message = refusal.message.without_the_advice();
            refusal.message.advise(advice);
        }
    }

    /// The advice for the application `e`, if its head is a call that ends in a word and a name with no `)` next, `rw e at f`, and `refusal` is that call's: the type of `f` is not determined.
    fn cut_off_by_a_call(&self, e: TmRef, refusal: &ElabError) -> Option<String> {
        use crate::tactic::Place;
        let &Tm::App(call, _) = self.ast.get(e) else {
            return None;
        };
        let Tm::Tactic {
            tactic,
            shape,
            args,
            ..
        } = self.ast.get(call)
        else {
            return None;
        };
        let crate::scope::GlobalKind::Tactic(shapes, _) = self.seen.row(*tactic).kind else {
            return None;
        };
        let [.., Place::Word(word), Place::Term] = shapes.get(*shape as usize)?.places else {
            return None;
        };
        let (last, code) = (*args.last()?, refusal.message.matter()?.code());
        let name = self.name_as_written(last)?;
        let after = self.src.get(self.span(last).end as usize..)?;
        (matches!(self.ast.get(last), Tm::Head(_))
            && code.ends_with("-what-it-rewrites-is-not-determined")
            && refusal.span.start == self.span(call).start
            && !after.trim_start().starts_with(')'))
        .then(|| format!("`{word}` takes one item, here `{name}`: if what follows belongs to it, put the term in parentheses, `{word} ({name} …)`"))
    }

    /// The hint for the application `e`, if `form` is an `elim [ … ]` with no scrutinee, the head of `e` is a hypothesis that a case names at a constructor with no recursive field that is a function, and `refusal` is a mismatch at the argument that stands
    /// where the form's type has an implicit position.
    fn given_to_a_hypothesis(
        &self,
        e: TmRef,
        (form, ahead): (TmRef, Positions<'_>),
        refusal: &ElabError,
    ) -> Option<String> {
        use antt_terms::data::FieldKind;
        let (
            &Tm::App(mut head, Arg::Explicit(argument)),
            Tm::Elim {
                scrut: None, cases, ..
            },
        ) = (self.ast.get(e), self.ast.get(form))
        else {
            return None;
        };
        if refusal.kind != EK::TypeMismatch || refusal.span != self.span(argument) {
            return None;
        }
        let mut before = 0;
        while let Tm::App(f, _) = self.ast.get(head) {
            (head, before) = (*f, before + 1);
        }
        let Tm::Head(Head::Local(x)) = self.ast.get(head) else {
            return None;
        };
        let (case, h) = cases.iter().find_map(|case| {
            case.pats.iter().find_map(|p| match p.pattern() {
                crate::ast::Pat::Hyp(_, h) if self.binder_id(*h) == *x => Some((case, *h)),
                _ => None,
            })
        })?;
        let crate::ast::PatHead::Con(heads) = &case.con else {
            return None;
        };
        let all_direct = |c: &crate::ast::GlobalId| match self.seen.row(*c).kernel {
            KernelRef::Con(c) => self.data_read(c.data).is_some_and(|data| {
                let a_function = |it: &_| matches!(it, FieldKind::Rec { arity: 1.., .. });
                !data.con(c).kinds.iter().any(a_function)
            }),
            _ => false,
        };
        heads.iter().all(all_direct).then_some(())?;
        // (a direct field's hypothesis takes the arguments after the matched one)
        let implicit = ahead.get(1 + before)?.as_ref()?;
        let (h, shown) = (crate::names::shown(self.text(h)), implicit.shown());
        let earlier = if before > 0 { " …" } else { "" };
        Some(match implicit.instance {
            true => format!(
                " — `{h}` is a variable: give it `{shown}` as an explicit argument (bind `{shown}` in this case's λ, and pass that name)"
            ),
            false => format!(
                " — `{h}` is a variable: give it `{shown}` as an explicit argument, as in `{h}{earlier} _ …`"
            ),
        })
    }

    /// The hint for the application `e`, if `refusal` is that its head, a tactic's call, takes no such argument: `rw e at h ?`.
    fn a_call_is_applied(&self, e: TmRef, refusal: &ElabError) -> Option<String> {
        let &Tm::App(call, Arg::Explicit(next)) = self.ast.get(e) else {
            return None;
        };
        let (at, next, code) = (
            self.span(call),
            self.span(next),
            refusal.message.matter()?.code(),
        );
        let written = self.written_briefly(at);
        (matches!(self.ast.get(call), Tm::Tactic { .. })
            && matches!(code, "applied-at-no-function-type" | "dimension-expected")
            && (refusal.span.start == at.start || refusal.span == next)
            && !written.is_empty())
        .then(|| format!(" — the call `{written}` is a whole term, and takes nothing after it: to see its type, write `let k = {written} in ?`"))
    }

    /// The hint for a tactic's bare name among the arguments of an application or a call, `suc search lem`. That the next argument may have been meant for it: for a refusal of the
    /// application or of that argument; of the call, unless the function has a place for every argument; of a later argument, if it has too few places.
    /// Else how to give it a list: where the tactic itself refused, unless its goal was undetermined.
    fn left_by_a_call(&self, mut e: TmRef, refusal: &ElabError) -> Option<String> {
        let (at, by) = (refusal.span, refusal.message.matter());
        let its_own = (by.and_then(|it| it.by_a_tactic()))
            .is_some_and(|by| by.class() != crate::matter::Class::NotDeterminedYet);
        let (begins, mut last_first) = (self.span(e).start, Vec::new());
        while let Tm::App(f, arg) = self.ast.get(e) {
            if let Arg::Explicit(a) = arg {
                last_first.push(*a);
            }
            e = *f;
        }
        let given = last_first.len();
        if let Tm::Tactic { args, .. } = self.ast.get(e) {
            last_first.extend(args.iter().rev());
        }
        let (mut next, mut found, mut at_an_argument) = (None, None, false);
        let mut a_list = None;
        for a in last_first {
            let whole = self.span(a);
            if let Tm::Tactic { tactic, args, .. } = self.ast.get(a)
                && let crate::scope::GlobalKind::Tactic(shapes, _) = self.seen.row(*tactic).kind
                && args.is_empty()
                && shapes.len() > 1
                && let Some(before) = self.src.get(..whole.start as usize)
                && !before.trim_end().ends_with('(')
                // (a statement of a `do` block, whose operator is not written)
                && self.span(e) != whole
            {
                if its_own && at == whole {
                    let name = self.written_at(whole);
                    a_list = Some(format!(
                        " — to give `{name}` a list here, put the call in parentheses, `({name} …)`"
                    ));
                }
                found = next.map(|next| (whole, next)).or(found);
            }
            next = (!matches!(self.ast.get(a), Tm::Tactic { args, .. } if args.is_empty()))
                .then_some(a);
            // (a λ that is checked against a type that is no function type is refused at its binder)
            at_an_argument |= at == whole
                || (refusal.kind == EK::ExpectedFunctionType
                    && matches!(self.ast.get(a), Tm::Lam(..))
                    && (whole.start..whole.end).contains(&at.start));
        }
        let Some((call, next)) = found else {
            return a_list;
        };
        let (item, atom) = (self.written_briefly(self.span(next)), self.ast.get(next));
        let item = match item.ends_with('…') || item.contains(' ') && !matches!(atom, Tm::Tuple(_))
        {
            true => format!("({item})"),
            false => item,
        };
        let name = self.written_at(call);
        // (the function's signature has a place for each argument)
        let has_room = |g, passes| {
            let row = self.seen.row(g);
            let of_the_blocks = self.parameters_passed(&row, passes) as usize;
            let places = row.telescope.iter().skip(of_the_blocks);
            given <= places.filter(|p| p.is_none()).count()
        };
        let fits = match self.ast.get(e) {
            Tm::Head(Head::Global(g, passes)) => Some(has_room(*g, passes)),
            _ => None,
        };
        (at.start == begins
            || at == self.span(next)
            || (at == call && fits != Some(true))
            || (at_an_argument && at.start >= call.end && fits == Some(false)))
        .then(|| {
            format!(" — `{name}` is an argument here, so it takes nothing after it: if `{item}` was meant for it, write `({name} {item})`")
        })
        .or(a_list)
    }

    /// The innermost variable that the text here can name whose type is `ty`, where `ty` is the
    /// unsolved metavariable `m` applied to distinct variables, and `m` is one that a comparison may
    /// solve. A type written for that variable is compared with `ty`, and an equation of that shape
    /// is solved at once, so it determines `ty` too.
    pub(super) fn variable_of_undetermined_type(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        m: antt_terms::syntax::MetaId,
        ty: Val,
    ) -> Option<String> {
        if self.metas.is_hole(m) || self.metas.is_awaited(m) {
            return None;
        }
        // The variables that `v` applies `m` to, if it is `m` applied to distinct variables. (Read off
        // the value as it stands. Reading it back, or computing an argument that is still
        // postponed, would count steps. An argument not yet computed counts as no variable.)
        let applied_to = |st: &mut Reader<'_, '_>, v: Val| {
            let View::Flex(n, call) = view(st, v) else {
                return None;
            };
            if n != m {
                return None;
            }
            let mut variables = Vec::new();
            for frame in st.spine(call).frames {
                let l = st
                    .var_lvl(frame.argument()?)
                    .filter(|l| !variables.contains(l))?;
                variables.push(l);
            }
            Some(variables)
        };
        let wanted = applied_to(st, ty)?;
        let names = cx.writable(self);
        (0..names.len()).rev().find_map(|level| {
            let name = names[level]?;
            let its = cx.k.lookup(st, (names.len() - 1 - level) as u32)?.ty;
            (applied_to(st, its).as_ref() == Some(&wanted))
                .then(|| self.terms().name_str(name).to_string())
        })
    }

    /// Whether this run was asked where the two types of a refusal at `span` differ.
    fn is_to_point_at(&self, span: Span) -> bool {
        (self.comparing.as_ref())
            .is_some_and(|sink| sink.point.borrow().as_ref().is_some_and(|it| it.0 == span))
    }

    /// A second run that was asked where the two types of this very refusal differ says so, and ends as a spent budget would. `ahead`: it is not known yet that they differ.
    fn point(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (actual, expected): (&Val, &Val),
        (span, types): (Span, &[String; 2]),
        ahead: bool,
    ) {
        if let Some(sink) = self.comparing.clone()
            && (sink.point.borrow().as_ref()).is_some_and(|(at, its)| *at == span && its == types)
        {
            let heard = Some(self.point_at_the_refusal(cx, st, *actual, *expected, types));
            if ahead && !matches!(heard, Some(Some(_))) {
                return;
            }
            sink.pointed.replace(heard.flatten().flatten());
            antt_values::limit::limit(antt_values::Limit::Steps);
        }
    }

    /// The mode switch's complaint: `actual` where `expected` is wanted, with the solver's reason
    /// — or, for an n-cube's extension type on one side and n nested lines (Π over 𝕀) on the
    /// other, a type and a pretype (docs/kernel/extension-types.md §10 (c)) between which nothing
    /// coerces, the η-expansion that passes between them.
    pub(super) fn mismatch(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        actual: &Val,
        expected: &Val,
        why: &super::unify::UnifyError,
        span: Span,
    ) -> ElabError {
        // (either can be of any size: printed to a message's cap, but read back whole. The note lives to the end, since the
        // hint forces both types again; `two_types` notes the same once more, for its callers that hold no note)
        let _printing = self.deciding(|| super::FailedTypes {
            at: span,
            steps: st.steps(),
        });
        let (exp, act, shown_metas) = self.two_types(cx, st, expected, actual, span, true);
        let texts = (exp.print().into_text(), act.print().into_text());
        if self.is_to_point_at(span) {
            let types = [texts.0.clone(), texts.1.clone()];
            self.point(cx, st, (actual, expected), (span, &types), false);
        }
        use crate::matter::{Compared, SideIs};
        let (compared, are) = (Compared::Types, [SideIs::Expected, SideIs::Found]);
        let sides = [(are[0].words(), &*texts.0), (are[1].words(), &*texts.1)];
        let values = [*expected, *actual];
        let further = self.two_types_further_on(cx, st, [&texts.0, &texts.1], &shown_metas);
        let printed = &shown_metas.printed;
        // (where the universes differ, what the two compute to tells nothing)
        let universes = matches!(why, super::unify::UnifyError::SolutionUniverse { .. });
        if !universes {
            self.compute_sides_later(cx, st, span, compared.words(), sides, printed, values);
            self.the_sides_are(compared, are);
        }
        let a_cube_and_lines = self.line_vs_cube(cx, st, expected, actual);
        let shown: Vec<TmId> = shown_metas.printed.iter().map(|(t, _)| *t).collect();
        let both = <[TmId; 2]>::try_from(&shown[..]).ok();
        let levels = (both.filter(|_| matches!(why, super::unify::UnifyError::Mismatch)))
            .and_then(|both| self.levels_apart(both));
        let why = levels.as_ref().unwrap_or(why);
        let hint: super::error::Why = match a_cube_and_lines {
            // the finding's own hint comes first, in the solver's reason's place; then whose each shown `?N` is
            Some(_) => self.whose(&shown_metas).into(),
            // the solver's reason comes first, then whose each shown `?N` is that the reason has not named
            None => self.because_and_whose(why, &shown_metas),
        };
        let suggested = self.what_the_two_types_suggest(cx, st, values, both, span);
        if suggested.apart {
            // (where the two are types of different kinds, computing `a ≡ b` to `Path A a b` tells nothing)
            self.leave_as_quoted(suggested.an_equation);
        }
        // (where neither type was written out there is nothing to look through; no unfolding changes a level)
        let shut = match (
            suggested.apart || levels.is_some() || universes,
            shown.is_empty(),
        ) {
            (true, _) => super::error::Legend::default(),
            (false, true) => self.shut_among_all_mentioned(cx),
            (false, false) => self.shut_here((cx, cx.k.theory()), &shown, suggested.of_numbers),
        };
        let shut = suggested.hint.then(shut);
        // (a type that was written out whole is among `printed`; one that was written out only so far is a term all the same)
        let terms = [&exp, &act]
            .iter()
            .all(|side| matches!(side, crate::message::Part::Term(_)));
        // (no part at all where there is nothing to say: an empty string among a message's parts can take another's plain reading)
        let so_far = match terms && shown_metas.printed.len() < 2 {
            true => crate::m![super::quoted_so_far()],
            false => crate::message::Parts::default(),
        };
        let refusal =
            self.noting_what_has_holes(cx, st, &shown_metas, (None, values), hint, |hint| {
                let refusal =
                    hint.then(shut.clone())
                        .finds(span, |reason| type_mismatch::Finding::OfATerm {
                            expected: ShownTerm::of(&exp),
                            actual: ShownTerm::of(&act),
                            a_cube_and_lines,
                            reason,
                            quoted_so_far: !so_far.is_empty(),
                        });
                match &further {
                    _ if levels.is_some() || universes => {
                        refusal.with_sides_as_data(Some(exp.clone()), Some(act.clone()))
                    }
                    Some(further) => {
                        refusal.with_sides_that_part_further_on(exp.clone(), act.clone(), further)
                    }
                    None => refusal.with_sides(Some(exp.clone()), Some(act.clone())),
                }
            });
        self.with_what_was_looked_up(cx, st, values, refusal)
    }

    /// If one of the two types is an n-ary extension type and the other begins with at least n
    /// Πs over `𝕀`, that n (for the η-expansion hint of a line/cube mismatch).
    fn line_vs_cube(&self, cx: &Cx, st: &mut Reader<'_, '_>, a: &Val, b: &Val) -> Option<usize> {
        let arity = |st: &mut Reader<'_, '_>, v: &Val| match view(st, *v) {
            View::Ext(node) => Some(st.m.binds(node)),
            _ => None,
        };
        // whether `v` starts with n Π-over-𝕀 binders (instantiating each at a fresh dimension)
        // whose body is not itself an n-ary extension type (then the λ-advice would be wrong: the
        // user under-applied a function INTO the cube rather than confusing line and cube)
        let n_lines = |st: &mut Reader<'_, '_>, v: &Val, n: usize| {
            let (mut cx2, mut ty) = (cx.clone(), *v);
            for _ in 0..n {
                let View::Pi { name, dom, cod } = view(st, ty) else {
                    return false;
                };
                if !matches!(view_unless_defined(st, dom), View::IType) {
                    return false;
                }
                cx2 = cx2.bind_hidden(st, name, dom);
                let x = self.last_entry(&cx2, st);
                ty = st.inst(cod, x);
            }
            !matches!(view(st, ty), View::Ext(m) if st.m.binds(m) == n)
        };
        if let Some(n) = arity(st, a)
            && n_lines(st, b, n)
        {
            return Some(n);
        }
        if let Some(n) = arity(st, b)
            && n_lines(st, a, n)
        {
            return Some(n);
        }
        None
    }

    /// `e`, a node of the arena in hand, with that arena.
    pub(crate) fn node_key(&self, e: TmRef) -> (usize, TmRef) {
        (std::ptr::from_ref(self.ast) as usize, e)
    }

    /// Moves a boundary refusal's two sides to the place that it points at. For `e` in `λ ī x̄. e`, where the cube takes `ī` alone and
    /// `sides` are elements of its family `ty` on a face: returns `cx`, the face's context, extended by `x̄`, `ty` at them, and each side applied to them. So on that face what
    /// the refusal quotes has the type of the place. `None`, and the sides stay as they are, if a binder is a pattern or the binders stop inside a cube's dimensions.
    pub(super) fn at_the_further_binders(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        mut further: &[LamBinder],
        mut ty: Val,
        mut sides: [Val; 2],
    ) -> Option<(Cx, Val, [Val; 2])> {
        if further.is_empty() {
            return None;
        }
        let token = |b: &LamBinder| match b {
            LamBinder::Name(tok) | LamBinder::Anon(tok) | LamBinder::Typed { name: tok, .. } => {
                Some((*tok, matches!(b, LamBinder::Anon(_))))
            }
            _ => None,
        };
        let mut cx = cx.clone();
        while let Some(first) = further.first() {
            match view(st, ty) {
                View::Pi {
                    name: pi_name,
                    dom,
                    cod,
                } => {
                    if let View::PrfType(_) = view_unless_defined(st, dom) {
                        return None;
                    }
                    let (tok, anon) = token(first)?;
                    let (name, shown) = match anon {
                        true => (self.anon(), pi_name),
                        false => (self.name(tok), self.name(tok)),
                    };
                    cx = cx.bind_written(st, name, self.binder_id(tok), shown, dom, None);
                    let x = self.last_entry(&cx, st);
                    ty = st.inst(cod, x);
                    sides = sides.map(|side| st.m.app(side, x));
                    further = &further[1..];
                }
                View::Ext(node) => {
                    let arity = st.m.binds(node);
                    let dims = further.get(..arity)?;
                    let mut is = Vec::with_capacity(arity);
                    for b in dims {
                        let (tok, anon) = token(b)?;
                        let name = if anon { self.anon() } else { self.name(tok) };
                        cx = cx.bind_id(st, name, self.binder_id(tok), Val::INTERVAL);
                        is.push(self.last_entry(&cx, st));
                    }
                    ty = st.dims(node, &is);
                    let is = st.m.run_of(&is);
                    sides = sides.map(|side| st.m.ext_app(side, is, node));
                    further = &further[arity..];
                }
                _ => return None,
            }
        }
        Some((cx, ty, sides))
    }

    /// Adds each of `names`, the hypotheses that the message tells of, to `refusal.related` as not in scope: no text names one, so a
    /// term that shows it does not paste back.
    pub(super) fn with_unnamed_hyps(mut refusal: ElabError, names: &[String]) -> ElabError {
        (refusal.related).extend(names.iter().map(|h| super::error::Related::NotInScope {
            name: crate::names::shown(h).into_owned(),
        }));
        refusal
    }

    /// The entry the innermost binder of `cx` stands for (a fresh variable, dimension or
    /// cofibration variable), for instantiating a codomain closure at it.
    pub(super) fn last_entry(&self, cx: &Cx, st: &mut Reader<'_, '_>) -> Val {
        cx.k.value(st, 0)
    }

    /// The type of the field `f` of `t`, whose type `ty` is in head form.
    fn field_ty(&self, cx: &Cx, st: &mut Reader<'_, '_>, ty: Val, t: TmId, f: Name) -> Val {
        let (t, f) = (cx.k.lazy(st, t), st.m.name(&self.terms().name_str(f)));
        st.m.field_by_name(ty, t, f).expect("it has that field")
    }

    /// Is this spine headed by a constructor — for the constructor rule to check? A constructor
    /// SECTION counts standing alone (the rule peels its places off the expected type), not applied
    /// to arguments: that is its λ met by arguments, whose type would have to be inferred.
    pub(super) fn con_headed(&self, mut e: TmRef) -> bool {
        let mut applied = false;
        loop {
            match self.ast.get(e) {
                Tm::Head(Head::Con(_)) => return true,
                Tm::App(f, _) => {
                    applied = true;
                    e = *f;
                }
                Tm::OpApp {
                    op: Head::Con(_),
                    args,
                    ..
                } => return !applied || args.iter().all(Option::is_some),
                _ => return false,
            }
        }
    }

    /// How many EXPLICIT arguments the constructor spine `e` writes (named and level arguments
    /// aside; an operator application's operands count).
    pub(super) fn con_written_explicit(&self, mut e: TmRef) -> usize {
        let mut n = 0usize;
        loop {
            match self.ast.get(e) {
                Tm::App(f, a) => {
                    if matches!(a, Arg::Explicit(_)) {
                        n += 1;
                    }
                    e = *f;
                }
                Tm::OpApp { args, .. } => return n + args.iter().filter(|a| a.is_some()).count(),
                _ => return n,
            }
        }
    }

    /// The candidates for the constructor heading `e` (which [`Self::con_headed`] vouched for).
    pub(super) fn con_candidates(&self, mut e: TmRef) -> Vec<crate::ast::GlobalId> {
        loop {
            match self.ast.get(e) {
                Tm::App(f, _) => e = *f,
                Tm::Head(Head::Con(cs))
                | Tm::OpApp {
                    op: Head::Con(cs), ..
                } => return cs.clone(),
                _ => return Vec::new(),
            }
        }
    }

    /// The name and span of the constructor heading `e` (which [`Self::con_headed`] vouched for).
    pub(super) fn con_head(&self, mut e: TmRef) -> (String, Span) {
        loop {
            match self.ast.get(e) {
                Tm::App(f, _) => e = *f,
                Tm::Head(Head::Con(cs))
                | Tm::OpApp {
                    op: Head::Con(cs), ..
                } => return (self.constructor_as_written(cs, e), self.span(e)),
                _ => return ("?".to_string(), self.span(e)),
            }
        }
    }

    /// How each of `candidates`, if there are several, is written so that it alone is meant: behind its data type. One whose type cannot be named here is left out.
    #[cold]
    pub(super) fn behind_their_types(
        &self,
        cx: &Cx,
        candidates: &[crate::ast::GlobalId],
    ) -> Vec<crate::matter::NamedItem> {
        let behind = |c: &crate::ast::GlobalId| {
            let row = self.seen.row(*c);
            let KernelRef::Con(con) = row.kernel else {
                return None;
            };
            let data = self.data_read(con.data)?;
            let sort = self.said_in(cx, &data.sorts[data.con(con).sort as usize].name);
            let own = crate::names::written(antt_text::names::bare(row.name));
            (!sort.is_a_mark()).then(|| format!("{sort}.{own}"))
        };
        let several = candidates.iter().filter(|_| candidates.len() > 1);
        let each: std::collections::BTreeSet<String> = several.filter_map(behind).collect();
        each.iter().map(|it| self.named_so(it, None)).collect()
    }

    /// Is this a constructor section with places open (a λ: checked against a determined type by
    /// the core; synthesized, where it must be, through the constructor's function form)?
    fn open_con_section(&self, e: TmRef) -> bool {
        matches!(self.ast.get(e), Tm::OpApp { op: Head::Con(_), args, .. } if args.iter().any(Option::is_none))
    }

    /// A point constructor of ONE admitted data type, or a path constructor of one dimension of
    /// one, heading `e` in PREFIX form (`c a b`, not an operator application): its global, the
    /// explicit arguments written, its explicit fields, its dimensions.
    fn con_prefix_shape(&self, e: TmRef) -> Option<(crate::ast::GlobalId, usize, usize, usize)> {
        let (mut cur, mut written) = (e, 0usize);
        let cs = loop {
            match self.ast.get(cur) {
                Tm::App(f, a) => {
                    written += matches!(a, Arg::Explicit(_)) as usize;
                    cur = *f;
                }
                Tm::Head(Head::Con(cs)) => break cs,
                _ => return None,
            }
        };
        let [c] = cs.as_slice() else { return None };
        let gl = self.seen.row(*c);
        let KernelRef::Con(cref) = gl.kernel else {
            return None;
        };
        let dims = self.data_read(cref.data)?.con(cref).dims as usize;
        if dims > 1 {
            return None;
        }
        let nexp = gl.telescope.iter().filter(|p| p.is_none()).count();
        Some((*c, written, nexp, dims))
    }

    /// Has the constructor `c` a function form as an OPERATOR or in a
    /// section? — a POINT constructor of an admitted data type with at least one field.
    fn con_function_formable(&self, c: crate::ast::GlobalId) -> bool {
        let gl = self.seen.row(c);
        let KernelRef::Con(cref) = gl.kernel else {
            return false;
        };
        !gl.telescope.is_empty()
            && self
                .data_read(cref.data)
                .is_some_and(|d| d.con(cref).dims == 0)
    }

    /// A single formable point constructor in OPERATOR form with every place filled, heading `e`
    /// short of its fields — `a ⊞ b` for a constructor of three explicit fields, alone or applied
    /// to fewer further arguments than remain: a function head like the prefix form,
    /// applied by the spine's operator-application arm.
    fn con_op_short(&self, e: TmRef) -> bool {
        let (mut cur, mut written) = (e, 0usize);
        loop {
            match self.ast.get(cur) {
                Tm::App(f, a) => {
                    written += matches!(a, Arg::Explicit(_)) as usize;
                    cur = *f;
                }
                Tm::OpApp {
                    op: Head::Con(cs),
                    args,
                    ..
                } => {
                    let [c] = cs.as_slice() else { return false };
                    if args.iter().any(Option::is_none) || !self.con_function_formable(*c) {
                        return false;
                    }
                    written += args.len();
                    let nexp = self
                        .seen
                        .row(*c)
                        .telescope
                        .iter()
                        .filter(|p| p.is_none())
                        .count();
                    return written < nexp;
                }
                _ => return false,
            }
        }
    }

    /// `fields`, a record's, as data of a message.
    pub(crate) fn fields_as_data(&self, fields: &[Name]) -> Vec<crate::matter::NamedItem> {
        let one = |field: &Name| self.label_named(&self.terms().name_str(*field));
        fields.iter().map(one).collect()
    }

    /// Does the single-constructor form `e` STATE A TYPE OF ITS OWN where none is determined
    /// (§4.5)? — a point constructor of one admitted data type in prefix form (applied or
    /// bare), in operator form short of its fields, or a section of one: each synthesizes (its
    /// data type, the Π over its missing fields, or the arity error), so where it is checked
    /// against a type not yet determined it takes the mode switch a function application takes.
    /// (Not a path constructor, though one of one dimension synthesizes too: a text in which one
    /// waits for such a type to be determined, and then goes by it, is admitted, and the
    /// mode switch would decide the type at once.)
    fn con_states_own_type(&self, e: TmRef) -> bool {
        (self.con_prefix_shape(e)).is_some_and(|(.., dims)| dims == 0)
            || self.con_op_short(e)
            || matches!(self.ast.get(e), Tm::OpApp { op: Head::Con(cs), args, .. }
                if args.iter().any(Option::is_none)
                    && cs.len() == 1
                    && self.con_function_formable(cs[0]))
    }

    /// The first explicit field that `places` arguments do not reach, if an implicit field follows it.
    pub(super) fn missing_before_an_implicit_field(
        skeleton: &[Option<ImplicitBinder>],
        places: usize,
    ) -> Option<usize> {
        let explicit = skeleton.iter().enumerate().filter(|(_, p)| p.is_none());
        (explicit.map(|(k, _)| k).nth(places))
            .filter(|k| skeleton[*k..].iter().any(Option::is_some))
    }

    /// Adds the hint of [`Self::at_a_missing_field`] to the refusal of the call `e`, if an argument is a constructor that lacks an explicit field ahead of an implicit one: it may have
    /// decided a part of `e`'s type.
    #[cold]
    #[inline(never)]
    pub(super) fn beside_a_short_constructor(&self, refusal: ElabError, e: TmRef) -> ElabError {
        // (with each part: whether it is the head of an application)
        let mut todo = vec![(e, false)];
        while let Some((part, applied)) = todo.pop() {
            if !applied && self.con_states_own_type(part) && !self.open_con_section(part) {
                let (c, written) = (
                    self.con_candidates(part)[0],
                    self.con_written_explicit(part),
                );
                let fields = self.seen.row(c).telescope;
                if let Some(k) = Self::missing_before_an_implicit_field(fields, written) {
                    return self.at_a_missing_field(refusal, (c, part), k..=fields.len());
                }
            }
            match self.ast.get(part) {
                Tm::App(f, Arg::Explicit(a)) => todo.extend([(*f, true), (*a, false)]),
                Tm::App(f, _) => todo.push((*f, true)),
                Tm::OpApp { args, .. } => todo.extend(args.iter().flatten().map(|a| (*a, false))),
                _ => {}
            }
        }
        refusal
    }

    /// If one of the fields of `c` in `missing` is implicit, adds the hint that binders fill implicit fields too. `missing`: from the first missing field to the one that was refused.
    /// `name_at`: a text that `c` heads.
    #[cold]
    #[inline(never)]
    pub(super) fn at_a_missing_field(
        &self,
        mut refusal: ElabError,
        (c, name_at): (crate::ast::GlobalId, TmRef),
        missing: std::ops::RangeInclusive<usize>,
    ) -> ElabError {
        let fields = self.seen.row(c).telescope.iter().take(missing.end() + 1);
        if let Some(field) = fields.skip(*missing.start()).flatten().next()
            && refusal.kind == EK::TypeMismatch
        {
            let (c, field) = (self.con_head(name_at).0, field.shown());
            refusal.hint(format!(" — `{c}` lacks an explicit argument, so it also takes `{field}` as an argument: to leave `{field}` out, write a λ that gives `{c}` all its explicit arguments"));
        }
        refusal
    }

    /// The refusal of a constructor checked against something that is not a data type. `whole`: when the core peeled binders
    /// to reach `expected`, the unpeeled type and its context. It is shown instead, since `expected` may mention variables that the
    /// source does not bind.
    #[cold]
    #[inline(never)]
    pub(super) fn not_a_data_type(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        expected: &Val,
        whole: Option<(&Cx, &Val)>,
        candidates: &[crate::ast::GlobalId],
        (head, span): (TmRef, Span),
    ) -> ElabError {
        let (shown, metas) = match whole {
            Some((outer, whole)) => self.shown(outer, st, whole, false),
            None => self.shown(cx, st, expected, false),
        };
        let name = self.constructor_as_written(candidates, head);
        let owners = self.owners_of(cx, candidates);
        let stuck = self.waits_on(cx, st, *expected);
        let refl_at_a_path = self.refl_at_a_path(st, candidates, whole.or(Some((cx, expected))));
        self.whose(&metas)
            .then(stuck)
            .finds(span, |reason| {
                constructor_of_wrong_type::Finding::AtNoDataType {
                    constructor: Box::new(self.named_so(&name, None)),
                    of: owners,
                    expected: ShownTerm::of(&shown),
                    beneath_binders: whole.is_some(),
                    refl_at_a_path,
                    reason,
                }
            })
            .with_sides(Some(shown), None)
    }

    /// Whether `candidates` are `Prim.refl` alone, and `whole` is an extension type, as a path's is.
    fn refl_at_a_path(
        &self,
        st: &mut Reader<'_, '_>,
        candidates: &[crate::ast::GlobalId],
        whole: Option<(&Cx, &Val)>,
    ) -> bool {
        let of_id = |c: &crate::ast::GlobalId| match self.seen.row(*c).kernel {
            KernelRef::Con(con) => {
                (self.data_read(con.data)).is_some_and(|d| &*d.sorts[0].name == "Prim.Id")
            }
            _ => false,
        };
        candidates.iter().all(of_id)
            && whole.is_some_and(|(_, ty)| matches!(view(st, *ty), View::Ext(_)))
    }

    /// The name by which a refusal speaks of a constructor's candidates: the name as it is written at `node`, the head or the operator application
    /// that they stand in. A `use` line can rename a constructor (`use MA.{a1 as t}`), so a candidate's own name may be one that the
    /// reader did not write. In operator form the name is put together from its written parts, with a hole where an operand stands: `◌⊕◌` for
    /// `l ⊕ r`, and for the sections `(l ⊕◌)` and `(◌⊕ r)`. Where there is no text, or the name cannot be put together, it is the first candidate's own name. Either way it comes as a
    /// text writes it, escapes and all ([`crate::names::written`]), and a message states it as it is.
    pub(super) fn constructor_as_written(
        &self,
        candidates: &[crate::ast::GlobalId],
        node: TmRef,
    ) -> String {
        self.name_as_written(node).unwrap_or_else(|| {
            crate::names::written(self.seen.row(candidates[0]).name).into_owned()
        })
    }

    /// The name as it is written at `node`, a head or an operator application ([`Self::constructor_as_written`]). `None`: there is no text, or the name cannot
    /// be put together.
    pub(super) fn name_as_written(&self, node: TmRef) -> Option<String> {
        self.name_as_written_in(self.ast, node)
    }

    /// [`Self::name_as_written`] of a node of `ast`, which may be the arena of another member of the `mutual` block.
    pub(super) fn name_as_written_in(&self, ast: &crate::ast::Ast, node: TmRef) -> Option<String> {
        // (one word, without the brackets that a span may take in: more than that is no name)
        let word = |at: Span| {
            let w = self.written_at(at).trim_matches(['(', ')']);
            (!w.is_empty() && !w.contains(char::is_whitespace)).then_some(w)
        };
        match ast.get(node) {
            // (what stands at its place is another's text: a set's name at a member's, a statement at a `do` block's operator's)
            _ if ast.stands_in_no_text(node) => None,
            Tm::Head(_) => word(ast.span(node)).map(str::to_string),
            // (an opened field: the text has its name)
            Tm::Proj(..) if ast.is_an_opened_field(node) => {
                word(ast.span(node)).map(str::to_string)
            }
            Tm::OpApp { parts, args, .. } => {
                let words = (parts.iter().map(|p| word(*p))).collect::<Option<Vec<_>>>()?;
                // (a section is one word, `⊗◌`, which holds its parts and its open places: it is cut into its parts)
                let written: Vec<&str> = (words.iter())
                    .flat_map(|word| antt_text::atoms::atoms(word))
                    .collect();
                // parts and places alternate. With as many of the one as of the other, an operand that is written says which comes first
                let (p, h) = (written.len(), args.len());
                let place_first = match (
                    args.first().copied().flatten(),
                    args.last().copied().flatten(),
                ) {
                    _ if h == p + 1 => true,
                    _ if h + 1 == p => false,
                    _ if h != p => return None,
                    // (or a section's word, if it begins with an open place)
                    _ if words.first()?.starts_with(antt_text::atoms::HOLE) => true,
                    (Some(a), _) => ast.span(a).start < parts.first()?.start,
                    (None, Some(b)) => ast.span(b).start < parts.last()?.start,
                    _ => return None,
                };
                // (the module before the first part stands before the whole name)
                let (module, first) = written.first()?.rsplit_once('.').unzip();
                let mut name = module.map_or(String::new(), |it| format!("{it}."));
                let rest = written.iter().skip(usize::from(first.is_some())).copied();
                let mut written = first.into_iter().chain(rest);
                for k in 0..p + h {
                    name.push_str(match (k % 2 == 0) == place_first {
                        true => "◌",
                        false => written.next().expect("counted"),
                    });
                }
                Some(name)
            }
            _ => None,
        }
    }

    /// The data types that declare the candidates of a constructor's name, as a datum of a message; none, if none of them is admitted. So that a reader who meant a definition
    /// of the same spelling, not in scope, sees what the name in scope is.
    fn owners_of(
        &self,
        cx: &Cx,
        candidates: &[crate::ast::GlobalId],
    ) -> constructor_of_wrong_type::Owners {
        let mut owners: Vec<String> = candidates
            .iter()
            .filter_map(|c| match self.seen.row(*c).kernel {
                KernelRef::Con(cr) => self.data_read(cr.data).map(|d| {
                    d.sorts[d.cons[cr.con as usize].sort as usize]
                        .name
                        .to_string()
                }),
                _ => None,
            })
            .collect();
        // (by name, not in the order of the imports that brought the candidates in)
        owners.sort();
        owners.dedup();
        constructor_of_wrong_type::Owners(owners.iter().map(|o| self.named_in(cx, o)).collect())
    }

    /// The refusal of a constructor's name, at `head_span`, none of whose `candidates` builds `expected`.
    #[cold]
    #[inline(never)]
    pub(super) fn of_another_data_type(
        &mut self,
        (outer_cx, cx): (&Cx, &Cx),
        st: &mut Reader<'_, '_>,
        (expected, sort): (&Val, SortRef),
        whole: Option<(&Cx, &Val)>,
        candidates: &[crate::ast::GlobalId],
        (name_at, head_span): (TmRef, Span),
    ) -> ElabError {
        let name = self.constructor_as_written(candidates, name_at);
        let (shown, shown_metas) = match whole {
            Some((outer, whole)) => self.show_val_metas(outer, st, whole),
            None => self.show_val_metas(cx, st, expected),
        };
        // two data types of ONE spelling (the prelude's `Dec` beside an imported `Dec` whose
        // constructors were not imported): name whose constructor the `yes` in scope is, or
        // the message reads "`yes` is not a constructor of Dec"
        let expected_name: Option<String> = self
            .data_read(sort.data)
            .map(|d| d.sorts[sort.sort as usize].name.to_string());
        let owners: Vec<String> = candidates
            .iter()
            .filter_map(|c| match self.seen.row(*c).kernel {
                KernelRef::Con(cr) => self.data_read(cr.data).map(|d| {
                    d.sorts[d.cons[cr.con as usize].sort as usize]
                        .name
                        .to_string()
                }),
                _ => None,
            })
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect();
        let refl_at_a_path = self.refl_at_a_path(st, candidates, whole);
        let bare = |n: &str| n.rsplit('.').next().unwrap_or(n).to_string();
        let same_spelling = expected_name
            .as_deref()
            .is_some_and(|e| owners.iter().any(|o| o != e && bare(o) == bare(e)));
        // (the expected type, if it has a constructor of that name too)
        let its_own = (self.data_read(sort.data))
            .is_some_and(|d| {
                (d.cons.iter()).any(|c| c.sort == sort.sort && bare(&c.name) == bare(&name))
            })
            .then(|| self.said_in(outer_cx, expected_name.as_deref().unwrap_or_default()))
            .filter(|data| !same_spelling && !data.is_a_mark());
        let refusal = (self.whose(&shown_metas).finds(head_span, |reason| {
            constructor_of_wrong_type::Finding::OfAnotherDataType {
                constructor: Box::new(self.named_so(&name, None)),
                of: self.owners_of(cx, candidates),
                of_the_same_spelling: same_spelling,
                expected: ShownTerm::of(&shown),
                // (beneath peeled binders: the data type is the one that the expected type ends in, named when it is known)
                ends_in: whole.map(|_| {
                    let data_type =
                        (expected_name.as_deref()).map(|data| self.named_in(outer_cx, data));
                    Box::new(constructor_of_wrong_type::EndsIn {
                        data_type,
                        refl_at_a_path,
                    })
                }),
                reason,
            }
        }))
        .with_sides(Some(shown), None);
        match its_own {
            Some(data) => refusal.advise(format!(
                "write `{data}.{}` for the one that `{data}` has",
                crate::names::shown(&bare(&name))
            )),
            None => refusal,
        }
    }

    /// [`Self::at_another_index`] of the two types alone.
    pub(super) fn index_of_a_constructor(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        constructor: crate::matter::NamedItem,
        [target, expected]: [Val; 2],
        e: &super::unify::UnifyError,
        span: Span,
    ) -> ElabError {
        // (an expected type that was open at the constructor may have come to be another type)
        let (sort, app, its) = match (view(st, expected), view(st, target)) {
            (
                View::Data { sort, app },
                View::Data {
                    sort: built,
                    app: its,
                },
            ) if sort == built => (sort, app, its),
            _ => return self.mismatch(cx, st, &target, &expected, e, span),
        };
        let nparams = self.data_read(sort.data).expect("admitted").nparams();
        let former = self.mk(span, K::DataTy(sort, app.levels));
        let former = cx.k.eval(st, former);
        let former = st.m.apps(former, app.args[..nparams].iter().copied());
        let (of, types) = ((app, former, &its.args[nparams..]), (target, &expected));
        self.at_another_index(cx, st, &|_| constructor.clone(), of, types, e, span)
    }

    /// The refusal of a constructor whose `target`, at the indices `mine`, is not `expected`.
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn at_another_index(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        constructor: &dyn Fn(&Self) -> crate::matter::NamedItem,
        (app, at_the_parameters, mine): (App, Val, &[Val]),
        (target, expected): (Val, &Val),
        e: &super::unify::UnifyError,
        span: Span,
    ) -> ElabError {
        let nparams = app.args.len() - mine.len();
        // The message names the first index that differs from the expected type's as the two stand, else the first that is not known
        // to be equal, else it compares the two whole types. It looks no further than an index that is not known to be equal and
        // that a later index's type mentions.
        let (formation, all) = st.m.function(app.whole);
        let mut fty = st.m.along(formation, all.to(nparams), false);
        let (mut differs, mut open, mut types) = (None, None, Vec::new());
        for (k, &m) in mine.iter().enumerate() {
            let View::Pi { dom, cod, .. } = view(st, fty) else {
                break;
            };
            types.push(dom);
            let theirs = app.args[nparams + k];
            let stands = super::unify::as_they_stand(cx, st, Some(dom), m, theirs);
            match stands {
                super::unify::AsTheyStand::Equal => {}
                super::unify::AsTheyStand::Differ => {
                    differs = Some(k);
                    break;
                }
                super::unify::AsTheyStand::Open => {
                    open = open.or(Some(k));
                    if st.names_its_variable(cod) {
                        break;
                    }
                }
            }
            fty = st.inst(cod, theirs);
        }
        let Some(k) = differs.or(open) else {
            return self.mismatch(cx, st, &target, expected, e, span);
        };
        let (mine, theirs) = (mine[k], app.args[nparams + k]);
        let constructor = constructor(self);
        let [(m, mut in_text_order), (t, theirs_metas)] =
            self.show_two_vals_metas_capped(cx, st, None, &mine, &theirs);
        let (x, expected_metas) = self.show_val_metas(cx, st, expected);
        in_text_order.extend(expected_metas);
        // (the expected type as the data type that it is, where it is written otherwise: `Inv n 0` is `Le 1 n`)
        let as_data =
            st.m.apps(at_the_parameters, app.args[nparams..].iter().copied());
        let (as_data, as_data_metas) = self.show_val_metas(cx, st, &as_data);
        // (not one that was not written out, nor a long one: the two indices are quoted short, and this would print them whole)
        let text = as_data.print();
        let says_nothing = text == x.print()
            || text.len() > crate::report::UNLIKE_CAP
            || text.starts_with(super::NOT_SHOWN);
        if !says_nothing {
            in_text_order.extend(as_data_metas);
        }
        in_text_order.extend(theirs_metas);
        let why = self.because_and_whose(e, &in_text_order);
        let texts = (m.print(), t.print());
        use crate::matter::{Compared, SideIs};
        let are = [SideIs::OfTheConstructor, SideIs::OfTheExpectedType];
        let sides = [(are[0].words(), &*texts.0), (are[1].words(), &*texts.1)];
        let printed = &in_text_order.printed;
        let indices = Compared::Indices.words();
        self.compute_sides_later(cx, st, span, indices, sides, printed, [mine, theirs]);
        self.the_sides_are(Compared::Indices, are);
        if differs.is_none() {
            self.the_sides_were_not_found_to_differ();
        }
        // (the index that the message speaks of, at its own type: the loop above went no further than an index that a later one's type mentions)
        let compared = (Some(types[k]), [mine, theirs]);
        self.noting_what_has_holes(cx, st, &in_text_order, compared, why, |why| {
            why.finds(span, |reason| type_mismatch::Finding::IndexOfAConstructor {
                constructor: Box::new(constructor.clone()),
                lands_at: ShownTerm::of(&m),
                position: k + 1,
                expected: ShownTerm::of(&x),
                as_data: (!says_nothing).then(|| ShownTerm::of(&as_data)),
                wanted: ShownTerm::of(&t),
                reason,
            })
            .beginning_with_where_they_differ(
                Compared::Indices,
                [
                    (SideIs::OfTheConstructor, &m),
                    (SideIs::OfTheExpectedType, &t),
                ],
            )
            .with_sides(Some(x.clone()), None)
        })
    }

    /// An `elim` with no written motive was `refused`, or holes were met in it. If its scrutinee is a
    /// term and no variable: a note that no pattern takes the term's place in the cases' goals (spec §4.10), and
    /// the two ways on. Only where a goal may depend on the term: the refusal's words, or the goal of a hole in a case, show a
    /// variable that the text can write there; and, at holes alone, the term's head, if that is no definition or gives evidence ([`Self::gives_evidence`]). (A goal that hides the term in a definition is told once it is refused.) That is read off what is printed already, so the note costs the declaration no
    /// step. (Out of line: `check` goes as deep as the term.)
    #[cold]
    #[inline(never)]
    pub(super) fn note_an_elim_at_a_term(
        &mut self,
        cx: &Cx,
        scrut: Option<TmRef>,
        refused: Option<&ElabError>,
        whole: Span,
    ) {
        let Some(scrut) = scrut else { return };
        if matches!(self.ast.get(scrut), Tm::Head(Head::Local(_))) {
            return;
        }
        let mut head = scrut;
        while let Tm::App(f, _) = self.ast.get(head) {
            head = *f;
        }
        let written = self.written_at(self.span(head));
        let (item, word) = match self.ast.get(head) {
            Tm::Head(Head::Global(g, _)) => {
                (Some(*g), written.rsplit('.').next().unwrap_or(written))
            }
            Tm::OpApp {
                op: Head::Global(g, _),
                parts,
                ..
            } => (
                Some(*g),
                parts.first().map_or(written, |it| self.written_at(*it)),
            ),
            _ => (None, written),
        };
        let word = antt_text::atoms::atoms(word).next().unwrap_or(word);
        let evidence =
            (refused.is_none() && item.is_none_or(|g| self.gives_evidence(g))).then_some(word);
        let at = self.ast.span(scrut);
        let in_cases =
            (self.goals.iter()).filter(|g| g.span.start >= at.end && whole.covers(g.span));
        let printed: Vec<String> = (refused.map(|e| e.message.finding()).into_iter())
            .chain(in_cases.filter_map(|g| Some(g.goal.as_ref()?.glued.clone())))
            .collect();
        // (`cx` is that of a text in a case: what the `elim` binds itself is no variable of its goal)
        let outside = |at: u32| at < whole.start || whole.end <= at;
        let variables: Vec<_> = (cx
            .reach()
            .writable_in(self.terms(), cx.k.lvl().0)
            .into_iter())
        .flatten()
        .filter(|it| it.1.place().is_none_or(outside))
        .map(|it| self.terms().name_str(it.0))
        .collect();
        let shows_one = |text: &String| {
            (variables.iter()).any(|v| crate::report::a_print_names(text, v))
                && evidence.is_none_or(|head| crate::report::a_print_shows(text, head))
        };
        let note = "this `elim` is on a term, not a variable, so no pattern takes the term's place in the cases' goals. If a goal depends on it, pass the term and `refl` to a helper written by clauses, `go e refl`, and rewrite by the equation that each clause then has; or state the motive, `elim e as (λ x. …) [ … ]`";
        if printed.iter().any(shows_one) {
            self.note_once(Note::new(at, NoteKind::ElimOnATerm, note));
        }
    }

    /// Whether the declared result of `g` names an explicit argument, as that of `dec_le a b : Dec (a ≤ b)` does, so that an `elim`'s cases get what they need from their patterns.
    fn gives_evidence(&self, g: crate::ast::GlobalId) -> bool {
        let (row, ts, mut named) = (self.seen.row(g), self.terms(), false);
        if let Some(ty) = self.declared_type(row.kernel) {
            let (binders, result) = super::termmap::peel_telescope(ts, ty);
            super::derived::free_levels(ts, result, binders.len() as u32, &mut |l| {
                named |= row.telescope.get(l as usize).is_none_or(Option::is_none)
            });
        }
        named
    }

    /// The goal a hole at `span` leaves (spec §7.2): the context, what is assumed there, a path
    /// case's prescribed boundary, the partial element `bd` it must extend and the expected type,
    /// by one assignment of display names.
    fn record_goal(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        name: Option<&str>,
        expected: &Val,
        told: bool,
        span: Span,
        bd: &[PFace],
    ) {
        // (what one goal remembers for its case's unwinding is never carried to the next)
        // a hole at a cubical subtype `A [φ ↦ u]` is shown as cooltt shows it: its type `A` and,
        // in the boundary, the subtype's own faces after the carried ones taken through `out_s`
        // (what §4.8's introduction rule hands the term that will stand here); the placeholder
        // itself stays at the subtype
        let (shown_ty, bd) = match view_unless_defined(st, *expected) {
            View::SubTy([ty, cof, val]) => {
                let is = FaceIs::OfASubtype;
                let carried = bd.iter().map(|it| PFace { is, ..*it });
                let (is, call) = (FaceIs::Partial, None);
                (ty, carried.chain([PFace { cof, val, is, call }]).collect())
            }
            _ => (*expected, bd.to_vec()),
        };
        let bd = &bd;
        // (`None`: the goal is not shown. A boundary with a face missing would mislead)
        let faces = self.face_terms(cx, st, shown_ty, bd);
        let showable = faces.is_some() && told;
        let r = match &faces {
            Some(faces) if showable => self.showing_what_is_not_found_again(cx, st, |el, st| {
                cx.show_goal(st, el, Some(shown_ty), faces, span)
            }),
            _ => super::Rendered::not_shown(),
        };
        let goal = r.goal.clone();
        self.binders_at_holes.push((span, cx.reach()));
        // its normal form is computed after the task ([`super::NfJob`]): keep what that needs
        // (the type as the display just read it back: once)
        if let Some(gtm) = r.goal_tm {
            let wide = (goal.as_ref())
                .is_some_and(|printed| printed.glued.len() > crate::report::BY_SHAPE.width);
            let spec = cx.job_of_a_goal(st, self, gtm, r.names.clone(), wide, &r.lets);
            // (the list of jobs is cut back where a text is read again, so the number may have been another goal's)
            let mut written = super::WrittenHere::of_a_goal(cx.k.env());
            written.keep_the_place(cx);
            let kept = (cx.place_in_a_leaf(), written);
            self.places_of_goals.insert(self.nf_jobs.len(), kept);
            self.nf_jobs.push(super::NfJob {
                goal: self.goals.len(),
                spec,
                record: r.terms,
                reprint: None,
                side: None,
                fields: Vec::new(),
                lines: Vec::new(),
                paths: false,
                asked: None,
            });
        }
        if let Some(variables) = r.record_variables {
            self.places_of_goals.remove(&self.nf_jobs.len());
            self.nf_jobs.push(super::NfJob {
                goal: self.goals.len(),
                spec: cx.job_of_a_goal(st, self, variables, r.names.clone(), true, &r.lets),
                record: None,
                reprint: None,
                side: None,
                fields: Vec::new(),
                lines: Vec::new(),
                paths: true,
                asked: None,
            });
        }
        let fields = (r.field_types).map(|(fields, types)| (fields, Vec::new(), types));
        let lines = (r.line_types).map(|(lines, types)| (Vec::new(), lines, types));
        for (fields, lines, types) in fields.into_iter().chain(lines) {
            self.places_of_goals.remove(&self.nf_jobs.len());
            self.nf_jobs.push(super::NfJob {
                goal: self.goals.len(),
                spec: cx.job_of_a_goal(st, self, types, r.names.clone(), false, &r.lets),
                record: None,
                reprint: None,
                side: None,
                fields,
                lines,
                paths: false,
                asked: None,
            });
        }
        self.goals.push(Goal {
            id: String::new(),
            span,
            // (without the token's `?`)
            name: name.map(|it| it.trim_start_matches('?').to_string()),
            context: r.context,
            opened: r.opened.0,
            opened_left_out: r.opened.1,
            records: r.records,
            unfolding: r.unfolding,
            cofibration: r.cofibration,
            goal,
            boundary: r.boundary,
            probe: None,
            unreachable: None,
            normal_note: None,
            computed: None,
            by_shape: None,
            stated_lines: None,
            unfolded_lines: None,
            waiting: Vec::new(),
            decides: Vec::new(),
            met_before_a_stop: false,
            left_blank: false,
            counted: false,
            parts: Default::default(),
            uses: Vec::new(),
            projections: None,
            stated_from: Vec::new(),
            shows: Vec::new(),
        });
        self.goals_changed_from(self.goals.len() - 1);
    }

    // ------------------------------------------------------------------ synthesis

    /// The refusal of what needs `name`, which was not admitted ([`Elab::rests_on`]), with `finding` as its matter.
    #[cold]
    #[inline(never)]
    pub(super) fn finds_to_rest_on(
        &self,
        span: Span,
        name: &str,
        finding: impl FnOnce() -> depends_on_unadmitted::Finding,
    ) -> ElabError {
        let made = ElabError::of(span, finding());
        self.rests_on(span, name, made.message)
    }

    /// Whether `ty` is a declared record with a field that `label`, in braces, names, and that can be named here.
    #[cold]
    #[inline(never)]
    pub(super) fn names_a_field(&self, st: &mut Reader<'_, '_>, ty: Val, label: &str) -> bool {
        let View::Record { id, .. } = view(st, ty) else {
            return false;
        };
        let (ts, fields) = (self.terms(), self.record_read(id).expect("admitted").fields);
        let named = |k: &usize| *ts.name_str(ts.field(fields, *k).0) == *label;
        ((0..fields.len()).find(named)).is_some_and(|k| !self.field_is_hidden(id, k))
    }

    #[cold]
    #[inline(never)]
    pub(super) fn refers_to_its_own_group(&self, name: &str, span: Span) -> ElabError {
        let finding = unsupported::Finding::RefersToItsOwnDeclarationGroup {
            member: self.label_named(name),
        };
        let mut refusal = ElabError::of(span, finding);
        let others = (self.seen.types_with_the_constructor(name).iter())
            .map(|ty| format!("`{}.{}`", self.said(ty), crate::names::shown(name)))
            .collect::<Vec<_>>();
        if !others.is_empty() {
            let others = others.join(" or ");
            refusal.hint(format!(
                " — if another type's constructor is meant, write {others}"
            ));
        }
        refusal
    }

    #[cold]
    #[inline(never)]
    pub(super) fn wrong_number_of_levels(
        &self,
        gl: &super::seen::Row<'_>,
        (takes, given): (usize, usize),
        passed: bool,
        (span, node): (Span, Option<TmRef>),
    ) -> ElabError {
        // (the word that antt has read for it: a host may have lent the item under another name than its own)
        let read = |node: &TmRef| {
            let from = || self.ast.read_by_antt().get(node.0 as usize).copied();
            !self.toks.minted || from().flatten().is_some()
        };
        let text = (node.filter(read)).map_or(String::new(), |node| self.source_of(node));
        let word = text.split([' ', '{', '⦃']).next().unwrap_or_default();
        let preludes = format!("Prim.{word}");
        let another = !(self.whole_name_of(gl.kernel)).is_some_and(|it| it.starts_with("Prim."));
        let hides = (another && self.seen.the_prelude_has(word))
            .then(|| Box::new(self.named_so(&self.whole_name_said(&preludes), Some(&preludes))));
        let a_module = antt_text::names::bare(gl.name) == crate::scope::PARAMETERS;
        let mut refusal = ElabError::of(
            span,
            type_mismatch::Finding::WrongNumberOfLevelArguments {
                of: match a_module {
                    true => self.named_so(word, None),
                    false => self.named_bare(gl.name, None),
                },
                takes,
                given,
                hides,
            },
        );
        let in_reach =
            |whole: &&str| passed && !a_module && self.seen.out_of_reach(whole).is_none();
        if let Some(whole) = self.whole_name_of(gl.kernel).filter(in_reach) {
            refusal.hint(format!(
                        " — a `use` line gives the levels of its module; to give them yourself, write `{} {}`",
                        self.whole_name_said(whole),
                        crate::names::braces("…")
                    ));
        }
        refusal
    }

    /// The implicit skeleton of an application's head: a declared global's leading telescope
    /// (spec §4.11), empty for anything else here — a variable's (an earlier record field's) and
    /// a projection's (the field's) are looked up by the spine where it has the context.
    pub(super) fn telescope_of(
        &self,
        head: TmRef,
    ) -> (Vec<Option<ImplicitBinder>>, Vec<Option<How>>) {
        match self.ast.get(head) {
            Tm::Head(Head::Global(g, passes)) => self.global_skeleton(*g, passes),
            Tm::Head(Head::FromOutside(g)) => self.whole_skeleton(*g),
            Tm::Head(Head::Where(tok)) => {
                let (tele, det, _) = self.where_skeleton(*tok);
                (tele, det)
            }
            Tm::Head(Head::Sibling(tok)) if self.opaque_fn(*tok).is_some() => {
                let tele = self.opaque_fn(*tok).expect("found").2.clone();
                let det = vec![How::UNKNOWN; tele.len()];
                (tele, det)
            }
            // a derived definition (§6.7) met from where it stands: the data type's parameter
            // skeleton after the shared blocks' parameters, as for the type ([`Elab::head`]); all of it where it
            // is meant as other modules see it
            Tm::Head(Head::Derived(it)) => {
                let sgl = self.seen.row(it.sort);
                let KernelRef::Sort(sref) = sgl.kernel else {
                    return (Vec::new(), Vec::new());
                };
                let (tele, det) = self.derived_skeleton(&sgl, sref);
                let skip = match it.from_outside {
                    true => 0,
                    false => self.parameters_passed(&sgl, &it.passes) as usize,
                };
                (
                    tele[skip.min(tele.len())..].to_vec(),
                    det[skip.min(det.len())..].to_vec(),
                )
            }
            _ => (Vec::new(), Vec::new()),
        }
    }

    /// A derived definition's surface name, `X.no_confusion` / `X.ap_c` / `X.Below` … (spec §6.7,
    /// Appendix B).
    pub(super) fn derived_name(
        &self,
        sort: crate::ast::GlobalId,
        which: &crate::ast::Derived,
    ) -> String {
        let row = self.seen.row(sort);
        let taken = |name: &str| match row.kernel {
            KernelRef::Sort(s) => (self.data_read(s.data))
                .is_some_and(|decl| super::has_a_constructor_named(decl, s.sort, name)),
            _ => false,
        };
        let own = |c| antt_text::names::bare(self.seen.row(c).name).to_string();
        let member = which.written(own, taken);
        format!("{}.{member}", row.name)
    }

    /// A derived definition's implicit skeleton and determinedness (spec §6.7): the data type's,
    /// cut to its PARAMETERS (the blocks' and its own) — every derived definition's type begins
    /// `Π p̄.` over exactly those, and what follows is explicit.
    fn derived_skeleton(
        &self,
        sgl: &super::seen::Row<'_>,
        sref: antt_terms::syntax::SortRef,
    ) -> (Vec<Option<ImplicitBinder>>, Vec<Option<How>>) {
        let nparams = self.data_read(sref.data).map_or(0, |d| d.nparams());
        (
            sgl.telescope[..nparams.min(sgl.telescope.len())].to_vec(),
            // (its own arguments may determine what the type's do not)
            Vec::from_iter(
                sgl.determined
                    .iter()
                    .take(nparams)
                    .map(|how| how.or(How::UNKNOWN)),
            ),
        )
    }

    /// A declared global's implicit skeleton as a use HERE sees it: its whole leading telescope,
    /// or — met from inside the `module _` blocks it was declared in, where the core has
    /// applied it to the blocks' variables already — the part after their parameters.
    pub(super) fn global_skeleton(
        &self,
        g: crate::ast::GlobalId,
        passes: &crate::ast::Passes,
    ) -> (Vec<Option<ImplicitBinder>>, Vec<Option<How>>) {
        let gl = self.seen.row(g);
        let skip = self.parameters_passed(&gl, passes) as usize;
        let skip_t = skip.min(gl.telescope.len());
        let skip_d = skip.min(gl.determined.len());
        (
            gl.telescope[skip_t..].to_vec(),
            gl.determined[skip_d..].to_vec(),
        )
    }

    /// [`Self::global_skeleton`] of a global that is meant as other modules see it ([`Head::FromOutside`]): all of it, the blocks' parameters first.
    fn whole_skeleton(
        &self,
        g: crate::ast::GlobalId,
    ) -> (Vec<Option<ImplicitBinder>>, Vec<Option<How>>) {
        let gl = self.seen.row(g);
        (gl.telescope.to_vec(), gl.determined.clone())
    }

    /// Whether the text being checked may not name field `k` of the record `id`: the field is not marked `pub`, and the
    /// module being checked is neither the record's nor below it. `r.f` and `record { … }`
    /// find their record by type, so this is asked here and not in the scope checker.
    pub(crate) fn field_is_hidden(&self, id: antt_terms::syntax::RecordId, k: usize) -> bool {
        self.seen.field_is_hidden(id, k)
    }

    /// The leading binders of the type of field `k` of `id`, `Some` for an implicit one.
    pub(crate) fn binders_of_a_field(
        &self,
        id: antt_terms::syntax::RecordId,
        k: usize,
    ) -> Vec<Option<ImplicitBinder>> {
        (self.field_skeleton(id, k)).map_or(Vec::new(), |skeleton| skeleton.0)
    }

    /// The module that declares `id`, a record with a field, and the record's own name.
    pub(super) fn where_a_record_is_declared(
        &self,
        id: antt_terms::syntax::RecordId,
    ) -> (String, String) {
        let whole = &self.record_read(id).expect("admitted").name;
        let own = (self.seen.field_row(id, 0)).and_then(|field| match self.seen.row(field).kind {
            crate::scope::GlobalKind::Field { record, .. } => Some(self.seen.row(record)),
            _ => None,
        });
        match own.and_then(|own| Some((whole.strip_suffix(own.name)?, own.name))) {
            Some((home, own)) => (home.trim_end_matches('.').to_string(), own.to_string()),
            None => (String::new(), whole.to_string()),
        }
    }

    /// The implicit skeleton of FIELD `k` of the admitted record `id` as `r.f` meets it: the
    /// field's own leading telescope and §4.11 verdicts (spec §4.9, §4.11) — the table entry of
    /// the projection function `R.f` past the record's parameters and the record position — with
    /// the name messages use, `R.f`. `None` for a record with no entry in this session's table
    /// (none today: every admitted record is entered with its fields — by the session when it
    /// elaborates the record, by `artifact.rs` when it loads the record's module).
    fn field_skeleton(
        &self,
        id: antt_terms::syntax::RecordId,
        k: usize,
    ) -> Option<super::NamedSkeleton> {
        let gl = self.seen.row(self.seen.field_row(id, k as u32)?);
        let skip = self.record_read(id)?.params.len() + 1;
        Some((
            gl.telescope.get(skip..).unwrap_or(&[]).to_vec(),
            gl.determined.get(skip..).unwrap_or(&[]).to_vec(),
            gl.name.clone(),
        ))
    }

    /// The head's name, for reporting an omitted implicit of it (empty for a head without a
    /// skeleton, which has none).
    pub(super) fn head_name(&self, head: TmRef) -> String {
        match self.ast.get(head) {
            Tm::Head(Head::Global(g, _) | Head::FromOutside(g)) => self.seen.row(*g).name.clone(),
            Tm::Head(Head::Where(tok)) => self.where_skeleton(*tok).2,
            Tm::Head(Head::Derived(it)) => self.derived_name(it.sort, &it.which),
            Tm::Head(Head::Sibling(tok)) if self.opaque_fn(*tok).is_some() => {
                self.text(*tok).to_string()
            }
            _ => String::new(),
        }
    }

    /// The labels of the projections that `t` is, in order, if they are from a variable or a definition. Else none.
    pub(super) fn labels_from_a_name(&self, mut t: TmId) -> Vec<String> {
        let (terms, mut labels) = (self.terms(), Vec::new());
        loop {
            t = match terms.get(t) {
                K::Proj(of, label) => {
                    labels.push(terms.name_str(label).to_string());
                    of
                }
                K::OutS(of) => of,
                _ => break,
            };
        }
        while let K::App(f, _) = terms.get(t) {
            t = f;
        }
        labels.reverse();
        match terms.get(t) {
            K::Var(_) | K::Def(..) => labels,
            _ => Vec::new(),
        }
    }

    /// Whether this module may project the labels `way`, one after the other, from `of`.
    fn may_project(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        mut of: OfARecord,
        way: &[String],
        span: Span,
    ) -> bool {
        let mut todo = Vec::from_iter(way.iter().rev());
        while let Some(label) = todo.pop() {
            match self.holder_of(cx, st, of, label, span) {
                None => return false,
                // (a record's `open` line gives that name to a field further down)
                Some((holder, Err(further))) => {
                    of = holder;
                    todo.extend(further.iter().rev());
                }
                Some((holder, Ok(k))) if self.field_is_hidden(holder.1, k) => return false,
                Some((holder, Ok(k))) => match self.opened_field(cx, st, holder, k, span) {
                    Some(next) => of = next,
                    None => return true,
                },
            }
        }
        true
    }

    /// The value that has the field `label`, and the field's number: `of`, or one behind the fields that its record opens for this module. Or an opened field whose line
    /// gives that name to another field, and the labels that lead there.
    fn holder_of(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        of: OfARecord,
        label: &str,
        span: Span,
    ) -> Option<(OfARecord, Result<usize, &'a [String]>)> {
        let (mut todo, n) = (vec![of], self.terms().name(label));
        while let Some(of @ (_, id, _)) = todo.pop() {
            let decl = self.record_read(id).expect("admitted");
            let fields = decl.fields;
            if let Some(k) = decl.place_of(n) {
                return Some((of, Ok(k)));
            }
            st.step();
            for k in (0..fields.len()).rev() {
                if self.seen.field_is_opened(id, k) != Some(true) {
                    continue;
                }
                let listed = self.seen.lends(id, k).iter().find(|l| l.name == label);
                if self.seen.looks_through(id, k, Some(label)) {
                    todo.extend(self.opened_field(cx, st, of, k, span));
                } else if let Some(listed) = listed {
                    return Some((self.opened_field(cx, st, of, k, span)?, Err(&listed.way)));
                }
            }
        }
        None
    }

    /// The labels that this module may write after `of`: the record's own first, then those behind what it opens.
    /// (Of opened fields with one name the nearest is meant.)
    pub(super) fn offered(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        of: OfARecord,
        span: Span,
    ) -> Vec<Name> {
        let (mut todo, mut met, mut all) = (vec![of], crate::hash::Set::new(), Vec::new());
        while let Some(of @ (_, id, _)) = todo.pop() {
            let fields = self.record_read(id).expect("admitted").fields;
            for k in 0..fields.len() {
                st.step();
                let label = self.terms().field(fields, k).0;
                if !self.field_is_hidden(id, k) && met.insert(label) {
                    all.push(label);
                }
            }
            for k in (0..fields.len()).rev() {
                let seen = self.seen.field_is_opened(id, k) == Some(true);
                let Some(next) = seen
                    .then(|| self.opened_field(cx, st, of, k, span))
                    .flatten()
                else {
                    continue;
                };
                let listed = self.seen.lends(id, k);
                todo.extend(listed.is_empty().then_some(next));
                for super::Listed { name, way, .. } in listed {
                    if self.may_project(cx, st, next, way, span) {
                        all.push(self.terms().name(name));
                    }
                }
            }
        }
        all
    }

    /// The field `k` of `t`, if it is of a declared record too.
    pub(super) fn opened_field(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (t, id, app): OfARecord,
        k: usize,
        span: Span,
    ) -> Option<OfARecord> {
        let fields = self.record_read(id)?.fields;
        let ty = self.field_ty(cx, st, app, t, self.terms().field(fields, k).0);
        let View::Record { id, app } = view(st, ty) else {
            return None;
        };
        let field = K::Proj(t, self.terms().field(fields, k).0);
        Some((self.mk(span, field), id, app.whole))
    }

    /// Of each field of the record `id` that can be named here: its label, and the declared record that its type is written as, if it is one.
    fn fields_and_their_records(
        &self,
        id: antt_terms::syntax::RecordId,
    ) -> impl Iterator<Item = (Name, Option<antt_terms::syntax::RecordId>)> {
        let ts = self.terms();
        let all = self.record_read(id).expect("admitted").fields;
        let seen = (0..all.len()).filter(move |k| !self.field_is_hidden(id, *k));
        seen.map(move |k| {
            let (label, mut ty) = ts.field(all, k);
            while let K::App(head, _) = ts.get(ty) {
                ty = head;
            }
            match ts.get(ty) {
                K::RecordTy(id, _) => (label, Some(id)),
                _ => (label, None),
            }
        })
    }

    /// The fields that lead from the record `id` to the nearest record further in that has the field `wanted`. Empty if none is found.
    pub(super) fn leading_to(&self, id: antt_terms::syntax::RecordId, wanted: Name) -> Vec<Name> {
        // (the search stops here: real chains of records are some dozens long)
        const RECORDS: usize = 256;
        let has_it = |id| (self.fields_and_their_records(id)).any(|(label, _)| label == wanted);
        // each record met, with the one before it and the field that leads from there
        let (mut met, mut next, mut further_in) = (vec![(id, None)], 0, Vec::new());
        while next < met.len().min(RECORDS) && !has_it(met[next].0) {
            for (label, to) in self.fields_and_their_records(met[next].0) {
                if let Some(to) = to.filter(|to| met.iter().all(|(had, _)| had != to)) {
                    met.push((to, Some((next, label))));
                }
            }
            next += 1;
        }
        if next < met.len().min(RECORDS) {
            while let Some((before, label)) = met[next].1 {
                further_in.insert(0, label);
                next = before;
            }
        }
        further_in
    }

    /// Where the field `wanted`, written at `at`, which the record `id` of `t` lacks, can be had: by dropping projections that are written on `t`, or by adding projections through the fields of
    /// its record. It goes by the declarations, and computes nothing but the type of the variable from which `t` is projected: a field leads on if its type is written as a declared record.
    pub(super) fn a_field_elsewhere(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (mut t, id): (TmId, antt_terms::syntax::RecordId),
        (wanted, at): (Name, Span),
    ) -> type_mismatch::FieldElsewhere {
        let ts = self.terms();
        let fields = |id| self.fields_and_their_records(id);
        let has_it = |id| fields(id).any(|(label, _)| label == wanted);
        let further_in = self.leading_to(id, wanted);
        // further out: along the projections from the variable
        let mut labels = Vec::new();
        while let K::Proj(.., of, label) = ts.get(t) {
            labels.insert(0, label);
            t = of;
        }
        let mut record = match ts.get(t) {
            K::Var(ix) => cx.k.lookup(st, ix.0).and_then(|b| match view(st, b.ty) {
                View::Record { id, .. } => Some(id),
                _ => None,
            }),
            _ => None,
        };
        let mut from = labels.len();
        for (k, label) in labels.iter().enumerate() {
            let Some(id) = record else { break };
            if has_it(id) {
                from = k;
            }
            // (antt may have put this one in, as an opened field: then the text does not tell what to leave out)
            let all = self.record_read(id).expect("admitted").fields;
            let at = (0..all.len()).position(|j| ts.field(all, j).0 == *label);
            let opened = at.is_some_and(|j| self.seen.field_is_opened(id, j) == Some(true));
            let lacks = |next: &Name| fields(id).all(|(l, _)| l != *next);
            if opened && labels.get(k + 1).is_some_and(lacks) {
                from = labels.len();
            }
            record = fields(id).find(|(l, _)| l == label).and_then(|(_, to)| to);
        }
        // (only if the text has them in front of the label: a name that an `open` brings is a projection too)
        let mut text = self.written_at(Span::new(0, at.start as usize));
        let in_a_comment = |b: &str| {
            b.rsplit('\n')
                .next()
                .is_some_and(|line| line.contains("--"))
        };
        for label in labels[from..].iter().rev() {
            let label = ts.name_str(*label);
            let before = text.trim_end_matches('.').trim_end();
            match (before.strip_suffix(&*crate::names::label(&label)))
                .filter(|b| b.ends_with('.') && !in_a_comment(b))
            {
                Some(before) => text = before,
                None => from = labels.len(),
            }
        }
        type_mismatch::FieldElsewhere {
            further_out: self.fields_as_data(&labels[from..]),
            further_in: self.fields_as_data(&further_in),
        }
    }
}

/// A term, the declared record that its type is, and that record's application.
pub(super) type OfARecord = (TmId, antt_terms::syntax::RecordId, Val);

/// Whether a type of this head form takes no argument, whatever is unfolded, solved or matched on later: a universe, a data type, a record type. A variable by itself counts too:
/// only a match on an equation of types, which the text has not made, could turn it into a function type. Not so a type that is stuck, on a definition that does not unfold here or on a variable: `T x` may be a function type once `x` is known.
pub(super) fn takes_no_argument(st: &Reader<'_, '_>, ty: &View) -> bool {
    match ty {
        View::Type
        | View::RecTy(_)
        | View::Labeled(_)
        | View::Data { .. }
        | View::Record { .. } => true,
        View::Other(it) => st.var_lvl(*it).is_some(),
        _ => false,
    }
}

/// How many of `written` are explicit arguments.
fn explicit(written: &[(Span, Arg)]) -> usize {
    (written.iter())
        .filter(|(_, arg)| matches!(arg, Arg::Explicit(_)))
        .count()
}

/// The hint on a call of `hname` that writes `over` explicit arguments more than it takes. `refused`: an argument before them was
/// refused at its place; else all fitted, and these are left over.
fn too_many(over: usize, hname: &str, refused: bool) -> String {
    format!(
        " — this call {}writes {} more than `{}` takes{}",
        match refused {
            true => "also ",
            false => "",
        },
        match over {
            1 => "1 explicit argument".to_string(),
            n => format!("{n} explicit arguments"),
        },
        crate::names::shown(&hname),
        match refused {
            true =>
                ": an argument after an extra one stands at the wrong place, so an extra one may be this argument or one before it",
            false => "",
        }
    )
}

impl Elab<'_> {
    /// Whether `e` is written as a dimension, or as an attempt at that: a hole, a blank, `i ∧ j`. `None`: it is a variable, whose type tells.
    fn may_be_a_dimension(&self, e: TmRef) -> Option<bool> {
        match self.ast.get(e) {
            Tm::Dim(crate::ast::Dim::Var(_)) | Tm::Head(Head::Local(_)) => None,
            Tm::Dim(_) | Tm::Cof(_) | Tm::Head(Head::Placeholder | Head::Hole { .. }) => Some(true),
            Tm::Numeral(digits) => Some(matches!(&**digits, "0" | "1")),
            _ => Some(false),
        }
    }

    /// Adds a hint to `refusal`, which refused `argument` where a call of `hname` had become a path and a dimension was due: a lemma that ends in an equation may have been
    /// given an argument too many.
    #[cold]
    #[inline(never)]
    pub(super) fn perhaps_one_too_many_for_a_path(
        &self,
        refusal: &mut ElabError,
        argument: TmRef,
        hname: &str,
    ) {
        use type_mismatch::NoDimension::{AnotherForm, VariableOfAnotherType};
        let a_term = matches!(
            refusal.message.matter(),
            Some(crate::matter::Matter::TypeMismatch(found))
                if matches!(&**found, type_mismatch::Finding::DimensionExpected { found: AnotherForm | VariableOfAnotherType { .. } })
        );
        if a_term && self.may_be_a_dimension(argument) != Some(true) {
            let of = match hname.is_empty() {
                true => String::new(),
                false => format!(" of `{}`", crate::names::shown(&hname)),
            };
            refusal.hint(format!(
                " — the call{of} is already a path here (a proof of an equation is one), and a path takes a dimension next: this argument may be one too many, or a dimension may be missing before it"
            ));
        }
    }

    /// Adds to `refusal`, of `argument` in a call of the head `hname`, the hint that the call writes more arguments than the head takes, if it does ([`too_many`];
    /// this is deliberate). `cod`: the head's type after the refused argument. `tele`: the head's skeleton, or the rest of it; `from`: the first position in
    /// it that `more`, the written arguments still to be read, can stand at. The skeleton is only the trigger: the second run walks the type ([`Self::left_over_after`]).
    ///
    /// Said of the call's own argument alone ([`Self::is_of_the_argument_itself`]). Not where the check of the argument has solved anything (`solved`: [`super::solutions`] before it): what a wrong argument determines is not what
    /// a right one would.
    ///
    /// (Never inlined, and the refusal is mended in place.)
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn perhaps_with_arguments_too_many(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        refusal: &mut ElabError,
        (argument, solved): (TmRef, u64),
        cod: &Val,
        (hname, tele, from): (&str, &[Option<ImplicitBinder>], usize),
        more: &[(Span, Arg)],
    ) {
        let places = |rest: &[Option<ImplicitBinder>]| rest.iter().filter(|p| p.is_none()).count();
        let shows_fewer = (tele.get(from..)).is_some_and(|rest| places(rest) < explicit(more));
        if !shows_fewer
            || hname.is_empty()
            || !self.is_of_the_argument_itself(refusal, argument)
            || super::solutions(self) != solved
        {
            return;
        }
        if self.seeks
            && let Some(over) = self.left_over_after(cx, st, cod, (tele, from), more)
        {
            refusal.hint(too_many(over, hname, true));
        }
    }

    /// Adds to `refusal` the hint that `f x.l` projects from `x`, if `argument` is such an `x.l`, ends the `call`, and is refused since `x` has no fields while the call has `l`.
    /// `ty`: the type of what the argument is given to.
    #[cold]
    #[inline(never)]
    pub(super) fn perhaps_projected_from_the_call(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        refusal: &mut ElabError,
        (argument, call): (TmRef, Span),
        ty: Val,
    ) {
        use expected_record::Finding::{PositionAtNoProduct, ProjectionAtNoRecord};
        let (Tm::Proj(of, _) | Tm::ProjN(of, ..)) = self.ast.get(argument) else {
            return;
        };
        let no_fields = matches!(
            refusal.message.matter(),
            Some(crate::matter::Matter::ExpectedRecord(found))
                if matches!(**found, PositionAtNoProduct { .. } | ProjectionAtNoRecord { .. })
        );
        let (written, call) = (self.written_at(self.span(argument)), self.written_at(call));
        let Some((name, label)) = written.rsplit_once('.') else {
            return;
        };
        let (name, label) = (name.to_string(), label.to_string());
        let before = call.strip_suffix(written).map(str::to_string);
        if let Some(before) = before
            && no_fields
            && refusal.related.is_empty()
            && matches!(self.ast.get(*of), Tm::Head(_))
            && !name.contains(['(', ')'])
            && self.is_of_the_argument_itself(refusal, argument)
            && self.seeks
            && self.gives_the_field(cx, st, ty, &label, 1)
        {
            let whole = |l, r| before.matches(l).count() == before.matches(r).count();
            let short = before.len() <= 60 && !before.contains('\n');
            let before = match short && whole('(', ')') && whole('{', '}') && whole('⦃', '⦄') {
                true => &*before,
                false => "… ",
            };
            refusal.hint(format!(
                " — a projection takes the name right before it: to project from the call, write `({before}{name}).{label}`"
            ));
        }
    }

    /// Adds to `refusal`, of the projection at `span` from a term of the type `ty`, the hint that a call goes in brackets, if that is a function whose results have that field.
    #[cold]
    #[inline(never)]
    pub(super) fn perhaps_applied_first(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        mut refusal: ElabError,
        (ty, span): (Val, Span),
    ) -> ElabError {
        let written = self.written_at(span).to_string();
        if let Some((name, label)) = written.rsplit_once('.')
            && !written.contains(|c: char| "()".contains(c) || c.is_whitespace())
            && self.seeks
            && self.gives_the_field(cx, st, ty, label, usize::MAX)
        {
            refusal.hint(format!(
                " — to project from its result, put the call in brackets: `({name} …).{label}`"
            ));
        }
        refusal
    }

    /// Whether `ty` is a function type whose results, after at most `most` arguments, have a field or a component `label` of their own.
    fn gives_the_field(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        mut ty: Val,
        label: &str,
        most: usize,
    ) -> bool {
        let (mut cx, mut given, mut record) = (cx.clone(), 0, None);
        let fields = loop {
            match view(st, ty) {
                View::Pi { name, dom, cod }
                    if given < most
                        && !matches!(view_unless_defined(st, dom), View::PrfType(_)) =>
                {
                    cx = cx.bind_unwritten(st, name, dom);
                    let x = self.last_entry(&cx, st);
                    (ty, given) = (st.inst(cod, x), given + 1);
                }
                View::SubTy(sub) => ty = sub[0],
                View::RecTy(tele) | View::Labeled(tele) => break tele.labels(st),
                View::Record { id, app } => {
                    record = Some(id);
                    break Tele::of(app.whole).labels(st);
                }
                _ => return false,
            }
        };
        let label = self.terms().name(&antt_text::atoms::canonical(label));
        let at = fields.iter().position(|it| *it == label);
        given > 0 && at.is_some_and(|k| record.is_none_or(|id| !self.field_is_hidden(id, k)))
    }

    /// Whether `refusal` says that `argument` as a whole does not fit its place, as a last word on the text: it stands at the argument and is not that of a call with arguments left
    /// over, or the argument is a λ at a type that is no function's, which is told at its first binder.
    fn is_of_the_argument_itself(&self, refusal: &ElabError, argument: TmRef) -> bool {
        let whole = self.span(argument);
        let at_it = match (self.ast.get(argument), &refusal.kind) {
            (Tm::Lam(binders, _), EK::ExpectedFunctionType) => matches!(
                binders.first(),
                Some(LamBinder::Name(tok) | LamBinder::Anon(tok) | LamBinder::Typed { name: tok, .. })
                    if self.toks.span(*tok) == refusal.span
            ),
            (_, kind) => refusal.span == whole && *kind != EK::ExpectedFunctionType,
        };
        at_it && refusal.is_a_last_word_on_the_text()
    }

    /// [`Self::perhaps_with_arguments_too_many`] for a point constructor's call, whose count wants no evaluation: `over` explicit arguments more than it has explicit fields.
    #[cold]
    #[inline(never)]
    pub(super) fn of_a_constructors_argument(
        &self,
        mut refusal: ElabError,
        argument: TmRef,
        over: usize,
        name: &str,
    ) -> ElabError {
        if over > 0 && self.is_of_the_argument_itself(&refusal, argument) {
            refusal.hint(too_many(over, name, true));
        }
        refusal
    }

    /// The refusal of an argument at `span` that is written after a term of the type `ty`, which is no function or extension type. `over`: how many explicit arguments the call of
    /// `hname` has left over, this one among them, if `ty` takes none whatever comes ([`takes_no_argument`]). What each `?N` is comes last, as ever.
    #[cold]
    #[inline(never)]
    pub(super) fn applied_to_an_argument_too_many(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: &Val,
        span: Span,
        over: Option<usize>,
        hname: &str,
    ) -> ElabError {
        let (shown, metas) = self.shown(cx, st, ty, false);
        let stuck = self.waits_on(cx, st, *ty);
        self.whose(&metas)
            .then(stuck)
            .finds(span, |reason| {
                expected_function_type::Finding::AppliedAtNoFunctionType {
                    actual: ShownTerm::of(&shown),
                    left_over: over.map(|arguments| expected_function_type::LeftOver {
                        arguments,
                        head: self.named_bare(hname, None),
                    }),
                    reason,
                }
            })
            .with_sides(None, Some(shown))
    }

    /// How many of `more`, the written arguments after one that was refused, are left over once the head's type has taken what it can. `cod`: the type after the
    /// refused argument. `None`: none is left, or it cannot be told without an argument's value. The walk steps only over an explicit arrow whose codomain does not mention
    /// its argument, and through a cubical subtype. It stops, with nothing told, at a dependent `Π`, an implicit place, a dimension,
    /// cofibration or proof, an extension type (but for a path whose family takes no argument, before terms alone), a named or level argument, a type that is not determined yet, and one that is stuck ([`takes_no_argument`]).
    fn left_over_after(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        cod: &Val,
        (tele, from): (&[Option<ImplicitBinder>], usize),
        more: &[(Span, Arg)],
    ) -> Option<usize> {
        if st.names_its_variable(*cod) || explicit(more) != more.len() {
            return None;
        }
        // (the codomain ignores the argument: any value instantiates it)
        let mut ty = st.inst(*cod, Val::STAR);
        let (mut k, mut at) = (from, 0usize);
        while at < more.len() {
            if tele.get(k).is_some_and(Option::is_some) {
                return None;
            }
            match view(st, ty) {
                View::Pi { dom, cod, .. } => {
                    if matches!(
                        view_unless_defined(st, dom),
                        View::IType | View::CofType | View::PrfType(_)
                    ) || st.names_its_variable(cod)
                    {
                        return None;
                    }
                    ty = st.inst(cod, Val::STAR);
                    (k, at) = (k + 1, at + 1);
                }
                View::SubTy(sub) => ty = sub[0],
                reached if takes_no_argument(st, &reached) => return Some(more.len() - at),
                // (a path whose family takes no argument at either end takes a dimension alone)
                View::Ext(node) if st.m.binds(node) == 1 => {
                    let mut over = [Val::ZERO, Val::ONE].into_iter().all(|end| {
                        let family = st.dims(node, &[end]);
                        let family = view(st, family);
                        takes_no_argument(st, &family)
                    });
                    for (_, argument) in &more[at..] {
                        let Arg::Explicit(e) = argument else { continue };
                        over &= !match (self.may_be_a_dimension(*e), self.ast.get(*e)) {
                            (None, Tm::Dim(crate::ast::Dim::Var(x)) | Tm::Head(Head::Local(x))) => {
                                let ty = cx.local(st, *x)?.1;
                                matches!(view(st, ty), View::IType | View::Flex(..))
                            }
                            (may, _) => may != Some(false),
                        };
                    }
                    return over.then(|| more.len() - at);
                }
                _ => return None,
            }
        }
        None
    }
}

impl Elab<'_> {
    /// A face as it is written: not under a branch that entails it, where `i = 0` would read `⊤`.
    pub(super) fn face_name(&self, cx: &Cx, st: &mut Reader<'_, '_>, face: Val) -> TmId {
        st.quote_cof(cx.k.q(), face)
    }

    /// Each face by its clauses, with what stands there.
    fn on_each_clause(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        bd: &[PFace],
    ) -> Vec<(TmId, Cx, PFace)> {
        let mut all = Vec::new();
        for &face in bd {
            let branches = match self.branches(cx, st, face.cof) {
                super::cubical::Branches::Here => {
                    vec![(self.face_name(cx, st, face.cof), cx.clone())]
                }
                super::cubical::Branches::Split(all) => {
                    let named = |(it, k): (Clause, _)| {
                        (st.quote_clause(cx.k.q(), &it.0), cx.with_kernel(k))
                    };
                    all.into_iter().map(named).collect()
                }
            };
            for (clause, there) in branches {
                let mut put = |v| {
                    let v = there.k.here(st, v);
                    match face.is {
                        FaceIs::Itself => v,
                        FaceIs::Partial => st.m.app(v, Val::STAR),
                        FaceIs::OfASubtype => match st.head_in_a_share(v) {
                            it if matches!(st.m.view(it), Form::InS(_)) => st.m.out_s(it),
                            it if it.neutral() => {
                                let ty = st.m.type_of(it);
                                let ty = st.head_form(ty);
                                if let Form::Sub(..) = st.m.view(ty) {
                                    st.m.out_s(v)
                                } else {
                                    v
                                }
                            }
                            _ => v,
                        },
                    }
                };
                let (val, call) = (put(face.val), face.call.map(put));
                all.push((clause, there, PFace { val, call, ..face }));
            }
        }
        all
    }

    /// `None`: one is too large to show.
    fn face_terms(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Val,
        bd: &[PFace],
    ) -> Option<Vec<super::GoalFace>> {
        let lets = (!bd.is_empty()).then(|| cx.lets_to_show(st, &cx.writable(self), true));
        let (lets, mut out) = (lets.flatten(), Vec::new());
        for (c, there, face) in self.on_each_clause(cx, st, bd) {
            let val = st
                .in_a_share(|st| st.through_the_numbered(face.val))
                .unwrap_or(face.val);
            let g = super::read_back_to_show_at(&there.k, st, ty, val, lets.as_ref())?;
            let g = there.legible_at_a_face(self, st, g, ty);
            let call = (face.call)
                .and_then(|it| super::read_back_to_show_at(&there.k, st, ty, it, lets.as_ref()));
            out.push((c, g, call));
        }
        Some(out)
    }

    /// Its goal, and what stands for it.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn hole_as_told(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        name: Option<&str>,
        told: bool,
        ty: &Val,
        span: Span,
        bd: &[PFace],
    ) -> TmId {
        self.record_goal(cx, st, name, ty, told, span, bd);
        let named = Vec::from_iter(bd.iter().flat_map(|it| [it.cof, it.val]));
        let t = (self.metas).hole(cx, st, (*ty, &named), span, &cx.but_unnamed_hypotheses());
        self.spans.entry(t).or_insert(span);
        t
    }
}
