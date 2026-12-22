// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a refusal asked for (spec §4.14): the abstract definitions that stand in the way of two terms' being equal.
//!
//! The comparison that failed answers yes or no: where it failed is not to be had. What is to be had
//! are the two sides' normal forms, which the session computes after the task for the refusal's words
//! (`TaskCx::say_what_the_sides_compute_to`). In a normal form a reference to an abstract definition stands only where
//! that definition does not unfold, and whatever is built on its call by application, projection or elimination waits for it.
//!
//! Often there is no pair of normal forms: one takes more steps than a display may, say, or a side holds a hole or a
//! metavariable. Then the two sides are walked as the refusal quotes them, definitions not unfolded. That can name a
//! definition that the refusal did not wait on: a transparent one that stands folded on the other side may compute to the very
//! call. So the report says "may wait on". And it can miss one that it did wait on. An abstract definition that does unfold at the
//! refusal may stand folded too. A term is not taken to wait for such a one ([`unfolds`]), and what its call computes to is not seen
//! here. (For the two sides' own heads the session has it from their values: `crate::elab::NfSide::stuck_on`.)
//! What is named is tried (`session/words/unfolding_help.rs`), so a name too many costs a run.
//!
//! A refusal may also come of a search that found nothing: `rw`, `simp` or `grw` saw no instance in a goal. There is one term then. What is
//! asked for is what its value is stuck on at its head, if the module may unfold that, and else what parts of its normal form wait for
//! ([`stuck_in`], `TaskCx::stuck_in_what_was_searched`).
//!
//! A native operation is abstract too, and stands in a normal form wherever an argument of its call is no literal. Nothing outside its
//! module may unfold it, so to ask for it would end the search. Its call is taken to wait for what its arguments wait for ([`waits_for`]).
//!
//! A definition that the module at hand may not unfold also counts as nothing found, since no line of that module can name it. Each further way of
//! looking is still tried ([`stand_between`]). Its call is not looked beneath.
//!
//! Where there is no pair of normal forms and all that finds nothing, the two sides as quoted are walked once more
//! (`TaskCx::stand_between_the_head_forms`). Where two terms are not of one kind, or are calls with different heads, each is
//! first computed to its HEAD form, and only so far: its arguments are not computed. `run 9 program`, stuck on a definition that
//! `program` unfolds to, has a head form that is built on that definition's call, however long the normal form of another argument
//! would take. Two calls of one definition whose arguments differ for good are computed so too. What a computed value is stuck on is
//! read off the value itself, so it is known also where the head form is too large to be read back. Where nothing else finds anything, the
//! two are walked as they are shown computed, if both are, and then as far as they can be computed, a blank being a stuck head.

use crate::hash::Set;
use antt_terms::globals::{DefBody, Globals};
use antt_terms::syntax::{DefId, SortRef, Terms, Tm, TmId};

/// How many pairs of nodes [`stand_between`] looks at. (The two terms are normal forms made under
/// `crate::elab::NF_GOAL_STEPS`, whole or in part, or what a refusal quotes; past this many the walk stops with what it has.)
const PAIRS: usize = 1 << 16;

/// How many arguments of native operations are looked at for one refusal ([`waits_for`]). (A walk comes to each call of a deep nest of
/// them, and looks beneath each anew.)
const ARGUMENTS: usize = 1 << 18;

/// `t`, the call of a twin at as many arguments as its body binds or more (`crate::elab::twin`), with the twin's body put in for it: a
/// term is made, and nothing is evaluated. `None`: `t` is no such call, or the stack ran out. A side that comes from a lemma of a
/// `module _` block cites the block's `abbrev`s by their twins. Left folded, such a call would be held, argument by argument, against whatever call with as many
/// arguments stands on the other side.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read after the task, for what a refusal's report says: no verdict goes by it"
)]
fn a_twins_call_unfolded(globals: &Globals, t: TmId) -> Option<TmId> {
    use crate::elab::termmap;
    let ts = globals.terms();
    let (mut head, mut args) = (t, Vec::new());
    while let Tm::App(f, x) = ts.get(head) {
        args.push(x);
        head = f;
    }
    args.reverse();
    let Tm::Def(twin, levels) = ts.get(head) else {
        return None;
    };
    let def = globals.def(twin)?;
    crate::elab::twin::wrapper_name(&def.name)?;
    let (mut body, mut binds) = (def.body.term()?, 0);
    while let (Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under), true) =
        (ts.get(body), binds < args.len())
    {
        (body, binds) = (under, binds + 1);
    }
    if matches!(ts.get(body), Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..)) {
        return None;
    }
    let at: Vec<_> = (0..levels.len()).map(|i| ts.level_arg(levels, i)).collect();
    termmap::outside_a_task(globals.limits().stack, |s| {
        let body = termmap::at_levels(ts, s, body, &at);
        let body = termmap::instantiate(ts, s, body, &args[..binds]);
        args[binds..]
            .iter()
            .fold(body, |f, x| ts.add(Tm::App(f, *x)))
    })
    .ok()
}

/// Whether the normal form `t` mentions no definition, no metavariable and no hole. Nothing in such a term waits for an `unfolding` line: in a normal
/// form a definition stands only where it does not unfold. False too where `t` has more than [`PAIRS`] nodes.
pub(in crate::session) fn nothing_waits_in(ts: &Terms, t: TmId) -> bool {
    let mut todo = vec![t];
    for _ in 0..PAIRS {
        let Some(t) = todo.pop() else {
            return true;
        };
        if matches!(ts.get(t), Tm::Def(..) | Tm::Meta(_)) {
            return false;
        }
        todo.extend(ts.children_under(t).into_iter().map(|(part, _)| part));
    }
    false
}

/// Whether `a` is `b`, node for node, the names of binders too. False where they have more than [`PAIRS`] nodes.
pub(in crate::session) fn to_the_letter(ts: &Terms, a: TmId, b: TmId) -> bool {
    let binder = |t| match ts.get(t) {
        Tm::Let(x, ..) | Tm::Pi(x, ..) | Tm::Lam(x, _) | Tm::ILam(x, _) | Tm::CLam(x, _) => Some(x),
        Tm::Ext(x, _) | Tm::ExtLam(x, _) | Tm::Bind(x, _) => Some(x),
        _ => None,
    };
    let mut todo = vec![(a, b)];
    for _ in 0..PAIRS {
        let Some((a, b)) = todo.pop() else {
            return true;
        };
        let (xs, ys) = (ts.children(a), ts.children(b));
        let alike = crate::elab::termmap::of_one_kind(ts, a, b) && binder(a) == binder(b);
        if !alike || xs.len() != ys.len() {
            return false;
        }
        todo.extend(xs.into_iter().zip(ys));
    }
    false
}

/// `t` as a head and what it is applied to, in order.
pub(in crate::session) fn spine(ts: &Terms, mut t: TmId) -> (TmId, Vec<TmId>) {
    let mut args = Vec::new();
    while let Tm::App(f, a) = ts.get(t) {
        args.push(a);
        t = f;
    }
    args.reverse();
    (t, args)
}

/// At which argument of the eliminator of `s` the term that is taken apart stands: the last binder of the eliminator's type.
#[expect(
    clippy::disallowed_methods,
    reason = "asked in a run of a group that is refused, for the words of the refusal. If a later run admits the group, the words are dropped; a refusal that is kept has read what this looks at"
)]
fn scrutinee_at(globals: &Globals, s: SortRef) -> Option<usize> {
    let (ts, decl) = (globals.terms(), globals.data(s.data)?);
    let (mut ty, mut binders) = (decl.sorts.get(s.sort as usize)?.elim_ty, 0usize);
    while let Tm::Pi(_, _, cod) = ts.get(ty) {
        (ty, binders) = (cod, binders + 1);
    }
    binders.checked_sub(1)
}

/// How far [`waits_for`] follows what a stuck term is built on.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::session) enum Through {
    /// application, projection, a data type's eliminator, application to dimensions and `out_s`. A coercion, a composition, `tcoe`, `cap` and
    /// `vproj` are taken to wait for nothing, and are walked part by part.
    Calls,
    /// those, and also a coercion to its line of types and then to the term that it carries, a composition to its type and then to its cap, and
    /// `tcoe`, `cap` and `vproj` to what they take apart. Asked only where [`Through::Calls`] finds nothing: a line of types often names a
    /// definition that the proof does not need unfolded.
    Kan,
}

/// The abstract definition that the normal form `t` waits for, if it waits for one: the head of the call that `t` is built on, followed as far
/// as `through` says. `hold`: as for [`unfolds`].
///
/// A call of a native operation (`natives`: [`crate::elab::seen::native_ops`]) waits for what its arguments wait for, as its value does:
/// the first that is found, going through the arguments in order, under constructors and under other
/// such calls. It waits for the operation itself only if nothing is found. (A term costs nothing to look at, so here an argument that
/// can never be a literal, a variable for one, does not end the search: `compare n (f 1)` waits for `f`. With `f` unfolded the call is
/// still stuck, but it may have come to read as the other side does.) At most [`crate::elab::NATIVE_ARGUMENTS`] terms are looked at, and
/// `room` arguments: what one refusal's walk has left of [`ARGUMENTS`].
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "asked in a run of a group that is refused, for the words of the refusal. If a later run admits the group, the words are dropped; a refusal that is kept has read what this looks at"
)]
fn waits_for(
    globals: &Globals,
    natives: &[DefId],
    room: &mut usize,
    t: TmId,
    hold: &Set<DefId>,
    through: Through,
) -> Option<DefId> {
    let ts = globals.terms();
    let shut = |d: DefId| {
        (globals.def(d)).is_some_and(|def| def.body == DefBody::Sealed)
            && !unfolds(globals, d, hold)
    };
    // (what is still to be looked at, the next one last; `true`: it is an argument of a native operation, or a field of one)
    let (mut todo, mut operation) = (vec![(t, false)], None);
    for _ in 0..crate::elab::NATIVE_ARGUMENTS {
        let Some((t, argument)) = todo.pop() else {
            break;
        };
        if argument {
            let Some(left) = room.checked_sub(1) else {
                break;
            };
            *room = left;
        }
        let built_on = match ts.get(t) {
            Tm::App(..) => {
                let (head, args) = spine(ts, t);
                match ts.get(head) {
                    Tm::Elim(s, _) => scrutinee_at(globals, s).and_then(|at| args.get(at).copied()),
                    Tm::Def(d, _) if natives.contains(&d) && shut(d) => {
                        operation = operation.or(Some(d));
                        todo.extend(args.into_iter().rev().map(|arg| (arg, true)));
                        None
                    }
                    _ => Some(head),
                }
            }
            Tm::Con(..) if argument => {
                todo.extend(ts.children(t).into_iter().rev().map(|field| (field, true)));
                None
            }
            Tm::Proj(x, _) | Tm::OutS(x) => Some(x),
            Tm::ExtApp(parts) => Some(ts.arg(parts, 0)),
            // (A coercion that stands in a normal form is stuck on its line of types or, at a data type, on the term that it carries. The line is
            // looked at first. So too a composition: its type, then its cap.)
            Tm::Coe(_, _, line, carried) if through == Through::Kan => {
                todo.push((carried, false));
                match ts.get(line) {
                    Tm::Bind(_, body) => Some(body),
                    _ => None,
                }
            }
            Tm::HCom(run) if through == Through::Kan => {
                todo.push((ts.arg(run, 3), false));
                Some(ts.arg(run, 2))
            }
            // (these three compute once what they take apart is a value)
            Tm::TCoe(run) | Tm::Cap(run) if through == Through::Kan => Some(ts.arg(run, 3)),
            Tm::VProj(run) if through == Through::Kan => Some(ts.arg(run, 4)),
            Tm::Def(d, _) if shut(d) && !natives.contains(&d) => {
                return Some(what_a_line_names(globals, d, hold));
            }
            // (an operation that is applied to nothing)
            Tm::Def(d, _) if shut(d) => {
                operation = operation.or(Some(d));
                None
            }
            _ => None,
        };
        todo.extend(built_on.map(|t| (t, false)));
    }
    operation
}

/// Whether a hole or a term metavariable stands anywhere in `t`, solved or not. (A later task knows nothing of it, and would take it for a
/// stuck head. A level metavariable does not count: it is a level parameter there.)
pub(in crate::session) fn holds_a_metavariable(ts: &Terms, t: TmId) -> bool {
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        if matches!(ts.get(t), Tm::Meta(_)) {
            return true;
        }
        todo.extend(ts.children(t));
    }
    false
}

/// A term computed to head form.
pub(in crate::session) struct HeadForm {
    /// the abstract definition that its value is stuck on, if it is stuck on one (under `--allow-holes` also a
    /// definition that stands in by its signature)
    pub stuck_on: Option<DefId>,
    /// the head form read back, no definition unfolded; `None`: it is too large. (Read-back shares nothing, so what a long run has
    /// built up can be any size.)
    pub term: Option<TmId>,
}

/// The proposition symbols in `psi`, a conjunction of symbols; `None` if it is anything else.
fn symbols_of(ts: &Terms, psi: TmId) -> Option<Vec<DefId>> {
    let (mut found, mut faces) = (Vec::new(), vec![psi]);
    while let Some(face) = faces.pop() {
        match ts.get(face) {
            Tm::CofAnd(a, b) => faces.extend([a, b]),
            Tm::CofSym(symbol) => found.push(symbol),
            Tm::CofTop => {}
            _ => return None,
        }
    }
    Some(found)
}

/// `assumed` with all that it entails. A symbol is declared with a bound, `Υ f ≤ ψ`, the symbols of `f`'s own `unfolding` line:
/// where it holds, they hold.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "asked in a run of a group that is refused, for the words of the refusal. If a later run admits the group, the words are dropped; a refusal that is kept has read what this looks at"
)]
pub(in crate::session) fn with_what_they_entail(
    globals: &Globals,
    assumed: &[DefId],
) -> Set<DefId> {
    let (mut todo, mut all) = (assumed.to_vec(), Set::default());
    while let Some(symbol) = todo.pop() {
        if all.insert(symbol)
            && let Some(DefBody::Symbol(bound)) = globals.def(symbol).map(|def| &def.body)
        {
            todo.extend(symbols_of(globals.terms(), *bound).unwrap_or_default());
        }
    }
    all
}

/// Whether the abstract definition `d` unfolds where the proposition symbols `hold`: its type is `A [ψ ↦ u]`, and the symbols of
/// `ψ` must all be among them.
#[expect(
    clippy::disallowed_methods,
    reason = "asked in a run of a group that is refused, for the words of the refusal. If a later run admits the group, the words are dropped; a refusal that is kept has read what this looks at"
)]
fn unfolds(globals: &Globals, d: DefId, hold: &Set<DefId>) -> bool {
    let ts = globals.terms();
    let Some(Tm::SubTy(_, psi, _)) = globals.def(d).map(|def| ts.get(def.ty)) else {
        return false;
    };
    symbols_of(ts, psi).is_some_and(|all| all.iter().all(|symbol| hold.contains(symbol)))
}

/// What an `unfolding` line must name for `d` to unfold where the symbols `hold` ([`with_what_they_entail`]): `d`; or, for the constant of an `unfold … in`, the first definition that it waits for.
#[expect(
    clippy::disallowed_methods,
    reason = "read after the task, for words: what is stuck on the constant has read its type, which names the symbols; and a symbol enters a session with its definitions"
)]
pub(in crate::session) fn what_a_line_names(
    globals: &Globals,
    d: DefId,
    hold: &Set<DefId>,
) -> DefId {
    let Some(form) = (globals.def(d)).filter(|it| antt_text::names::names_a_form(&it.name)) else {
        return d;
    };
    let name = |symbol| Some(globals.def(symbol)?.name.clone());
    let behind =
        crate::elab::unfold::waits_for(globals.terms(), form.ty, &|s| hold.contains(&s), &name);
    (behind.first().and_then(|it| globals.lookup(it))).unwrap_or(d)
}

/// What `t` is made of, each part with the number of binders of `t` that it stands beneath. An application is taken apart whole, into its
/// head and all that the head is applied to, so that what [`stand_between`] says of two calls it says of all their arguments together.
fn parts(ts: &Terms, t: TmId) -> Vec<(TmId, u32)> {
    match ts.get(t) {
        Tm::App(..) => {
            let (head, args) = spine(ts, t);
            [head]
                .into_iter()
                .chain(args)
                .map(|part| (part, 0))
                .collect()
        }
        _ => ts.children_under(t),
    }
}

/// Whether the nodes `a` and `b` are of one kind and name one thing, their [`parts`] apart.
fn of_one_kind(ts: &Terms, a: TmId, b: TmId) -> bool {
    match (ts.get(a), ts.get(b)) {
        (Tm::Var(i), Tm::Var(j)) => i == j,
        (Tm::Meta(m), Tm::Meta(n)) => m == n,
        (Tm::Type(l), Tm::Type(m)) => l == m,
        (Tm::CofSym(p), Tm::CofSym(q)) => p == q,
        (Tm::Def(c, _), Tm::Def(d, _)) => c == d,
        (Tm::Con(c, _), Tm::Con(d, _)) | (Tm::PathCon(c, _), Tm::PathCon(d, _)) => c == d,
        (Tm::DataTy(s, _), Tm::DataTy(t, _)) | (Tm::Elim(s, _), Tm::Elim(t, _)) => s == t,
        (Tm::RecordTy(r, _), Tm::RecordTy(s, _)) => r == s,
        (Tm::Proj(_, f), Tm::Proj(_, g)) => f == g,
        (Tm::Lit(k), Tm::Lit(l)) => k == l,
        (x, y) => std::mem::discriminant(&x) == std::mem::discriminant(&y),
    }
}

/// The abstract definitions that parts of `t` wait for and that `may_unfold`, in the order met and each once. `t`: the normal form of a type in
/// which a search has found nothing, or that type as the search read it back. With one of them unfolded a part would compute further, and
/// might show what was looked for. Beneath a part that waits for such a definition the walk does not look: what its call is
/// applied to may never be looked at once it unfolds, and the next refusal is asked again. Beneath a part that waits for one that
/// may not be unfolded it does, since that call stays as it is whatever is unfolded. Of a stuck eliminator only what it takes apart, and
/// what its result is applied to, is looked at. Of a `let` the value and the body are looked at, so a part that a `let` binds is looked at even if it
/// stands only beneath a part that waits: that can name one definition too many, which costs a name on a trial line. `assumed`: as for
/// [`stand_between`]. At most [`PAIRS`] terms are looked at.
///
/// If there is none: those that may not be unfolded, but for native operations and what stands in the type of a path's ends, so that the report can name them. Not if they are more than [`crate::elab::TRIED_AT_MOST`].
pub(in crate::session) fn stuck_in(
    globals: &Globals,
    t: TmId,
    assumed: &[DefId],
    may_unfold: &dyn Fn(DefId) -> bool,
) -> Vec<DefId> {
    let (ts, hold) = (globals.terms(), with_what_they_entail(globals, assumed));
    let (natives, mut room) = (crate::elab::seen::native_ops(globals), ARGUMENTS);
    let (mut found, mut shut, mut todo) = (Vec::new(), Vec::new(), vec![t]);
    let mut families = crate::hash::Set::new();
    // (`may_unfold` is asked once of each definition: many parts of a goal wait for `◌+◌`)
    let (mut seen, mut may) = (crate::hash::Set::new(), crate::hash::Map::new());
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        if seen.len() > PAIRS {
            break;
        }
        if let Some(d) = waits_for(globals, &natives, &mut room, t, &hold, Through::Calls) {
            let may = *may.entry(d).or_insert_with(|| may_unfold(d));
            let into = if may { &mut found } else { &mut shut };
            if !into.contains(&d) && (may || !natives.contains(&d) && !families.contains(&t)) {
                into.push(d);
            }
            if may {
                continue;
            }
        }
        let mut inside = parts(ts, t);
        match ts.get(t) {
            Tm::ExtBody(family, _) => _ = families.insert(family),
            _ if families.contains(&t) => families.extend(inside.iter().map(|part| part.0)),
            _ => {}
        }
        // (a `let`'s type is no part of what was searched: no search looks there)
        if matches!(ts.get(t), Tm::Let(..)) {
            inside.remove(0);
        }
        // (a stuck eliminator's motive and cases are code, and no search looks there)
        if let Some(&(head, _)) = inside.first()
            && let (Tm::App(..), Tm::Elim(s, _)) = (ts.get(t), ts.get(head))
        {
            inside.drain(..(1 + scrutinee_at(globals, s).unwrap_or(0)).min(inside.len()));
        }
        // (pushed last first, so that they are walked in order)
        todo.extend(inside.into_iter().rev().map(|(part, _)| part));
    }
    match found.is_empty() && shut.len() <= crate::elab::TRIED_AT_MOST {
        true => shut,
        false => found,
    }
}

/// What [`stand_between`] finds.
pub(in crate::session) struct Between {
    /// the abstract definitions that stand between the two, in the order met and each once
    pub found: Vec<DefId>,
    /// The two terms differ whatever unfolds in them: somewhere two different constructors, two different literals or two different type formers are
    /// compared, with nothing above them that can unfold or compute. (`false` says nothing. And `true` does not say that no `unfolding` line cures
    /// the declaration: under a line its elaboration may go another way, and come to compare other terms.)
    pub for_good: bool,
}

/// Whether `a` and `b` are built by two different constructors, are two different literals, or are built by two different type formers. (Two universes are left
/// out: a level may be undetermined. So are `V` and a composite, which can compute, and, for caution, an extension type and a cubical subtype.)
fn clash(ts: &Terms, a: TmId, b: TmId) -> bool {
    let ((x, _), (y, _)) = (spine(ts, a), spine(ts, b));
    let former = |t: TmId| {
        matches!(
            ts.get(t),
            Tm::DataTy(..)
                | Tm::RecordTy(..)
                | Tm::RecTy(_)
                | Tm::Pi(..)
                | Tm::Type(_)
                | Tm::IType
                | Tm::CofType
        )
    };
    match (ts.get(x), ts.get(y)) {
        (Tm::Con(c, _), Tm::Con(d, _)) => c != d,
        (Tm::Lit(k), Tm::Lit(l)) => k != l,
        (Tm::Type(_), Tm::Type(_)) => false,
        _ => former(x) && former(y) && !of_one_kind(ts, x, y),
    }
}

/// The abstract definitions that stand between `a` and `b`, two normal forms (or two terms as quoted, shown or computed in part: the head of this
/// file) that were not found equal, in the order met and each once. The two are walked side by side as long as their nodes are of one kind. Where one side waits for an abstract
/// definition and the other for none, or for another, what is waited for counts, and the walk goes no further there: what such
/// a call is applied to may never be looked at once it unfolds. Where both sides wait for ONE abstract definition they are
/// walked on, part by part: `f (g a)` against `f b` asks for `g`. The definition itself counts only if some of their parts
/// differ for good and nothing stands between any: `f zero` against `f (suc zero)`. (Two calls that are written alike are
/// equal, and ask for nothing.) Where the two differ for good, as two constructors do, nothing is asked for.
/// `assumed`: the proposition symbols that are assumed where the two stand ([`with_what_they_entail`], [`unfolds`]). `through`: what "waits for" follows.
/// `head_form`: a term over the context of `a` and `b` computed to head form ([`HeadForm`]), or `None` if that is not to be had. It is asked
/// of two terms that are not of one kind, or are calls with different heads, and stand beneath no binder and no face of `a` and `b`. Where
/// the two values are stuck on different things, what they are stuck on counts. So does what both are stuck on where neither head
/// form could be read back. Otherwise the walk goes on with the two head forms, a term whose head form could not be read back
/// standing as it is. Where all that has found nothing, it
/// is asked of two calls of one definition there that are not written alike, the outermost first: what they compute to may never
/// look at the arguments in which they differ. What it gave is not computed again, and nothing is computed once something has been
/// found: what is found is tried, and the next refusal is asked again. A native operation counts as nothing found in all this, and
/// is given only if there is nothing else to give: so where one side waits for nothing but such an operation, the two are computed to head
/// form too. A definition of which `may_unfold` says no counts as nothing found too, since no line can name it either. It is given all the same, so
/// that the report can say what is shut.
pub(in crate::session) fn stand_between(
    globals: &Globals,
    a: TmId,
    b: TmId,
    assumed: &[DefId],
    through: Through,
    may_unfold: &dyn Fn(DefId) -> bool,
    head_form: &mut dyn FnMut(TmId) -> Option<HeadForm>,
) -> Between {
    /// Where two terms stand.
    #[derive(Clone, Copy, PartialEq)]
    enum At {
        /// beneath no binder of the two that are compared
        Open,
        /// so too, and they are head forms already
        Computed,
        /// beneath a binder, or a face, which the context that head forms are computed in does not assume
        Under,
    }
    enum Work {
        /// two terms, where they stand, and whether they stand FIRM: only constructors, the arguments of data and record types, `Π`, `λ`, record types
        /// and records stand above them, so that they are compared whatever unfolds in the two sides
        Pair(TmId, TmId, At, bool),
        /// what the values of two terms are stuck on
        Stuck(Option<DefId>, Option<DefId>),
        /// the parts of two terms that wait for this definition have been walked; before that, a definition had been met so
        /// many times, and so many pairs had been seen to differ for good
        Calls(DefId, usize, usize),
        /// the parts of these two calls of one definition have been walked; the counts before that, as for `Calls`
        Folded(TmId, TmId, usize, usize),
    }
    let (ts, hold) = (globals.terms(), with_what_they_entail(globals, assumed));
    let (natives, mut room) = (crate::elab::seen::native_ops(globals), ARGUMENTS);
    // (what no line can name counts only where nothing else is found; `may_unfold` is asked once of each definition)
    let may = std::cell::RefCell::new(crate::hash::Map::new());
    let nameable = |d: &DefId| {
        !natives.contains(d) && *may.borrow_mut().entry(*d).or_insert_with(|| may_unfold(*d))
    };
    let nothing_yet = |found: &[DefId]| !found.iter().any(nameable);
    let (mut found, mut looked) = (Vec::new(), 0usize);
    let (mut todo, mut for_good) = (vec![Work::Pair(a, b, At::Open, true)], false);
    // (pairs of calls of one definition whose arguments differ for good with nothing between any, the outermost first)
    let mut folded = std::collections::VecDeque::new();
    // how many pairs differed for good, and how many times a definition was met (one that is in `found` already too)
    let (mut apart, mut met) = (0usize, 0usize);
    fn note(found: &mut Vec<DefId>, met: &mut usize, d: DefId) {
        *met += 1;
        if !found.contains(&d) {
            found.push(d);
        }
    }
    let mut computed = |a: TmId, b: TmId, firm: bool| {
        // (a side that was not computed stands as it is)
        let as_it_is = |term| HeadForm {
            stuck_on: None,
            term: Some(term),
        };
        let (x, y) = match (head_form(a), head_form(b)) {
            (None, None) => return None,
            (x, y) => (x.unwrap_or(as_it_is(a)), y.unwrap_or(as_it_is(b))),
        };
        match (x.term, y.term) {
            _ if x.stuck_on != y.stuck_on => Some(Work::Stuck(x.stuck_on, y.stuck_on)),
            // (neither can be walked: what both are stuck on, if anything. Else nothing is to be had, and the two are walked as they stand)
            (None, None) => x.stuck_on.map(|d| Work::Stuck(Some(d), None)),
            (x_term, y_term) => Some(Work::Pair(
                x_term.unwrap_or(a),
                y_term.unwrap_or(b),
                At::Computed,
                firm,
            )),
        }
    };
    loop {
        let Some(work) = todo.pop() else {
            // (a pair whose head forms are not to be had is passed over)
            let Some((a, b)) = nothing_yet(&found).then(|| folded.pop_front()).flatten() else {
                break;
            };
            todo.extend(computed(a, b, false));
            continue;
        };
        let (a, b, at, firm) = match work {
            Work::Pair(a, b, at, firm) => (a, b, at, firm),
            Work::Stuck(c, d) => {
                (c.into_iter().chain(d)).for_each(|d| note(&mut found, &mut met, d));
                continue;
            }
            Work::Calls(d, met_before, apart_before) => {
                if met == met_before && apart > apart_before {
                    note(&mut found, &mut met, d);
                }
                continue;
            }
            // (an outer pair's parts are done after an inner pair's)
            Work::Folded(a, b, met_before, apart_before) => {
                if met == met_before && apart > apart_before {
                    folded.push_front((a, b));
                }
                continue;
            }
        };
        looked += 1;
        // (A twin has no name of its own, takes other arguments than the `abbrev` whose body it holds, and that body is short: it is read through.)
        let [a, b] = [a, b].map(|t| a_twins_call_unfolded(globals, t).unwrap_or(t));
        if a == b {
            continue;
        }
        if looked > PAIRS {
            break;
        }
        match (
            waits_for(globals, &natives, &mut room, a, &hold, through),
            waits_for(globals, &natives, &mut room, b, &hold, through),
        ) {
            (c, d) if c != d => {
                (c.into_iter().chain(d)).for_each(|d| note(&mut found, &mut met, d));
                // (nothing that a line can name so far: the call's value may be stuck on more than its text shows)
                if at == At::Open
                    && nothing_yet(&found)
                    && let Some(pair) = computed(a, b, false)
                {
                    todo.push(pair);
                }
            }
            // neither waits, or both wait for one definition: they are walked on, part by part
            (one, _) => {
                if let Some(c) = one {
                    todo.push(Work::Calls(c, met, apart));
                }
                let (xs, ys) = (parts(ts, a), parts(ts, b));
                let alike = of_one_kind(ts, a, b) && xs.len() == ys.len();
                // (two calls are unlike if their heads are)
                let calls = matches!(ts.get(a), Tm::App(..));
                let one_head = alike && (!calls || of_one_kind(ts, xs[0].0, ys[0].0));
                if at == At::Open
                    && !one_head
                    && nothing_yet(&found)
                    && let Some(pair) = computed(a, b, firm)
                {
                    todo.push(pair);
                    continue;
                }
                if !alike {
                    apart += 1;
                    for_good |= firm && clash(ts, a, b);
                    continue;
                }
                if at == At::Open
                    && one.is_none()
                    && calls
                    && matches!(ts.get(xs[0].0), Tm::Def(..))
                {
                    todo.push(Work::Folded(a, b, met, apart));
                }
                // (pushed last first, so that they are walked in order)
                let faced = matches!(ts.get(a), Tm::Sys(..) | Tm::SubTy(..) | Tm::OutS(..));
                let within = |k: u32| match (at, k) {
                    (At::Under, _) | (_, 1..) => At::Under,
                    _ if faced => At::Under,
                    _ => At::Open,
                };
                // (not a call of a variable: its result may be of a type with one element, and then its arguments do not matter)
                let held = |head: TmId| matches!(ts.get(head), Tm::DataTy(..) | Tm::RecordTy(..));
                let firm = firm
                    && one.is_none()
                    && match ts.get(a) {
                        Tm::App(..) => held(xs[0].0) && held(ys[0].0),
                        Tm::Con(..) | Tm::Pi(..) | Tm::Lam(..) | Tm::RecTy(_) | Tm::Rec(_) => true,
                        _ => false,
                    };
                let pairs = xs.into_iter().zip(ys).rev();
                todo.extend(pairs.map(|((x, k), (y, l))| Work::Pair(x, y, within(k.max(l)), firm)));
            }
        }
    }
    if !nothing_yet(&found) {
        found.retain(|d| !natives.contains(d));
    }
    Between { found, for_good }
}
