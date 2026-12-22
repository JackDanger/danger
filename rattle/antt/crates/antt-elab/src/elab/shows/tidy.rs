// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Display tidying (docs/elaborator/s7-report-and-formatter.md §7.2 "As built", which has the
//! rule table). A value SHOWN — in a goal, in a message — is read back with definitions folded,
//! which keeps `add n m` from printing as an eliminator. The index
//! unifier's toolkit is a set of definitions too: `Prim.tr`, `Prim.J`, `Prim.J'` and §6.7's
//! `Y.ap_c`, `Y.no_confusion`. Beneath a match with index equations (matches §11.5 rule 3) a sibling
//! case's value or a path constructor's prescribed face is the compiled eliminator applied to
//! `refl` proofs; folded, it reads as that eliminator stuck on `Prim.tr … refl x`, kilobytes long,
//! where the value is `suc k`.
//!
//! [`tidy`] rewrites such a term for display only, ON TERMS: where a toolkit definition stands
//! applied to the `refl`s or constructors its computation rule needs, the rule's right-hand side
//! replaces it; the β-redexes and eliminator-at-constructor redexes that exposes are taken the
//! same way (substitution; the method applied to the fields and hypotheses), step by step at the
//! head, and a rewritten subterm is kept only if, its own subterms tidied too, it is no larger
//! than what it replaces. Nothing is evaluated — the kernel's evaluator is not called and no
//! definition is unfolded, a user's least of all — so the only cost is steps, budgeted per call at
//! a fixed number per node of the term and at a fraction of what the declaration has left
//! ([`WORK`]): linear in what is read back, the same kind of charge as read-back's own —
//! spent, like it, in the middle of the declaration's elaboration, so a declaration already
//! within that margin of its limit can cross it (outside the budget: the walk, a step per
//! node, and the costing of the one step that would cross it; the cap only keeps the rewriting
//! from finishing the budget alone). Each rewrite is one of the equations the kernel
//! computes by (the table in s7), so the result is definitionally the input. (When the store
//! has a scoped step allowance this should become the kernel's own evaluation under one, and
//! the rewriting below be deleted.)

use super::Elab;
use super::termmap::{instantiate_with, map_term, map_vars_with};
use crate::elab::shows::kcx::*;
use crate::hash::{Map, Set};
use antt_terms::data::FieldKind;
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DefId, LevelArgs, SortRef, Terms, Tm, TmId};

/// Sizes are compared up to this many nodes: counting stops here, so a subterm of at least this
/// size is never replaced.
const SIZE_CAP: usize = 1 << 14;

/// Head steps one subterm's rewrite may take before it is abandoned.
const MAX_STEPS: usize = 1 << 8;

/// A rewrite whose running term reaches this many times the subterm's size is abandoned (β
/// can grow a term before the toolkit shrinks it; the final test is "no larger", after the
/// reduct's own subterms are tidied).
const GROWTH: usize = 4;

/// One [`tidy`] call may spend this many elaboration steps per node of the term it is given
/// (plus a small constant) on rewriting — substitution is charged a step per node it visits —
/// after which every further rewrite is abandoned and the rest of the term left as read back.
const WORK: u64 = 8;

/// A toolkit definition's computation rule, by argument positions counted past the level
/// arguments (the table in s7 §7.2; derived.rs's module doc and prelude/Prim.antt are the
/// definitions).
#[derive(Clone)]
enum Rule {
    /// `tr A a P b e x ≡ x`, `J A a P d b p ≡ d`, `J' A b P d a e ≡ d` when the proof (`e`/`p`, at
    /// `proof`) is
    /// `refl`: the first `arity` arguments replaced by the one at `result`
    Select {
        proof: usize,
        result: usize,
        arity: usize,
    },
    /// `Y.no_confusion ps R (c ā) t refl k ≡ k refl … refl` (one `refl` per field of `c`, and one
    /// more):
    /// `np` = |ps|
    NoConf { np: usize },
    /// `Y.ap_c ps s̄ t̄ ē ≡ refl` when every `ē` (at `refls`) is `refl`; `arity` = |ps| +
    /// 3·|fields|
    Ap {
        refls: std::ops::Range<usize>,
        arity: usize,
    },
}

struct Toolkit {
    rules: Map<DefId, Rule>,
    refl: ConRef,
}

impl Toolkit {
    fn of(el: &Elab<'_>) -> Option<Toolkit> {
        let prim = el.seen.prim()?;
        let mut rules = Map::default();
        rules.insert(
            prim.tr,
            Rule::Select {
                proof: 4,
                result: 5,
                arity: 6,
            },
        );
        rules.insert(
            prim.j,
            Rule::Select {
                proof: 5,
                result: 3,
                arity: 6,
            },
        );
        rules.insert(
            prim.j_sym,
            Rule::Select {
                proof: 5,
                result: 3,
                arity: 6,
            },
        );
        #[expect(
            clippy::disallowed_methods,
            reason = "rules for every derived family, to tidy a shown value: report text only. no_confusion's records a read where it fires; ap_c's goes by a count of arguments, with which any term that holds an ap_c was compiled (argued, not tested)"
        )]
        for (s, decl) in el.seen.every_derived_with_its_declaration() {
            let np = decl.nparams();
            for (&ci, &a) in &s.ap {
                let nf = decl.cons[ci as usize].fields.len();
                rules.insert(
                    a,
                    Rule::Ap {
                        refls: np + 2 * nf..np + 3 * nf,
                        arity: np + 3 * nf,
                    },
                );
            }
            if let Some(d) = s.no_confusion_fn {
                rules.insert(d, Rule::NoConf { np });
            }
        }
        Some(Toolkit {
            rules,
            refl: prim.refl,
        })
    }
}

/// Does `t` mention a toolkit definition at all (something [`tidy`] might compute away)? A walk
/// of the term graph, each node once; nothing is evaluated and no step is counted.
pub(crate) fn mentions_toolkit(el: &Elab<'_>, t: TmId) -> bool {
    let Some(kit) = Toolkit::of(el) else {
        return false;
    };
    let ts = el.terms();
    let mut seen: Set<TmId> = Set::default();
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let Tm::Def(d, _) = ts.get(t)
            && kit.rules.contains_key(&d)
        {
            return true;
        }
        ts.each_child(t, &mut |c| todo.push(c));
    }
    false
}

/// `t` — a term read back legibly in `k` — with the toolkit computed away wherever that leaves
/// a smaller term (module doc).
pub(crate) fn tidy(el: &Elab<'_>, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    let t = toolkit_computed(el, k, st, t);
    el.with_patterns_folded(k, st, t)
}

fn toolkit_computed(el: &Elab<'_>, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    let Some(kit) = Toolkit::of(el) else {
        return t;
    };
    let mut tidy = Tidy {
        el,
        kit,
        limit: 0,
        memo: Map::default(),
        sizes: Map::default(),
        abandoned: Set::default(),
    };
    // the call's rewriting budget: WORK steps a node — and never more than a sixteenth of what
    // the declaration has left, so that no number of calls can spend the declaration's steps
    // to the end by rewriting (each leaves fifteen sixteenths of what it found)
    let own = WORK * tidy.size(t) as u64 + 256;
    let left = el.seen.max_steps().saturating_sub(st.steps());
    if left / 16 < own && mentions_toolkit(el, t) {
        // (what this call rewrites now depends on the limit's value: said to the cache. Not for a
        // term with nothing of the toolkit in it: what callers pass is read back from values, so
        // its only redexes are the ones a toolkit rule exposes, and without one nothing is
        // rewritten under any budget. A caller that passed a BUILT term would break that.)
        el.seen.limit_felt(super::error::Limit::Steps);
    }
    tidy.limit = st.steps() + own.min(left.min(st.steps_left()) / 16);
    tidy.walk(k, st, t)
}

struct Tidy<'e, 'a> {
    el: &'e Elab<'a>,
    kit: Toolkit,
    /// the elaboration-step count at which this call's rewriting budget runs out ([`WORK`]):
    /// past it [`Self::reduce`] takes no further step, and [`Self::affordable`] refuses a
    /// substitution that would cross it
    limit: u64,
    /// (term, binder depth) ↦ its tidied form: a subterm reached again (a reduct re-presents the
    /// arguments it was built from) is not walked twice. Sound because the binders the walk
    /// enters are plain variables, so a term reads the same under any of them at one depth.
    memo: Map<(TmId, u32), TmId>,
    /// tree sizes, memoized ([`Self::size`])
    sizes: Map<TmId, usize>,
    /// subterms whose rewrite ran out of budget: met again inside an enclosing redex's reduct,
    /// they are not stepped into a second time
    abandoned: Set<TmId>,
}

/// What [`Tidy::is`] asks of an argument term.
#[derive(Clone, Copy)]
enum Want {
    Refl,
    Con,
}

impl Tidy<'_, '_> {
    /// `t` with its subterms tidied in place, then itself rewritten at the head ([`Self::reduce`])
    /// if it is an application or projection. Entered: `λ`, `Π` and dimension binders,
    /// constructor, record and application arguments, `coe`/`hcom`-style arguments under no
    /// binder. Left as read back: a system's clauses (a path type's endpoints), a `coe`/`hcom`
    /// line, a proof or cofibration λ. (`k` follows the binders only so that [`Self::is`] can
    /// look a variable up; nothing is evaluated.)
    fn walk(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        let key = (t, k.lvl().0);
        if let Some(&r) = self.memo.get(&key) {
            return r;
        }
        let r = self.walk_node(k, st, t);
        self.memo.insert(key, r);
        r
    }

    fn walk_node(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        st.step();
        st.probe_stack();
        let ts = self.el.terms();
        match ts.get(t) {
            Tm::App(..) => {
                let (h, args) = spine(ts, t);
                let h2 = self.walk(k, st, h);
                let args2: Vec<TmId> = args.iter().map(|&a| self.walk(k, st, a)).collect();
                let t2 = if h2 != h || args2 != args {
                    respine(ts, h2, &args2)
                } else {
                    t
                };
                self.settle(k, st, t2)
            }
            Tm::Proj(u, f) => {
                let u2 = self.walk(k, st, u);
                let t2 = if u2 == u { t } else { ts.add(Tm::Proj(u2, f)) };
                self.settle(k, st, t2)
            }
            Tm::Con(c, args) => {
                let old: Vec<TmId> = (0..args.len()).map(|i| ts.arg(args, i)).collect();
                let new: Vec<TmId> = old.iter().map(|&a| self.walk(k, st, a)).collect();
                if new == old {
                    t
                } else {
                    ts.add(Tm::Con(c, ts.args(&new)))
                }
            }
            Tm::Rec(fs) => {
                let old: Vec<_> = (0..fs.len()).map(|i| ts.field(fs, i)).collect();
                let new: Vec<_> = old.iter().map(|&(f, a)| (f, self.walk(k, st, a))).collect();
                if new == old {
                    t
                } else {
                    ts.add(Tm::Rec(ts.fields(&new)))
                }
            }
            Tm::RecTy(fs) => {
                let old: Vec<_> = (0..fs.len()).map(|i| ts.field(fs, i)).collect();
                let mut new = Vec::with_capacity(old.len());
                let mut k2 = k.clone();
                for &(f, a) in &old {
                    let a2 = self.walk(&k2, st, a);
                    k2 = k2.bind(st, f, Val::NONE);
                    new.push((f, a2));
                }
                if new == old {
                    t
                } else {
                    ts.add(Tm::RecTy(ts.fields(&new)))
                }
            }
            Tm::Pi(x, a, b) => {
                let a2 = self.walk(k, st, a);
                // (the domain's SORT decides the variable's: an interval or cofibration domain is
                // literally that type former in a read-back term)
                let dom = match ts.get(a2) {
                    Tm::IType => Val::INTERVAL,
                    Tm::CofType => Val::COF_SORT,
                    _ => Val::NONE,
                };
                let b2 = self.walk(&k.bind(st, x, dom), st, b);
                if (a2, b2) == (a, b) {
                    t
                } else {
                    ts.add(Tm::Pi(x, a2, b2))
                }
            }
            // binders entered here get a placeholder type: only `is` ever looks these variables
            // up, and it reads their value, never their type (`KCxt::bind` reads it to sort them)
            Tm::Lam(x, b) => {
                let b2 = self.walk(&k.bind(st, x, Val::NONE), st, b);
                if b2 == b { t } else { ts.add(Tm::Lam(x, b2)) }
            }
            Tm::ILam(x, b) => {
                let b2 = self.walk(&k.bind(st, x, Val::INTERVAL), st, b);
                if b2 == b { t } else { ts.add(Tm::ILam(x, b2)) }
            }
            Tm::ExtLam(x, b) => {
                let b2 = self.walk(&k.bind(st, x, Val::INTERVAL), st, b);
                if b2 == b {
                    t
                } else {
                    ts.add(Tm::ExtLam(x, b2))
                }
            }
            Tm::Ext(x, b) => {
                let b2 = self.walk(&k.bind(st, x, Val::INTERVAL), st, b);
                if b2 == b { t } else { ts.add(Tm::Ext(x, b2)) }
            }
            // the family tidied; the boundary system left (its components hold under their
            // clauses only)
            Tm::ExtBody(fam, sys) => {
                let fam2 = self.walk(k, st, fam);
                if fam2 == fam {
                    t
                } else {
                    ts.add(Tm::ExtBody(fam2, sys))
                }
            }
            Tm::Sys(_) | Tm::LamP(..) | Tm::CLam(..) | Tm::Bind(..) => t,
            // the rest of the cubical fragment: children under no binder tidied in place (a
            // `coe`'s argument, an `hcom`'s cap, a path application's head), then the head rule
            _ => {
                let mut changed = false;
                let rebuilt = ts.map_shape(t, &mut |c, binders| {
                    if binders != 0 {
                        return c;
                    }
                    let c2 = self.walk(k, st, c);
                    changed |= c2 != c;
                    c2
                });
                let t2 = match rebuilt {
                    Some(t2) if changed => t2,
                    _ => t,
                };
                self.settle(k, st, t2)
            }
        }
    }

    /// `t` (its subterms already tidied) with its head rewritten ([`Self::reduce`]) and the
    /// reduct's own subterms tidied in turn — if that comes out no larger than `t`; else `t`.
    fn settle(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        let Some(r) = self.reduce(k, st, t) else {
            return t;
        };
        let r = self.walk(k, st, r);
        if self.size(r) <= self.size(t) { r } else { t }
    }

    /// `t` rewritten at its head by [`Self::step`] until no step applies (or the running term is
    /// one an earlier rewrite gave up on): `Some` if at least one step applied, no more than
    /// [`MAX_STEPS`] did, the call's budget was not crossed meanwhile, and the result is a
    /// different term under [`GROWTH`] times `t`'s size (whether it is KEPT is [`Self::settle`]'s
    /// test, after its subterms are tidied); `None` (keep `t`) otherwise.
    fn reduce(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> Option<TmId> {
        if self.abandoned.contains(&t) {
            return None;
        }
        let before = self.size(t);
        if before >= SIZE_CAP || st.steps() > self.limit {
            return None;
        }
        let mut cur = self.step(k, st, t)?;
        let done = |this: &mut Self, cur: TmId| {
            (cur != t && this.size(cur) < GROWTH * before).then_some(cur)
        };
        for _ in 0..MAX_STEPS {
            st.step();
            if st.steps() > self.limit {
                break;
            }
            if self.abandoned.contains(&cur) {
                return done(self, cur);
            }
            match self.step(k, st, cur) {
                Some(next) => cur = next,
                None => return done(self, cur),
            }
        }
        self.abandoned.insert(t);
        None
    }

    /// `body`, closed over exactly `args.len()` binders, instantiated at `args` without contracting
    /// any redex that creates ([`super::termmap::instantiate_with`]) — or `None`, the step not
    /// taken, if that would take the current rewrite past its budget ([`Self::affordable`]).
    fn instantiate(&mut self, st: &mut Reader<'_, '_>, body: TmId, args: &[TmId]) -> Option<TmId> {
        let ts = self.el.terms();
        self.affordable(st, body, args)
            .then(|| instantiate_with(ts, st, body, args, false))
    }

    /// The body of `λ x₁ … x_m. body` met by `args` (`args[0]` for `x₁`): those indices replaced,
    /// the body's other free indices lowered by `m`, nothing contracted — or `None` under the
    /// same budget rule as [`Self::instantiate`]. (`instantiate` is for a CLOSED body.)
    fn beta(&mut self, st: &mut Reader<'_, '_>, body: TmId, args: &[TmId]) -> Option<TmId> {
        let ts = self.el.terms();
        if !self.affordable(st, body, args) {
            return None;
        }
        let m = args.len() as u32;
        Some(map_vars_with(ts, st, body, 0, false, &mut |s, under, i| {
            if i.0 < under {
                return None;
            }
            let j = i.0 - under; // 0 is x_m, m-1 is x₁
            Some(if j < m {
                super::termmap::shift_with(ts, s, args[(m - 1 - j) as usize], under, false)
            } else {
                ts.add(Tm::Var(antt_terms::syntax::Ix(i.0 - m)))
            })
        }))
    }

    /// Whether substituting `args` for `body`'s innermost `args.len()` free indices stays within
    /// the call's budget: a step per node of `body`, plus a copy of an argument for
    /// each of its occurrences under a binder (an occurrence under none shares the argument).
    /// Counting the occurrences is itself a pass over `body`, charged.
    fn affordable(&mut self, st: &mut Reader<'_, '_>, body: TmId, args: &[TmId]) -> bool {
        let ts = self.el.terms();
        let n = args.len() as u32;
        let sizes: Vec<u64> = args.iter().map(|&a| self.size(a) as u64).collect();
        let mut cost = self.size(body) as u64;
        map_vars_with(ts, st, body, 0, false, &mut |_, under, i| {
            if under > 0 && i.0 >= under && i.0 - under < n {
                cost += sizes[(n - 1 - (i.0 - under)) as usize];
            }
            None
        });
        st.steps() + cost <= self.limit
    }

    /// Node count of the term as a TREE below `t` (a shared subterm counted each time it is
    /// reached, as a reader meets it), capped at [`SIZE_CAP`]; memoized per node, so sizing every
    /// subterm of a term is linear in it.
    fn size(&mut self, t: TmId) -> usize {
        let ts = self.el.terms();
        // post-order with an explicit stack: terms shown can be deeper than the thread's
        let mut stack = vec![(t, false)];
        while let Some((u, done)) = stack.pop() {
            if self.sizes.contains_key(&u) {
                continue;
            }
            if !done {
                stack.push((u, true));
                ts.each_child(u, &mut |c| {
                    if !self.sizes.contains_key(&c) {
                        stack.push((c, false));
                    }
                });
            } else {
                let mut n = 1usize;
                ts.each_child(u, &mut |c| n = n.saturating_add(self.sizes[&c]));
                self.sizes.insert(u, n.min(SIZE_CAP));
            }
        }
        self.sizes[&t]
    }

    /// One rewrite at the head of `t`, or `None` if none applies: a toolkit rule whose `refl`s or
    /// constructors are in place ([`Rule`]), β for a λ met by an argument (a dimension λ only by
    /// a dimension VARIABLE, so no cofibration in the body needs deciding), ι for an eliminator
    /// met by a point or path constructor of its type ([`Self::iota`]), a projection from a record
    /// literal — and, so that those can meet, a step inside the head of a projection or of a
    /// path application.
    fn step(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> Option<TmId> {
        // (recurses once for each projection or (path) application at the head of another)
        st.probe_stack();
        let ts = self.el.terms();
        match ts.get(t) {
            Tm::App(..) => {
                let (h, args) = spine(ts, t);
                match ts.get(h) {
                    // β, a whole λ-telescope at once (one substitution pass, not one per binder);
                    // a dimension λ only by a dimension VARIABLE
                    Tm::Lam(..) | Tm::ILam(..) => {
                        let mut body = h;
                        let mut taken = 0;
                        while taken < args.len() {
                            match ts.get(body) {
                                Tm::Lam(_, b) => body = b,
                                Tm::ILam(_, b) if matches!(ts.get(args[taken]), Tm::Var(_)) => {
                                    body = b
                                }
                                _ => break,
                            }
                            taken += 1;
                        }
                        if taken == 0 {
                            return None;
                        }
                        let reduct = self.beta(st, body, &args[..taken])?;
                        Some(respine(ts, reduct, &args[taken..]))
                    }
                    Tm::Def(d, _) => {
                        let rule = self.kit.rules.get(&d)?.clone();
                        self.by_rule(k, st, &rule, &args)
                    }
                    Tm::Elim(s, ls) => self.iota(ts, st, s, ls, &args),
                    // a redex one application down (`(r.f) x` with `r` a literal, `(p @ i) x`)
                    Tm::Proj(..) | Tm::ExtApp(_) => {
                        self.step(k, st, h).map(|h2| respine(ts, h2, &args))
                    }
                    _ => None,
                }
            }
            Tm::Proj(u, f) => match ts.get(u) {
                Tm::Rec(fs) => (0..fs.len())
                    .map(|i| ts.field(fs, i))
                    .find(|(g, _)| *g == f)
                    .map(|(_, v)| v),
                _ => self.step(k, st, u).map(|u2| ts.add(Tm::Proj(u2, f))),
            },
            // `(⟨i⟩ b) @ r …` at dimension VARIABLES: the body at those variables (the boundary
            // concerns only a neutral head); one layer per dimension
            Tm::ExtApp(run) => {
                let parts = ts.arg_vec(run);
                let (head, dims) = (parts[0], &parts[1..]);
                let mut body = head;
                for &r in dims {
                    match (ts.get(body), ts.get(r)) {
                        (Tm::ExtLam(_, b), Tm::Var(_)) => body = self.beta(st, b, &[r])?,
                        // not (yet) an abstraction at every dimension: a step in the head instead
                        _ => {
                            return self.step(k, st, head).map(|h2| {
                                let mut parts = parts.clone();
                                parts[0] = h2;
                                ts.add(Tm::ExtApp(ts.args(&parts)))
                            });
                        }
                    }
                }
                Some(body)
            }
            _ => None,
        }
    }

    /// The toolkit rule's right-hand side for `d args`, if its `refl`s/constructors are in place
    /// and
    /// the application is full.
    fn by_rule(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        rule: &Rule,
        args: &[TmId],
    ) -> Option<TmId> {
        let ts = self.el.terms();
        let refl = || ts.add(Tm::Con(self.kit.refl, ts.args(&[])));
        match rule {
            Rule::Select {
                proof,
                result,
                arity,
            } => (args.len() >= *arity && self.is(k, st, args[*proof], Want::Refl).is_some())
                .then(|| respine(ts, args[*result], &args[*arity..])),
            Rule::NoConf { np } => {
                if args.len() < np + 5 || self.is(k, st, args[np + 3], Want::Refl).is_none() {
                    return None;
                }
                let c = self.is(k, st, args[np + 1], Want::Con)?;
                let nf = self.el.data_read(c.data)?.con(c).fields.len();
                let refls: Vec<TmId> = (0..=nf).map(|_| refl()).collect();
                let applied = respine(ts, args[np + 4], &refls);
                Some(respine(ts, applied, &args[np + 5..]))
            }
            Rule::Ap { refls, arity } => (args.len() >= *arity
                && refls
                    .clone()
                    .all(|i| self.is(k, st, args[i], Want::Refl).is_some()))
            .then(|| respine(ts, refl(), &args[*arity..])),
        }
    }

    /// The constructor the term `a` is — written, or the value the context holds for a variable
    /// (matches §7.9 defines solved equation variables so; read without forcing anything) — if it is
    /// one, and for `Want::Refl` if it is `refl` (the bare `Y.ap_c` of a parameterless type's
    /// fieldless constructor, which is `refl`, counts).
    fn is(&self, k: &KCxt, st: &mut Reader<'_, '_>, a: TmId, want: Want) -> Option<ConRef> {
        let ok = |c: ConRef| match want {
            Want::Refl => (c == self.kit.refl).then_some(c),
            Want::Con => Some(c),
        };
        match self.el.terms().get(a) {
            Tm::Con(c, _) => ok(c),
            // a parameterless type's fieldless constructor's `Y.ap_c` is `refl` outright
            Tm::Def(d, _) => match (want, self.kit.rules.get(&d)) {
                (Want::Refl, Some(Rule::Ap { refls, .. })) if refls.is_empty() => {
                    Some(self.kit.refl)
                }
                _ => None,
            },
            Tm::Var(ix) => match st.m.view(st.peek(k.value(st, ix.0))) {
                Form::Con(c, _) => ok(st.con(c)),
                _ => None,
            },
            _ => None,
        }
    }

    /// ι for `elim_X{ℓ̄} ps P̄ m̄ ē (c …) rest` on terms, as `Ev::elim_apply` computes it: at a
    /// POINT
    /// constructor `c v̄`, its method applied to each field followed, for a recursive field
    /// `r : X' ps ē'`, by the hypothesis `elim_X'{ℓ̄} ps P̄ m̄ ē' r` (ē' instantiated at the
    /// parameters,
    /// the earlier fields and the level arguments `ℓ̄`); at a PATH constructor `c{ℓ̄} ps v̄ ī` at
    /// dimension variables, the declaration's derived right-hand side instantiated at the shared
    /// arguments, each sort's eliminator at them, the fields, the dimensions and `ℓ̄`. Not taken
    /// (the application stays): an infinitary recursive field, a literal, a composite, a path
    /// constructor at an endpoint.
    fn iota(
        &mut self,
        ts: &Terms,
        st: &mut Reader<'_, '_>,
        s: SortRef,
        ls: antt_terms::syntax::LevelArgs,
        args: &[TmId],
    ) -> Option<TmId> {
        let decl = self.el.data_read(s.data)?;
        let at = decl.elim_prefix(s.sort);
        let scrut = *args.get(at)?;
        let shared = &args[..decl.elim_shared()];
        let np = decl.nparams();
        match ts.get(scrut) {
            Tm::Con(c, fields) if c.data == s.data => {
                let cd = decl.con(c);
                let fields: Vec<TmId> = (0..fields.len()).map(|i| ts.arg(fields, i)).collect();
                let method = args[np + decl.nsorts() + cd.method_index as usize];
                let mut margs = Vec::with_capacity(2 * fields.len());
                for (i, (&f, kind)) in fields.iter().zip(&cd.kinds).enumerate() {
                    margs.push(f);
                    if let FieldKind::Rec {
                        sort,
                        arity,
                        indices,
                    } = *kind
                    {
                        if arity != 0 {
                            return None;
                        }
                        let mut scope: Vec<TmId> = shared[..np].to_vec();
                        scope.extend_from_slice(&fields[..i]);
                        let mut idx = Vec::with_capacity(indices.len());
                        for j in 0..indices.len() {
                            let e = at_levels(ts, st, ts.arg(indices, j), ls);
                            idx.push(self.instantiate(st, e, &scope)?);
                        }
                        let head = ts.add(Tm::Elim(SortRef { data: s.data, sort }, ls));
                        let hyp = respine(ts, respine(ts, respine(ts, head, shared), &idx), &[f]);
                        margs.push(hyp);
                    }
                }
                Some(respine(ts, respine(ts, method, &margs), &args[at + 1..]))
            }
            Tm::App(..) => {
                let (h, cargs) = spine(ts, scrut);
                let Tm::PathCon(c, _) = ts.get(h) else {
                    return None;
                };
                if c.data != s.data {
                    return None;
                }
                let cd = decl.con(c);
                let body = cd.path.as_ref().map(|_| cd.iota.rhs)?;
                // the constructor's own spine: parameters, fields, dimensions — all present, the
                // dimensions variables (at an endpoint the body's boundary clauses would need
                // deciding, which is the evaluator's to do)
                let nf = cd.fields.len();
                if cargs.len() != np + nf + cd.dims as usize
                    || !cargs[np + nf..]
                        .iter()
                        .all(|&r| matches!(ts.get(r), Tm::Var(_)))
                {
                    return None;
                }
                // the rule's scope: the shared arguments, each sort's eliminator at them, then
                // the constructor's fields and dimensions (`antt_terms::data::Iota`)
                let mut scope: Vec<TmId> = shared.to_vec();
                scope.extend((0..decl.nsorts() as u32).map(|sort| {
                    let head = ts.add(Tm::Elim(SortRef { data: s.data, sort }, ls));
                    respine(ts, head, shared)
                }));
                scope.extend_from_slice(&cargs[np..]);
                let body = at_levels(ts, st, body, ls);
                let reduct = self.instantiate(st, body, &scope)?;
                Some(respine(ts, reduct, &args[at + 1..]))
            }
            _ => None,
        }
    }
}

/// `t`, a term scoped under a data declaration's level parameters (its derived terms are), at the
/// level arguments `ls` an eliminator of it carries: parameter `k` becomes `ls[k]` in every
/// `Type ℓ` and level-argument list — what the evaluator's level environment does for the value.
fn at_levels(ts: &Terms, st: &mut Reader<'_, '_>, t: TmId, ls: LevelArgs) -> TmId {
    let given: Vec<Level> = (0..ls.len()).map(|i| ts.level_arg(ls, i)).collect();
    if given.is_empty() {
        return t;
    }
    let subst = |l: &Level| -> Level {
        let (constant, summands) = l.summands();
        let small = |n: u64| u32::try_from(n).expect("levels in terms are small");
        let mut out = Level::constant(small(constant));
        for &(p, n) in summands {
            let term = match given.get(p.0 as usize) {
                Some(g) => g
                    .plus(small(n))
                    .expect("a substituted level stays below the bound"),
                None => Level::param(p, small(n)),
            };
            out.raise_to(&term);
        }
        out
    };
    map_term(
        ts,
        st,
        t,
        Some(&mut super::termmap::NodeMemo::default()),
        &mut |ts, _, node| match ts.get(node) {
            Tm::Type(l) => {
                let lv = ts.get_level(l);
                let z = subst(&lv);
                (z != lv).then(|| ts.add(Tm::Type(ts.level(z))))
            }
            _ => None,
        },
        &mut |ts, args: LevelArgs| {
            let old: Vec<Level> = (0..args.len()).map(|i| ts.level_arg(args, i)).collect();
            let new: Vec<Level> = old.iter().map(&subst).collect();
            (new != old).then(|| {
                let ids: Vec<_> = new.into_iter().map(|l| ts.level(l)).collect();
                ts.level_args(&ids)
            })
        },
    )
}

/// `h` applied to `args` in order.
fn respine(ts: &Terms, h: TmId, args: &[TmId]) -> TmId {
    args.iter().fold(h, |f, &a| ts.add(Tm::App(f, a)))
}

/// An application's head and arguments, first argument first.
fn spine(ts: &Terms, t: TmId) -> (TmId, Vec<TmId>) {
    let mut h = t;
    let mut args = Vec::new();
    while let Tm::App(f, a) = ts.get(h) {
        args.push(a);
        h = f;
    }
    args.reverse();
    (h, args)
}
