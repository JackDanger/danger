// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scoped group as the core's tree ([`antt_tree::syntax`]).

use crate::ast::{self as a, Ast, BinderId, GlobalId, Head, TmRef};
use crate::hash::{Map, TextMap};
use crate::scope::{self as s, ClauseLhs, Scoped, ScopedKind, Toks};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind};
use antt_terms::StackBudget;
use antt_text::show;
use antt_tree::syntax::*;
use std::borrow::Cow;

/// From the tree's handles to what they were made of.
#[derive(Default)]
pub(crate) struct Back<'a> {
    /// by term: its arena's number and its node
    pub nodes: Vec<(u32, TmRef)>,
    /// by variable: its binder's token
    pub vars: Vec<TokIx>,
    /// the tokens of labels, and of `_` in patterns
    pub labels: Vec<TokIx>,
    /// by declaration
    pub decls: Vec<&'a Scoped>,
    /// by the number in [`Tm::Refused`]
    pub refused: Vec<&'a s::ScopeError>,
}

impl<'a> Back<'a> {
    /// The same of `copy`, which has the declarations of `group` in their places.
    pub(crate) fn of_the_copy(&self, group: &'a Scoped, copy: &'a Scoped) -> Back<'a> {
        let inner = |g: &'a Scoped| match &g.kind {
            ScopedKind::Mutual(members) => Vec::from_iter(members),
            ScopedKind::Function { clauses, .. } => {
                clauses.iter().flat_map(|c| &c.where_).collect()
            }
            _ => Vec::new(),
        };
        let (mut todo, mut decls) = (vec![(group, copy)], self.decls.clone());
        while let Some((one, other)) = todo.pop().filter(|_| !std::ptr::eq(group, copy)) {
            let its = decls.iter_mut().filter(|it| std::ptr::eq(**it, one));
            its.for_each(|it| *it = other);
            todo.extend(inner(one).into_iter().zip(inner(other)));
        }
        Back {
            nodes: self.nodes.clone(),
            vars: self.vars.clone(),
            decls,
            refused: self.refused.clone(),
            labels: self.labels.clone(),
        }
    }
}

#[derive(Debug)]
pub(crate) enum NoTree {
    TooDeep(Span),
    /// a name of the group where no member is meant
    NoMember(Span),
    Malformed(&'static str),
}

impl NoTree {
    /// As the refusal of the group whose name stands at `name`.
    pub(crate) fn refusal(self, name: Place) -> antt_tree::Finding {
        use antt_tree::finding::{Internal, KernelRejected, Limit, Stopped, Thing, Unsupported};
        match self {
            NoTree::TooDeep(at) => {
                let stopped = Stopped {
                    at: Some(place(at)),
                    ..Stopped::default()
                };
                let (met, stopped) = (Limit::Stack, Box::new(stopped));
                KernelRejected::ElaborationMetALimit { met, stopped }.at(name)
            }
            NoTree::NoMember(at) => {
                let member = Thing::Written(place(at));
                Unsupported::RefersToItsOwnDeclarationGroup { member }.at(place(at))
            }
            NoTree::Malformed(what) => {
                Internal::ElaborationStoppedOnAnInternalCheck { what, at: None }.at(name)
            }
        }
    }
}

type R<T> = Result<T, NoTree>;

/// The arena's own mark on a node that antt made for no text; the tree does not keep it.
pub(crate) const MADE: u8 = 128;

/// The constructor at `t` takes nothing of its blocks: it is written by its whole path, or built in a front end's group (`built`), be it by a plug-in in an author's
/// text. `marks`: the arena's, with [`MADE`].
pub(crate) fn is_apart_from_its_blocks((ast, marks): (&Ast, &[u8]), t: TmRef, built: bool) -> bool {
    let mark = Marks(marks.get(t.0 as usize).copied().unwrap_or(0));
    let by_a_plugin = mark.has(Marks::UNWRITTEN) && !mark.has(MADE | Marks::BROUGHT);
    let read = mark.has(Marks::GUEST | Marks::BROUGHT);
    built && (by_a_plugin || !read) || ast.is_meant_from_outside(t)
}

#[derive(Copy, Clone)]
enum Member {
    Decl(DeclId),
    Con(DeclId, u32),
}

/// So many names and variables are found by going through them.
const FEW: usize = 16;

struct Lowering<'a, 't> {
    tk: Toks<'a>,
    stack: StackBudget,
    tree: &'t mut Tree,
    back: Back<'a>,
    /// the names after the first [`FEW`]
    names: TextMap<Cow<'a, str>, Name>,
    /// in the order of the tokens
    members: Vec<(TokIx, Member)>,
    /// the slot at which each binder was bound last, if that is not among the first [`FEW`]
    bound: Map<BinderId, u32>,
    /// the variables in scope, by slot
    scope: Vec<(BinderId, Var)>,
    /// the applications whose arguments are still to come, the next last
    links: Vec<TmRef>,
    ast: &'a Ast,
    marks: Vec<u8>,
    /// by a front end: the constructors that it builds take nothing of the blocks
    built: bool,
    /// the next declaration to be completed
    next: usize,
}

/// Writes over `tree`, as far as it comes.
pub(crate) fn lower<'a>(
    tk: Toks<'a>,
    group: &'a Scoped,
    stack: StackBudget,
    tree: &mut Tree,
) -> (Back<'a>, R<()>) {
    let mut it = Lowering::new(tk, &group.ast, stack, tree);
    it.built = tk.tokens().minted;
    let done = it.group(group);
    (it.back, done)
}

/// `ty` as the type of the root, beneath the variables `around`, which are the tree's first; the first `slots` are the blocks'.
pub(crate) fn lower_a_type(
    (tk, ast, ty): (Toks<'_>, &Ast, TmRef),
    (around, slots): (&[BinderId], u32),
    (levels, bounds): (&[std::sync::Arc<str>], &antt_text::copy::LevelBounds),
    stack: StackBudget,
) -> R<Tree> {
    let mut tree = Tree::default();
    let mut it = Lowering::new(tk, ast, stack, &mut tree);
    it.enter(ast);
    let (name, at, origin) = (it.name("_"), Place::default(), Origin::Generated);
    for (&id, slot) in around.iter().zip(0..) {
        let instance = (ast.instances()).is_some_and(|it| it.binders.contains(&id));
        it.bound_as(
            id,
            VarInfo {
                name,
                at,
                slot,
                origin,
                instance,
            },
        );
    }
    it.instances()?;
    let label = |it: &mut Lowering<'_, '_>, l: &std::sync::Arc<str>| {
        let name = it.name(l.to_string());
        Ok(Label { name, at })
    };
    let root = Decl {
        name: Label { name, at },
        origin,
        kind: DeclKind::Function {
            ty: it.tm(ty)?,
            clauses: List::EMPTY,
        },
        private: true,
        sealing: Sealing::default(),
        levels: it.list(levels, label)?,
        bounds: it.list(bounds, |s, (p, l)| {
            Ok((p.0, s.level(&a::Level::of_the_kernels(l))?))
        })?,
        slots,
    };
    it.tree.add_decl(root);
    Ok(tree)
}

/// A list that is written while other lists are: its room is taken when its first item comes.
struct Growing<T> {
    most: usize,
    room: List<T>,
    len: usize,
}

impl<T: Listed + Copy> Growing<T> {
    fn of(most: usize) -> Growing<T> {
        let (room, len) = (List::EMPTY, 0);
        Growing { most, room, len }
    }

    fn push(&mut self, tree: &mut Tree, it: T) {
        match self.len {
            0 => self.room = tree.add_room(self.most, it),
            k => tree.set(self.room, k, it),
        }
        self.len += 1;
    }

    fn done(self) -> List<T> {
        self.room.take(self.len)
    }
}

pub(crate) fn place(at: Span) -> Place {
    Place {
        start: at.start,
        end: at.end,
    }
}

fn item(g: GlobalId) -> Item {
    Item(g.0)
}

impl<'a, 't> Lowering<'a, 't> {
    fn new(tk: Toks<'a>, ast: &'a Ast, stack: StackBudget, tree: &'t mut Tree) -> Self {
        tree.clear();
        Lowering {
            tk,
            stack,
            tree,
            back: Back {
                nodes: Vec::with_capacity(ast.len() + FEW),
                vars: Vec::with_capacity(FEW),
                ..Back::default()
            },
            names: TextMap::default(),
            members: Vec::new(),
            bound: Map::default(),
            scope: Vec::with_capacity(FEW),
            links: Vec::with_capacity(FEW),
            ast,
            marks: Vec::new(),
            built: false,
            next: 0,
        }
    }

    fn group(&mut self, group: &'a Scoped) -> R<()> {
        self.declare(group);
        let first = match &group.kind {
            ScopedKind::Mutual(members) => members.first().unwrap_or(group),
            _ => group,
        };
        self.enter(&first.ast);
        // (number 0: `Looks::refusal_for_a_form`)
        (self.back.refused).extend(first.ast.refused_for_a_form().map(|it| &it.0));
        let blocks = &first.modules[..first.modules.len() * usize::from(!first.sealing.bundle)];
        self.tree.blocks = self.list(blocks, |it, (id, params, levels)| {
            let (id, params, levels) = (id.0, it.binders(params)?, *levels);
            Ok(Block { id, params, levels })
        })?;
        self.instances()?;
        self.decl(group).map(drop)
    }

    fn instances(&mut self) -> R<()> {
        if let Some(all) = self.ast.instances() {
            self.tree.instances = Some(Instances {
                above_blocks: self.list(&all.above_blocks, Lowering::in_scope)?,
                here: self.in_scope(&all.here)?,
                public: all.public,
            });
        }
        Ok(())
    }

    fn list<'x, X, T: Listed + Copy>(
        &mut self,
        all: &'x [X],
        mut one: impl FnMut(&mut Self, &'x X) -> R<T>,
    ) -> R<List<T>> {
        let mut list = Growing::of(all.len());
        for x in all {
            let it = one(self, x)?;
            list.push(self.tree, it);
        }
        Ok(list.done())
    }

    /// Numbers the declarations in the order in which [`Self::decl`] comes to them.
    fn declare(&mut self, group: &'a Scoped) {
        let mut todo = vec![group];
        while let Some(g) = todo.pop() {
            let d = DeclId::new(self.back.decls.len());
            let first_name = |mut g: &Scoped| loop {
                g = match &g.kind {
                    ScopedKind::Function { name, .. } | ScopedKind::Ruleset { name, .. } => {
                        return Some(*name);
                    }
                    ScopedKind::Data(it) => return Some(it.name),
                    ScopedKind::Record(it) => return Some(it.name),
                    ScopedKind::Open { names, defines, .. } => {
                        return defines.or(names.first().map(|it| it.name));
                    }
                    ScopedKind::Mutual(members) => members.first()?,
                }
            };
            let name = first_name(g);
            let declares = match &g.kind {
                ScopedKind::Mutual(_) => false,
                ScopedKind::Open { defines, .. } => defines.is_some(),
                _ => true,
            };
            if let Some(name) = name.filter(|_| declares) {
                self.members.push((name, Member::Decl(d)));
            }
            if let ScopedKind::Data(data) = &g.kind {
                for (c, k) in data.cons.iter().flat_map(|c| &c.names).zip(0..) {
                    self.members.push((*c, Member::Con(d, k)));
                }
            }
            let label = match name {
                Some(name) => self.label(name),
                None => Label {
                    name: self.name("_"),
                    at: Place::default(),
                },
            };
            self.tree.add_decl(Decl {
                name: label,
                origin: name.map_or(Origin::Blank, |it| self.origin(it)),
                kind: DeclKind::Mutual(List::EMPTY),
                private: g.private,
                sealing: Sealing::default(),
                levels: List::EMPTY,
                bounds: List::EMPTY,
                slots: 0,
            });
            self.back.decls.push(g);
            todo.extend(g.below().rev());
        }
        self.members.sort_by_key(|it| it.0);
    }

    /// The first that the token declares.
    fn member(&self, t: TokIx) -> Option<Member> {
        let at = self.members.partition_point(|it| it.0 < t);
        (self.members.get(at)).and_then(|it| (it.0 == t).then_some(it.1))
    }

    fn enter(&mut self, ast: &'a Ast) -> (&'a Ast, Vec<u8>) {
        let marks = std::mem::replace(&mut self.marks, ast.marks(MADE));
        (std::mem::replace(&mut self.ast, ast), marks)
    }

    fn descend(&self, at: Span) -> R<()> {
        match self.stack.exhausted() {
            true => Err(NoTree::TooDeep(at)),
            false => Ok(()),
        }
    }

    fn name(&mut self, text: impl Into<Cow<'a, str>>) -> Name {
        let text = text.into();
        let mut first = (0..self.tree.names().min(FEW)).map(Name::new);
        match first.find(|it| self.tree.name(*it) == text) {
            Some(it) => it,
            None if self.tree.names() < FEW => self.tree.add_name(&text),
            None if let Some(it) = self.names.get(&*text) => *it,
            None => {
                let it = self.tree.add_name(&text);
                self.names.insert(text, it);
                it
            }
        }
    }

    fn label(&mut self, t: TokIx) -> Label {
        self.back.labels.push(t);
        Label {
            name: self.name(self.tk.text(t)),
            at: place(self.tk.span(t)),
        }
    }

    /// (antt's own token of a projection holds the dot)
    fn field(&mut self, t: TokIx) -> Label {
        self.back.labels.push(t);
        Label {
            name: self.name(self.tk.text(t).trim_start_matches('.')),
            at: place(self.tk.span(t)),
        }
    }

    /// A label, or in an update a path of them, each number in plain decimal.
    fn way(&mut self, t: TokIx) -> Label {
        if self.tk.tokens().kind(t) != TokKind::QName {
            return self.label(t);
        }
        self.back.labels.push(t);
        let one = |it: crate::token::Segment<'a>| match it.kind {
            TokKind::Numeral(k) => k.to_string().into(),
            _ => it.text,
        };
        let all = Vec::from_iter(crate::token::segments(self.tk.src(), self.tk.span(t)).map(one));
        Label {
            name: self.name(all.join(".")),
            at: place(self.tk.span(t)),
        }
    }

    fn labels(&mut self, all: &[TokIx], fields: bool) -> List<Label> {
        let mut list = Growing::of(all.len());
        for t in all {
            let it = if fields {
                self.field(*t)
            } else {
                self.label(*t)
            };
            list.push(self.tree, it);
        }
        list.done()
    }

    fn arg_label(&mut self, it: a::ArgLabel) -> ArgLabel {
        ArgLabel {
            label: self.label(it.tok),
            instance: it.instance,
        }
    }

    fn origin(&self, t: TokIx) -> Origin {
        let tokens = self.tk.tokens();
        match tokens.generated(t) {
            _ if t.is_inserted() => Origin::Inserted,
            _ if tokens.kind(t) == TokKind::Rw(Rw::Underscore) => Origin::Blank,
            Some((_, g)) if g.given => Origin::Given,
            Some(_) => Origin::Generated,
            None => Origin::Written,
        }
    }

    fn bind(&mut self, t: TokIx, instance: bool) -> Var {
        let (Label { name, at }, origin) = (self.label(t), self.origin(t));
        self.back.vars.push(t);
        let id = match origin {
            Origin::Blank => BinderId::NONE,
            _ => self.tk.binder_id(t),
        };
        let (slot, instance) = (
            self.scope.len() as u32,
            instance || origin == Origin::Inserted,
        );
        self.bound_as(
            id,
            VarInfo {
                name,
                at,
                slot,
                origin,
                instance,
            },
        )
    }

    fn bound_as(&mut self, id: BinderId, it: VarInfo) -> Var {
        let var = self.tree.add_var(it);
        if self.scope.len() >= FEW {
            self.bound.insert(id, self.scope.len() as u32);
        }
        self.scope.push((id, var));
        var
    }

    fn bound_since(&mut self, from: usize) -> List<Var> {
        self.tree.add_list(self.scope[from..].iter().map(|it| it.1))
    }

    fn var(&self, id: BinderId) -> R<Var> {
        let later = || self.scope.get(*self.bound.get(&id)? as usize);
        let found = (self.scope.iter().take(FEW).find(|it| it.0 == id)).or_else(later);
        let found = found.filter(|it| it.0 == id && id != BinderId::NONE);
        (found.map(|it| it.1)).ok_or(NoTree::Malformed(
            "the text names a variable that is not in scope",
        ))
    }

    fn items(&mut self, all: &[GlobalId]) -> List<Item> {
        self.tree.add_list(all.iter().map(|g| item(*g)))
    }

    fn named(&mut self, all: &[(Span, GlobalId)]) -> List<Named> {
        self.tree.add_list(all.iter().map(|(at, g)| Named {
            item: item(*g),
            at: place(*at),
        }))
    }

    fn in_scope(&mut self, it: &a::InScope) -> R<InScope> {
        // (a signature that stands alone has no `where` block)
        let gone = |t: &TmRef| matches!(self.ast.get(*t), a::Tm::Head(Head::Where(t)) if self.member(*t).is_none());
        let names = Vec::from_iter(it.names.iter().copied().filter(|t| !gone(t)));
        Ok(InScope {
            names: self.tms(&names)?,
            not_admitted: self.tms(&it.not_admitted)?,
        })
    }

    fn steps(&mut self, all: &[show::Step], (of, at): (TmRef, Span)) -> R<List<Step>> {
        let mut out = Vec::with_capacity(all.len());
        for step in all {
            out.push(match step {
                show::Step::Levels(levels) => {
                    let mut these = Vec::with_capacity(levels.len());
                    for l in levels {
                        let l = l.as_ref().map(a::Level::of_the_kernels);
                        these.push(l.map(|l| self.level(&l)).transpose()?);
                    }
                    Step::Levels(self.tree.add_list(these))
                }
                show::Step::Terms(row) => Step::Terms(Item(*row)),
                show::Step::Let(x, row) => {
                    let x = Tm::Var(self.var(BinderId::unpacked(*x))?);
                    Step::Let(self.add(x, of, at, 0), Item(*row))
                }
                show::Step::Same => Step::Same,
            });
        }
        Ok(self.tree.add_list(out))
    }

    fn passes(&mut self, it: &a::Passes, of: (TmRef, Span)) -> R<Passes> {
        if it.is_empty() {
            return Ok(Passes::default());
        }
        let steps = self.steps(it.steps(), of)?;
        let fewest = match std::ptr::eq(it.steps(), it.fewest()) {
            true => steps,
            false => self.steps(it.fewest(), of)?,
        };
        Ok(Passes { steps, fewest })
    }

    fn level(&mut self, l: &a::Level) -> R<LevelId> {
        self.descend(Span::default())?;
        let l = match l {
            a::Level::Num(n) => Level::Num(*n),
            a::Level::Param(k) => Level::Param(*k),
            a::Level::Plus(l, n) => Level::Plus(self.level(l)?, *n),
            a::Level::Max(l, r) => Level::Max(self.level(l)?, self.level(r)?),
            a::Level::Blank => Level::Blank,
        };
        Ok(self.tree.add_level(l))
    }

    fn dim(&self, r: a::Dim) -> R<Dim> {
        Ok(match r {
            a::Dim::Zero => Dim::Zero,
            a::Dim::One => Dim::One,
            a::Dim::Var(i) => Dim::Var(self.var(i)?),
        })
    }

    fn cof(&mut self, c: &a::Cof, at: Span) -> R<CofId> {
        self.descend(at)?;
        let c = match c {
            a::Cof::Eq(r, s) => Cof::Eq(self.dim(*r)?, self.dim(*s)?),
            a::Cof::And(x, y) => Cof::And(self.cof(x, at)?, self.cof(y, at)?),
            a::Cof::Or(x, y) => Cof::Or(self.cof(x, at)?, self.cof(y, at)?),
            a::Cof::Forall(i, x) => {
                let i = self.bind(*i, false);
                let x = self.cof(x, at)?;
                self.scope.pop();
                Cof::Forall(i, x)
            }
            a::Cof::Var(x) => Cof::Var(self.var(*x)?),
        };
        Ok(self.tree.add_cof(c))
    }

    fn faces(&mut self, all: &[a::Face]) -> R<List<Face>> {
        self.list(all, |s, it| {
            Ok(Face {
                cof: s.cof(&it.cof, it.cof_span)?,
                at: place(it.cof_span),
                body: s.tm(it.body)?,
            })
        })
    }

    fn line(&mut self, dim: TokIx, body: TmRef) -> R<(Var, TmId)> {
        let dim = self.bind(dim, false);
        let body = self.tm(body)?;
        self.scope.pop();
        Ok((dim, body))
    }

    fn tubes(&mut self, all: &[a::Tube]) -> R<List<Tube>> {
        self.list(all, |s, it| {
            let (cof, at) = (s.cof(&it.cof, it.cof_span)?, place(it.cof_span));
            let (dim, body) = s.line(it.dim, it.body)?;
            Ok(Tube { cof, at, dim, body })
        })
    }

    /// The variables stay in scope.
    fn binders(&mut self, all: &[a::Binder]) -> R<List<Binder>> {
        let mut out = Growing::of(all.len());
        let one_type = |x: &a::Binder, y: &a::Binder| {
            y.repeats && x.ty == y.ty && x.kind == y.kind && x.name.is_some() && y.name.is_some()
        };
        for group in all.chunk_by(one_type) {
            let kind = match group[0].kind {
                a::BinderKind::Explicit => BinderKind::Explicit,
                a::BinderKind::Implicit => BinderKind::Implicit,
                a::BinderKind::Instance => BinderKind::Instance,
                a::BinderKind::Cof => BinderKind::Cof,
            };
            let (ty, from) = (self.tm(group[0].ty)?, self.scope.len());
            for x in group.iter().filter_map(|b| b.name) {
                self.bind(x, kind == BinderKind::Instance);
            }
            let vars = self.bound_since(from);
            out.push(self.tree, Binder { kind, vars, ty });
        }
        Ok(out.done())
    }

    /// The variables stay in scope.
    fn fields(
        &mut self,
        all: impl ExactSizeIterator<Item = (TokIx, TokIx, TmRef)>,
    ) -> R<List<Field>> {
        let mut out = Growing::of(all.len());
        for (label, x, ty) in all {
            let (label, ty) = (self.label(label), self.tm(ty)?);
            let var = self.bind(x, false);
            out.push(self.tree, Field { label, var, ty });
        }
        Ok(out.done())
    }

    fn parts(&mut self, labels: Option<&a::Labels>, parts: Vec<PatId>, at: Option<Span>) -> PatId {
        let around = |all: &[PatId]| Place {
            start: all.first().map_or(0, |p| self.tree.pat_at(*p).start),
            end: all.last().map_or(0, |p| self.tree.pat_at(*p).end),
        };
        let at = at.map_or_else(|| around(&parts), place);
        let pat = match labels {
            None => Pat::Tuple(self.tree.add_list(parts)),
            Some(labels) => {
                let all: Vec<_> = labels.iter().map(|t| self.label(*t)).zip(parts).collect();
                Pat::Record {
                    parts: self.tree.add_list(all),
                    rest: labels.rest,
                }
            }
        };
        self.tree.add_pat(pat, at)
    }

    fn var_pat(&mut self, x: TokIx, instance: bool) -> PatId {
        let var = self.bind(x, instance);
        self.tree.add_pat(Pat::Var(var), self.tree[var].at)
    }

    fn tuple_pats(&mut self, labels: Option<&a::Labels>, all: &[a::TuplePat]) -> R<PatId> {
        self.descend(Span::default())?;
        let mut parts = Vec::with_capacity(all.len());
        for p in all {
            parts.push(match p {
                a::TuplePat::Name(x) => self.var_pat(*x, false),
                a::TuplePat::Anon(t) => {
                    self.back.labels.push(*t);
                    self.tree.add_pat(Pat::Blank, place(self.tk.span(*t)))
                }
                a::TuplePat::Tuple(ps) => self.tuple_pats(None, ps)?,
                a::TuplePat::Record(labels, ps) => self.tuple_pats(Some(labels), ps)?,
            });
        }
        Ok(self.parts(labels, parts, None))
    }

    fn pat(&mut self, p: &a::Pat, instance: bool) -> R<PatId> {
        self.descend(Span::default())?;
        Ok(match p {
            a::Pat::Var(x) => self.var_pat(*x, instance),
            a::Pat::Anon(t) => {
                self.back.labels.push(*t);
                self.tree.add_pat(Pat::Blank, place(self.tk.span(*t)))
            }
            a::Pat::Hyp(x, h) => {
                let at = place(self.tk.span(*x).join(self.tk.span(*h)));
                let pat = Pat::Hyp(self.bind(*x, false), self.bind(*h, false));
                self.tree.add_pat(pat, at)
            }
            a::Pat::Tuple(ps) => {
                let parts: R<Vec<_>> = ps.iter().map(|p| self.pat(p, false)).collect();
                self.parts(None, parts?, None)
            }
            a::Pat::Record(at, labels, ps) => {
                let parts: R<Vec<_>> = ps.iter().map(|p| self.pat(p, false)).collect();
                self.parts(Some(labels), parts?, Some(*at))
            }
            a::Pat::Con { con, span, pats } => self.con_pat(con, *span, pats)?,
        })
    }

    fn con_pat(&mut self, con: &a::PatHead, at: Span, pats: &[a::ArgPat]) -> R<PatId> {
        let head = match con {
            a::PatHead::Con(all) => PatHead::Con(self.items(all)),
            a::PatHead::Def(g) => PatHead::Def(item(*g)),
            a::PatHead::Sibling(c) => match self.member(*c) {
                Some(Member::Con(d, k)) => PatHead::Own(d, k),
                _ => return Err(NoTree::NoMember(self.tk.span(*c))),
            },
            a::PatHead::As(..) | a::PatHead::Rest => {
                return Err(NoTree::Malformed(
                    "a pattern has a head that no pattern may have",
                ));
            }
        };
        let pat = Pat::Con(head, self.arg_pats(pats)?);
        Ok(self.tree.add_pat(pat, place(at)))
    }

    fn arg_pats(&mut self, all: &[a::ArgPat]) -> R<List<ArgPat>> {
        let (written, passed) = a::ArgPat::written_and_passed_over(all);
        let mut out = Growing::of(all.len());
        for k in 0..=written.len() {
            for it in passed {
                let a::ArgPat::Named(label, a::Pat::Var(x)) = it else {
                    return Err(NoTree::Malformed(
                        "a pattern's unwritten instance field has no number",
                    ));
                };
                let tokens = self.tk.tokens();
                let (of, before) = (tokens.field_of(label.tok), tokens.written_before(label.tok));
                let Some(((con, field), before)) = of.zip(before) else {
                    return Err(NoTree::Malformed(
                        "a pattern's unwritten instance field has no number",
                    ));
                };
                if before.min(written.len()) == k {
                    let (con, field, var) = (Item(con), field as u32, self.bind(*x, true));
                    out.push(self.tree, ArgPat::PassedOver { con, field, var });
                }
            }
            let it = match written.get(k) {
                Some(a::ArgPat::Explicit(p)) => ArgPat::Explicit(self.pat(p, false)?),
                Some(a::ArgPat::Named(x, p)) => {
                    ArgPat::Named(self.arg_label(*x), self.pat(p, x.instance)?)
                }
                None => break,
            };
            out.push(self.tree, it);
        }
        Ok(out.done())
    }

    fn mark(&self, t: TmRef) -> u8 {
        self.marks.get(t.0 as usize).copied().unwrap_or(0)
    }

    fn add(&mut self, tm: Tm, of: TmRef, at: Span, more: u8) -> TmId {
        self.back.nodes.push((self.ast.tree(), of));
        let marks = Marks(self.mark(of) & !MADE | more);
        self.tree.add_tm(tm, place(at), marks)
    }

    fn tms(&mut self, all: &[TmRef]) -> R<List<TmId>> {
        self.list(all, |s, t| s.tm(*t))
    }

    fn arguments_of_a_call(&mut self, all: &[TmRef]) -> R<List<TmId>> {
        let args = self.tms(all)?;
        #[cfg(antt_second_reading)]
        if let Some(&first) = self.tree[args].first()
            && let Tm::Tuple(list) = self.tree[first]
        {
            use crate::second_reading::{Flip, turned};
            for (k, it) in turned(Flip::Lists, self.tree[list].to_vec())
                .into_iter()
                .enumerate()
            {
                self.tree.set(list, k, it);
            }
        }
        Ok(args)
    }

    fn these<const N: usize>(&mut self, all: &[TmRef; N]) -> R<[TmId; N]> {
        let all: R<Vec<_>> = all.iter().map(|t| self.tm(*t)).collect();
        Ok(all?.try_into().expect("as many"))
    }

    fn perhaps(&mut self, t: Option<TmRef>) -> R<Option<TmId>> {
        t.map(|t| self.tm(t)).transpose()
    }

    fn labeled(&mut self, all: &[(TokIx, TmRef)]) -> R<List<(Label, TmId)>> {
        self.list(all, |s, (f, t)| Ok((s.way(*f), s.tm(*t)?)))
    }

    fn head(&mut self, h: &'a Head, of: TmRef, at: Span) -> R<TmId> {
        let mut more = 0;
        let tm = match h {
            Head::Local(x) => Tm::Var(self.var(*x)?),
            Head::Global(g, passes) => Tm::Global(item(*g), self.passes(passes, (of, at))?),
            Head::FromOutside(g) => Tm::FromOutside(item(*g)),
            Head::Con(all) => {
                if is_apart_from_its_blocks((self.ast, &self.marks), of, self.built) {
                    more = Marks::WHOLE_PATH;
                }
                Tm::Con(self.items(all))
            }
            Head::Sibling(t) | Head::Where(t) => match (self.member(*t), h) {
                (Some(Member::Decl(d)), Head::Where(_)) => Tm::Where(d),
                (Some(Member::Decl(d)), _) => Tm::Sibling(d),
                (Some(Member::Con(d, k)), Head::Sibling(_)) => Tm::OwnCon(d, k),
                _ => return Err(NoTree::NoMember(self.tk.span(*t))),
            },
            Head::Hole { name, contents } => Tm::Hole {
                name: name.map(|t| self.label(t).name),
                contents: self.perhaps(*contents)?,
            },
            Head::Placeholder => {
                let src = self.tk.src();
                if at.holds_in(src) && crate::token::is_a_printed_blank(at.text(src)) {
                    more = Marks::PRINTED;
                }
                Tm::Blank
            }
            Head::Derived(it) => Tm::Derived {
                sort: item(it.sort),
                which: match it.which {
                    a::Derived::NoConfusion => Derived::NoConfusion,
                    a::Derived::NoConfusionFn => Derived::NoConfusionFn,
                    a::Derived::Diag => Derived::Diag,
                    a::Derived::BelowTy => Derived::BelowTy,
                    a::Derived::Below => Derived::Below,
                    a::Derived::RecBelow => Derived::RecBelow,
                    a::Derived::IsSet => Derived::IsSet,
                    a::Derived::Discrete => Derived::Discrete,
                    a::Derived::Ap(c) => Derived::Ap(item(c)),
                    a::Derived::Tail(c, d) => Derived::Tail(item(c), d),
                },
                from_outside: it.from_outside,
                passes: self.passes(&it.passes, (of, at))?,
            },
            Head::ProjOf { of, field } => {
                more = Marks::OPENED;
                Tm::Proj(self.tm(*of)?, self.field(*field))
            }
            Head::Opened { .. } => {
                return Err(NoTree::Malformed(
                    "a name that an `open` line brought was not resolved",
                ));
            }
        };
        Ok(self.add(tm, of, at, more))
    }

    fn application(&mut self, t: TmRef) -> R<TmId> {
        let (ast, below, mut under) = (self.ast, self.links.len(), t);
        while let a::Tm::App(f, _) = ast.get(under) {
            self.links.push(under);
            under = *f;
        }
        let links = self.links.len() - below;
        let (whole, mut operands) = (ast.span(under), &[][..]);
        let head = match ast.get(under) {
            a::Tm::OpApp { op, parts, args } => {
                let op = self.head(op, under, parts.first().copied().unwrap_or(whole))?;
                if args.contains(&None) {
                    let section = Tm::Section(op, self.list(args, |s, x| s.perhaps(*x))?);
                    self.add(section, under, whole, Marks::OPERATOR)
                } else {
                    operands = args;
                    op
                }
            }
            _ => self.tm(under)?,
        };
        let (all, upto) = (operands.len() + links, place(whole));
        if all == 0 {
            return Ok(head);
        }
        let kind = ArgKind::Levels(List::EMPTY);
        let args = self.tree.add_room(all, Arg { kind, upto });
        for (k, x) in operands.iter().flatten().enumerate() {
            let kind = ArgKind::Explicit(self.tm(*x)?);
            self.tree.set(args, k, Arg { kind, upto });
        }
        for k in operands.len()..all {
            let link = self.links.pop().expect("counted above");
            let a::Tm::App(_, arg) = ast.get(link) else {
                unreachable!("a link")
            };
            let kind = match arg {
                a::Arg::Explicit(x) => ArgKind::Explicit(self.tm(*x)?),
                a::Arg::Named(label, x) => ArgKind::Named(self.arg_label(*label), self.tm(*x)?),
                a::Arg::Levels(all) => ArgKind::Levels(self.list(all, Self::level)?),
            };
            let upto = place(ast.span(link));
            self.tree.set(args, k, Arg { kind, upto });
        }
        let operator = Marks::OPERATOR * u8::from(!operands.is_empty());
        Ok(self.add(Tm::App(head, args), t, ast.span(t), operator))
    }

    /// The binders and the body of `t`, if it is the rest of a λ.
    fn rest_of_a_lambda(&self, t: TmRef) -> Option<(&'a [a::LamBinder], TmRef)> {
        match self.ast.get(t) {
            a::Tm::Lam(more, under) if self.mark(t) & MADE != 0 => Some((more, *under)),
            _ => None,
        }
    }

    fn lambda(&mut self, mut binders: &'a [a::LamBinder], mut body: TmRef) -> R<Tm> {
        let rest = std::iter::successors(Some((binders, body)), |it| self.rest_of_a_lambda(it.1));
        let mut out = Growing::of(rest.map(|it| it.0.len()).sum());
        loop {
            let one_type = |x: &a::LamBinder, y: &a::LamBinder| match (x, y) {
                (
                    a::LamBinder::Typed { ty, .. },
                    a::LamBinder::Typed {
                        ty: its, repeats, ..
                    },
                ) => *repeats && ty == its,
                _ => false,
            };
            for group in binders.chunk_by(one_type) {
                let it = match &group[0] {
                    a::LamBinder::Name(x) | a::LamBinder::Anon(x) => {
                        LamBinder::Var(self.bind(*x, false))
                    }
                    a::LamBinder::Implicit { field, name } => LamBinder::Implicit(
                        self.arg_label(*field),
                        self.bind(*name, field.instance),
                    ),
                    a::LamBinder::Typed { ty, .. } => {
                        let (ty, from) = (self.tm(*ty)?, self.scope.len());
                        for x in group.iter().filter_map(a::LamBinder::bound) {
                            self.bind(x, false);
                        }
                        LamBinder::Typed(self.bound_since(from), ty)
                    }
                    a::LamBinder::Tuple(ps) => LamBinder::Pattern(self.tuple_pats(None, ps)?, None),
                    a::LamBinder::Record(labels, ps) => {
                        LamBinder::Pattern(self.tuple_pats(Some(labels), ps)?, None)
                    }
                    a::LamBinder::Annotated { labels, parts, ty } => {
                        let ty = self.tm(*ty)?;
                        LamBinder::Pattern(self.tuple_pats(labels.as_ref(), parts)?, Some(ty))
                    }
                };
                out.push(self.tree, it);
            }
            match self.rest_of_a_lambda(body) {
                Some(rest) => (binders, body) = rest,
                None => return Ok(Tm::Lam(out.done(), self.tm(body)?)),
            }
        }
    }

    fn tm(&mut self, t: TmRef) -> R<TmId> {
        let (at, slots) = (self.ast.span(t), self.scope.len());
        self.descend(at)?;
        let mut more = 0;
        let tm = match self.ast.get(t) {
            a::Tm::Head(h) => return self.head(h, t, at),
            a::Tm::App(..) | a::Tm::OpApp { .. } => return self.application(t),
            a::Tm::Refused(why) => {
                self.back.refused.push(why);
                Tm::Refused(self.back.refused.len() as u32 - 1)
            }
            a::Tm::Proj(of, f) => {
                more = Marks::OPENED * u8::from(self.mark(*of) & MADE != 0);
                Tm::Proj(self.tm(*of)?, self.field(*f))
            }
            a::Tm::ProjN(of, k, label) => {
                let label = label.0.map_or(at, |t| self.tk.span(t));
                Tm::ProjN(self.tm(*of)?, *k, place(label))
            }
            a::Tm::Lam(binders, body) => self.lambda(binders, *body)?,
            a::Tm::Pi(binders, cod) => Tm::Pi(self.binders(binders)?, self.tm(*cod)?),
            a::Tm::Ext(dims, family, faces) => {
                dims.iter().for_each(|i| _ = self.bind(*i, false));
                let dims = self.bound_since(slots);
                Tm::Ext(dims, self.tm(*family)?, self.faces(faces)?)
            }
            a::Tm::Sub(ty, faces) => Tm::Sub(self.tm(*ty)?, self.faces(faces)?),
            a::Tm::Times(all) => Tm::Times(self.binders(all)?),
            a::Tm::RecTy(all, labels) => {
                let one =
                    |(b, label): (&a::Binder, &TokIx)| (*label, b.name.unwrap_or(*label), b.ty);
                Tm::RecTy(self.fields(all.iter().zip(labels).map(one))?)
            }
            a::Tm::Tuple(all) => Tm::Tuple(self.tms(all)?),
            a::Tm::RecordLit(all) => Tm::RecordLit(self.labeled(all)?),
            a::Tm::RecordUpdate(of, all) => Tm::RecordUpdate(self.tm(*of)?, self.labeled(all)?),
            a::Tm::Let { pat, ty, val, body } => {
                let (ty, val) = (self.perhaps(*ty)?, self.tm(*val)?);
                let pat = match pat {
                    a::LetPat::Name(x) => self.var_pat(*x, false),
                    a::LetPat::Instance(x) => self.var_pat(*x, true),
                    a::LetPat::Arguments(x) => {
                        more = Marks::ARGUMENTS;
                        self.var_pat(*x, false)
                    }
                    a::LetPat::Tuple(ps) => self.tuple_pats(None, ps)?,
                    a::LetPat::Record(labels, ps) => self.tuple_pats(Some(labels), ps)?,
                };
                let body = self.tm(*body)?;
                Tm::Let { pat, ty, val, body }
            }
            a::Tm::Unfold(names, body) => Tm::Unfold(self.named(names), self.tm(*body)?),
            a::Tm::Type(l) => Tm::Type(self.level(l)?),
            a::Tm::I => Tm::I,
            a::Tm::F => Tm::F,
            a::Tm::Prf(c) => Tm::Prf(self.cof(c, at)?),
            a::Tm::Dim(a::Dim::Var(i)) => {
                more = Marks::DIMENSION;
                Tm::Var(self.var(*i)?)
            }
            a::Tm::Dim(end) => Tm::End(*end == a::Dim::One),
            a::Tm::Numeral(digits) => Tm::Numeral(self.name(&**digits)),
            a::Tm::Text(text) => Tm::Text(self.name(&**text)),
            a::Tm::Cof(c) => Tm::Cof(self.cof(c, at)?),
            a::Tm::Sys(faces) => Tm::Sys(self.faces(faces)?),
            a::Tm::Coe {
                kind,
                r,
                s,
                dim,
                line,
                body,
            } => {
                let (r, s, (dim, line)) = (self.tm(*r)?, self.tm(*s)?, self.line(*dim, *line)?);
                Tm::Coe {
                    kind: match kind {
                        a::Coercion::Coe => Coercion::Coe,
                        a::Coercion::Formal => Coercion::Formal,
                        a::Coercion::Total => Coercion::Total,
                    },
                    r,
                    s,
                    dim,
                    line,
                    body: self.tm(*body)?,
                }
            }
            a::Tm::Hcom { r, s, cap, tubes } => Tm::Hcom {
                r: self.tm(*r)?,
                s: self.tm(*s)?,
                cap: self.tm(*cap)?,
                tubes: self.tubes(tubes)?,
            },
            a::Tm::Com {
                r,
                s,
                dim,
                line,
                cap,
                tubes,
            } => {
                let (r, s, (dim, line)) = (self.tm(*r)?, self.tm(*s)?, self.line(*dim, *line)?);
                Tm::Com {
                    r,
                    s,
                    dim,
                    line,
                    cap: self.tm(*cap)?,
                    tubes: self.tubes(tubes)?,
                }
            }
            a::Tm::V(all) => Tm::V(self.these(all)?),
            a::Tm::Vin(all) => Tm::Vin(self.these(all)?),
            a::Tm::Vproj(all) => Tm::Vproj(self.these(all)?),
            a::Tm::InS(it) => Tm::InS(self.tm(*it)?),
            a::Tm::OutS(it) => Tm::OutS(self.tm(*it)?),
            a::Tm::Tactic {
                tactic,
                shape,
                name_at,
                args,
                options,
                own,
            } => {
                let call = Call {
                    tactic: item(*tactic),
                    shape: *shape,
                    name_at: place(*name_at),
                    args: self.arguments_of_a_call(args)?,
                    options: self.tree.add_list(options.iter().copied()),
                    own: self.perhaps(*own)?,
                    slots: slots as u32,
                };
                Tm::Call(self.tree.add_call(call))
            }
            a::Tm::Back(it) => Tm::Back(self.tm(*it)?),
            a::Tm::Brought { by, members } => Tm::Brought(self.tm(*by)?, self.tms(members)?),
            a::Tm::Elim {
                scrut,
                motives,
                cases,
            } => {
                let (subject, motives) = (self.perhaps(*scrut)?, self.tms(motives)?);
                let cases = self.list(cases, |s, case| {
                    let pat = match (&case.con, &case.pats[..]) {
                        (a::PatHead::Rest, [a::ArgPat::Explicit(p)]) => s.pat(p, false)?,
                        (con, pats) => s.con_pat(con, case.con_span, pats)?,
                    };
                    let body = s.tm(case.body)?;
                    s.scope.truncate(slots);
                    Ok(Case { pat, body })
                })?;
                Tm::Elim {
                    subject,
                    motives,
                    cases,
                }
            }
            a::Tm::PatVar(_)
            | a::Tm::PatAnon(_)
            | a::Tm::PatHyp(..)
            | a::Tm::PatTuple(_)
            | a::Tm::PatNest(_) => {
                return Err(NoTree::Malformed("a pattern stands where a term is read"));
            }
        };
        self.scope.truncate(slots);
        Ok(self.add(tm, t, at, more))
    }

    fn opened(&mut self, all: &[s::OpenedName]) -> List<Opened> {
        let one = |it: &s::OpenedName| Opened {
            under: self.labels(&it.under, true),
            field: self.field(it.field),
            name: self.label(it.name),
            ahead: (it.ahead).map(|(row, its)| (row.map(item), its.map(super::rows::fixity))),
        };
        let all: Vec<_> = all.iter().map(one).collect();
        self.tree.add_list(all)
    }

    fn decls(&mut self, all: &'a [Scoped]) -> R<List<DeclId>> {
        self.list(all, Self::decl)
    }

    fn clause(&mut self, c: &'a s::Clause) -> R<Clause> {
        let slots = self.scope.len();
        let pats = match &c.lhs {
            ClauseLhs::Alias => None,
            ClauseLhs::Patterns { pats, .. } => Some(self.arg_pats(pats)?),
        };
        let (wheres, body) = (self.decls(&c.where_)?, self.tm(c.body)?);
        self.scope.truncate(slots);
        Ok(Clause {
            at: place(c.span),
            pats,
            wheres,
            body,
        })
    }

    fn decl(&mut self, g: &'a Scoped) -> R<DeclId> {
        self.descend(Span::default())?;
        let (d, slots) = (DeclId::new(self.next), self.scope.len());
        assert!(std::ptr::eq(self.back.decls[self.next], g));
        self.next += 1;
        let around = (!std::ptr::eq(self.ast, &g.ast)).then(|| self.enter(&g.ast));
        let kind = match &g.kind {
            ScopedKind::Function { ty, clauses, .. } => {
                let ty = self.tm(*ty)?;
                let clauses = self.list(clauses, Self::clause)?;
                DeclKind::Function { ty, clauses }
            }
            ScopedKind::Data(it) => {
                let (params, ty) = (self.binders(&it.params)?, self.tm(it.ty)?);
                let mut cons = Vec::with_capacity(it.cons.len());
                for c in &it.cons {
                    let ty = self.tm(c.ty)?;
                    cons.extend(c.names.iter().map(|name| Con {
                        name: self.label(*name),
                        ty,
                    }));
                }
                let cons = self.tree.add_list(cons);
                DeclKind::Data { params, ty, cons }
            }
            ScopedKind::Record(it) => {
                let (params, ty) = (self.binders(&it.params)?, self.tm(it.ty)?);
                let each = it.fields.iter().zip(&it.field_binders);
                let fields = self.fields(each.map(|((label, ty), x)| (*label, *x, *ty)))?;
                let line = |(public, line): (&bool, &Option<s::FieldLine>)| FieldLine {
                    public: *public,
                    opened: line.as_ref().map(|it| (it.public, self.opened(&it.names))),
                    star: (line.as_ref().and_then(|it| it.ahead))
                        .map(|(at, row)| (place(at), row.map(item))),
                };
                let lines: Vec<_> = it
                    .field_public
                    .iter()
                    .zip(&it.field_opened)
                    .map(line)
                    .collect();
                DeclKind::Record {
                    params,
                    ty,
                    fields,
                    lines: self.tree.add_list(lines),
                }
            }
            ScopedKind::Mutual(members) => DeclKind::Mutual(self.decls(members)?),
            ScopedKind::Open {
                record,
                openee,
                names,
                defines,
            } => DeclKind::Open {
                record: record.map(item),
                value: self.tm(*openee)?,
                names: self.opened(names),
                defines: defines.is_some(),
            },
            ScopedKind::Ruleset { list, .. } => DeclKind::Ruleset(self.tm(*list)?),
        };
        self.scope.truncate(slots);
        let sealing = Sealing {
            opaque: g.sealing.opaque,
            unfoldable: g.sealing.unfoldable,
            unfolding: self.named(&g.sealing.unfolding),
            axiom: g.sealing.axiom,
            pattern: g.sealing.pattern,
            instance: g.sealing.instance,
            bundle: g.sealing.bundle,
            derives_nothing: g.ast.derives_nothing(),
        };
        let levels = self.labels(&g.levels, false);
        let bounds = self.list(g.ast.level_bounds(), |s, (k, l)| Ok((*k, s.level(l)?)))?;
        let it = self.tree.decl_mut(d);
        (it.kind, it.sealing, it.levels, it.bounds) = (kind, sealing, levels, bounds);
        it.slots = slots as u32;
        if let Some((ast, marks)) = around {
            (self.ast, self.marks) = (ast, marks);
        }
        Ok(d)
    }
}
