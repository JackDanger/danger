// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The grammar of a `use` line's tree (docs/packaging.md §1.1). The parser reads a tree by it, and so does the lexer, which has to know
//! what syntax a file's header brings before it can read on (`token::header`).

use super::{PResult, Parser};
use crate::cst::{UseIx, UseTree};
use crate::matter::parse::{Finding, Wanted};
use crate::token::{Rw, TokIx, TokKind};

/// What the next token may be, for a lexer that has yet to read it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Next {
    Name,
    /// a name, dotted or not
    Path,
    /// a name, or a word and a pair, `quote {◌}`, which is one token
    NameOfASyntax,
    /// `as` or a sign of the tree's
    Sign,
    /// that, or the first token behind the tree, which is read with the imported syntax in force
    Anything,
    /// [`Next::Sign`] if the line goes on, else [`Next::Anything`]
    BehindThePath,
}

/// What ends the arguments of a module.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Until {
    /// the bracket that closes this one
    Closer(TokIx),
    /// the `use` of a `from` line
    Use,
    /// `as`, or the end of the line
    NoneFollows,
}

/// What [`read`] gives: the fields of [`crate::cst::UseDecl`] by these names.
pub(crate) struct Read {
    pub(crate) tree: UseTree,
    pub(crate) below: Vec<UseTree>,
    pub(crate) from: Option<TokIx>,
}

/// Where the tokens of a tree come from.
pub(crate) trait Source {
    type Stop;
    /// The kind of the next token.
    fn next(&mut self, may_be: Next) -> TokKind;
    /// Takes the token that [`Source::next`] has shown.
    fn take(&mut self) -> TokIx;
    fn written(&self, t: TokIx) -> &str;
    /// The place of the next token.
    fn ahead(&self) -> TokIx;
    /// Whether the line has a further token, which is not read for the answer.
    fn goes_on(&mut self) -> bool;
    /// Whether an argument follows a path that has no parenthesis before it. A host's tree has none.
    fn at_an_argument(&mut self) -> bool;
    /// The refusal of the token `at`, the last that was taken or the next.
    fn misplaced(&mut self, at: TokIx, finding: fn() -> Finding) -> Self::Stop;
    fn name(&mut self, what: Wanted, form: Next) -> Result<TokIx, Self::Stop>;
    /// The dot and the brace behind `path`, if a group opens there.
    fn group(&mut self, path: TokIx, next: Next) -> Result<Option<(TokIx, TokIx)>, Self::Stop>;
    fn close(&mut self, open: TokIx) -> Result<TokIx, Self::Stop>;
    /// The arguments behind the path, and the bracket that closes them, if one does. Gives the last token that it took.
    fn arguments(&mut self, until: Until) -> Result<TokIx, Self::Stop>;
    /// A leaf that brings syntax has ended. `groups`: the paths of the groups around it, outermost first.
    fn syntax(
        &mut self,
        groups: impl Iterator<Item = TokIx>,
        name: TokIx,
        alias: Option<TokIx>,
    ) -> Result<(), Self::Stop>;
}

/// A group whose closing brace is still to come.
struct Open {
    path: TokIx,
    dot: TokIx,
    open: TokIx,
    items: Vec<UseIx>,
}

/// `a.b.c [as d]`, `a.b.{tree, …}` or, in a group, `syntax ⟦◌⟧ [as ⟪◌⟫]`; and the trees inside its groups ([`crate::cst::UseDecl::below`]). The first path may be applied, `(a.b {ℓ} t)` or `(a.b ..)`,
/// with no parentheses if no group follows. `from`: that word has been taken, and the rest of its line is read ([`behind_from`]).
/// (A loop: groups nest as deep as the text likes, and a host calls `use_tree_end` with no stack budget.)
// TODO: delete groups, `a.b.*` and the parentheses, once texts and hosts write `from … use`
pub(crate) fn read<S: Source>(s: &mut S, from: bool) -> Result<Read, S::Stop> {
    if from {
        return behind_from(s);
    }
    let (mut around, mut below): (Vec<Open>, _) = (Vec::new(), Vec::new());
    loop {
        let mut whole = None;
        if around.is_empty() || s.next(Next::Path) != TokKind::RBrace {
            let applied = around.is_empty() && s.next(Next::Path) == TokKind::LParen;
            let open = applied.then(|| s.take());
            let first = s.name(Wanted::APath, Next::Path)?;
            let close = (open.map(|open| s.arguments(Until::Closer(open)))).transpose()?;
            let (syntax, path, form) = perhaps_marked(s, first, !around.is_empty());
            let marked = syntax.is_some();
            let next = match around.is_empty() {
                true => Next::BehindThePath,
                false => Next::Sign,
            };
            if !marked && let Some((dot, open)) = s.group(close.unwrap_or(path), next)? {
                let items = Vec::new();
                around.push(Open {
                    path,
                    dot,
                    open,
                    items,
                });
                continue;
            }
            if around.is_empty() && !applied && s.at_an_argument() {
                s.arguments(Until::NoneFollows)?;
            }
            let alias = match s.next(next) {
                TokKind::Rw(Rw::As) => Some((s.take(), s.name(Wanted::NameToBringItInAs, form)?)),
                _ => None,
            };
            if marked && matches!(s.next(next), TokKind::Comma | TokKind::RBrace) {
                let groups = around.iter().map(|group| group.path);
                s.syntax(groups, path, alias.map(|(_, name)| name))?;
            }
            whole = Some(UseTree::Leaf {
                syntax,
                path,
                alias,
            });
        }
        // the group around the tree goes on behind a comma, or closes and is whole in its turn
        while let Some(mut group) = around.pop() {
            if let Some(tree) = whole {
                group.items.push(UseIx(below.len() as u32));
                below.push(tree);
                if s.next(Next::Sign) == TokKind::Comma {
                    s.take();
                    around.push(group);
                    whole = None;
                    break;
                }
            }
            whole = Some(UseTree::Group {
                close: s.close(group.open)?,
                path: group.path,
                dot: group.dot,
                open: group.open,
                items: group.items,
            });
        }
        if let Some(tree) = whole {
            let from = None;
            return Ok(Read { tree, below, from });
        }
    }
}

/// The marker, if `first` is it; the item's name; and what its `as` name may be. (It is a word only `in_a_list` and before a name: alone, `syntax` is a name like any other.)
fn perhaps_marked<S: Source>(
    s: &mut S,
    first: TokIx,
    in_a_list: bool,
) -> (Option<TokIx>, TokIx, Next) {
    match in_a_list
        && s.written(first) == crate::plugin::MARKER
        && s.next(Next::NameOfASyntax) == TokKind::Name
    {
        true => (Some(first), s.take(), Next::NameOfASyntax),
        false => (None, first, Next::Name),
    }
}

/// `a.b t̄ use c, d.e as f, syntax ⟦◌⟧`, as the tree of `(a.b t̄).{…}`; or `a.b use *`, as that of `a.b.*`.
fn behind_from<S: Source>(s: &mut S) -> Result<Read, S::Stop> {
    let module = s.name(Wanted::APath, Next::Path)?;
    let applied = s.next(Next::Sign) != TokKind::Rw(Rw::Use);
    if applied {
        s.arguments(Until::Use)?;
    }
    let (word, mut below) = (s.take(), Vec::new());
    while s.goes_on() {
        if s.next(Next::Path) == TokKind::LBrace {
            return Err(s.misplaced(s.ahead(), || Finding::BraceOnAFromLine));
        }
        let first = s.name(Wanted::APath, Next::Path)?;
        let glob = s.written(first) == "*";
        if glob && (applied || !below.is_empty()) {
            return Err(s.misplaced(first, || Finding::StarBesideMore));
        }
        let more = s.goes_on();
        let (syntax, path, form) = perhaps_marked(s, first, more);
        if s.goes_on()
            && s.next(Next::Sign) == TokKind::Dot
            && s.group(path, Next::BehindThePath)?.is_some()
        {
            let brace = TokIx(s.ahead().0 - 1);
            return Err(s.misplaced(brace, || Finding::BraceOnAFromLine));
        }
        let alias = match s.goes_on() && s.next(Next::Sign) == TokKind::Rw(Rw::As) {
            true => Some((s.take(), s.name(Wanted::NameToBringItInAs, form)?)),
            false => None,
        };
        let comma = s.goes_on() && s.next(Next::Sign) == TokKind::Comma;
        if syntax.is_some() && (comma || !s.goes_on()) {
            s.syntax([module].into_iter(), path, alias.map(|(_, name)| name))?;
        }
        let path = if glob { module } else { path };
        let leaf = UseTree::Leaf {
            syntax,
            path,
            alias,
        };
        match (glob, comma) {
            (true, true) => return Err(s.misplaced(first, || Finding::StarBesideMore)),
            (true, false) => {
                let (tree, from) = (leaf, Some(word));
                return Ok(Read { tree, below, from });
            }
            (false, _) => below.push(leaf),
        }
        if !comma {
            break;
        }
        s.take();
    }
    let tree = UseTree::Group {
        path: module,
        dot: word,
        open: word,
        items: (0..below.len() as u32).map(UseIx).collect(),
        close: TokIx(s.ahead().0 - 1),
    };
    let from = Some(word);
    Ok(Read { tree, below, from })
}

impl Source for Parser<'_> {
    type Stop = crate::error::SyntaxError;

    fn next(&mut self, _: Next) -> TokKind {
        self.peek()
    }

    fn take(&mut self) -> TokIx {
        self.bump()
    }

    fn written(&self, t: TokIx) -> &str {
        self.text(self.pos_of(t))
    }

    fn ahead(&self) -> TokIx {
        self.ix()
    }

    fn goes_on(&mut self) -> bool {
        !self.at_the_end_of_an_item()
    }

    fn at_an_argument(&mut self) -> bool {
        // (a file begins with a block, a host's line with its word, and a host's tree with a path)
        let a_tree = matches!(self.kind(0), TokKind::Name | TokKind::QName);
        !a_tree && (self.item_start() || self.at_rw(Rw::Rest))
    }

    fn misplaced(&mut self, at: TokIx, finding: fn() -> Finding) -> Self::Stop {
        self.finds(self.pos_of(at), |_| finding())
    }

    fn name(&mut self, what: Wanted, form: Next) -> PResult<TokIx> {
        self.name_in_the_header(what, form == Next::Path)
    }

    fn group(&mut self, path: TokIx, _: Next) -> PResult<Option<(TokIx, TokIx)>> {
        let opens = self.at(TokKind::Dot)
            && self.kind(self.pos + 1) == TokKind::LBrace
            && self.at_a_tight_dot(path)?;
        Ok(opens.then(|| (self.bump(), self.bump())))
    }

    fn close(&mut self, open: TokIx) -> PResult<TokIx> {
        Parser::close(self, open)
    }

    fn arguments(&mut self, until: Until) -> PResult<TokIx> {
        use crate::cst::{Expr, Item};
        let (path, start) = (TokIx(self.ix().0 - 1), self.pos);
        let head = match self.kind(start - 1) {
            TokKind::QName => Item::QName(path),
            _ => Item::Name(path),
        };
        let items = self.items(vec![head])?;
        let rest = (items.len() == 1 && self.at_rw(Rw::Rest)).then(|| self.bump());
        let none = items.len() == 1 && rest.is_none();
        match until {
            Until::Closer(_) if none || !self.at(TokKind::RParen) => {
                return Err(self.finds(self.pos, |_| Finding::ModuleAppliedInAnotherForm));
            }
            _ if self.at_rw(Rw::Rest) => {
                return Err(self.finds(self.pos, |_| Finding::ModuleAppliedInAnotherForm));
            }
            Until::Use if !self.at_rw(Rw::Use) => {
                return Err(self.expected(Wanted::Word { word: Rw::Use }));
            }
            _ => {}
        }
        if let Some(hole) = self.a_hole_since(start) {
            return Err(self.finds(hole, |_| Finding::HoleGivenToAModule));
        }
        let levels = match &items[1..] {
            [Item::Levels { levels, .. }] => Some(levels.clone()),
            [] => Some(Vec::new()),
            _ => None,
        };
        let (open, close) = match until {
            Until::Closer(open) => (open, self.bump()),
            _ => (path, TokIx(self.ix().0 - 1)),
        };
        self.applied = Some(crate::cst::Applied {
            open,
            whole: self.cst.push_expr(Expr::Seq(items)),
            levels,
            rest,
            close,
        });
        Ok(close)
    }

    fn syntax(
        &mut self,
        _: impl Iterator<Item = TokIx>,
        _: TokIx,
        _: Option<TokIx>,
    ) -> PResult<()> {
        Ok(())
    }
}
