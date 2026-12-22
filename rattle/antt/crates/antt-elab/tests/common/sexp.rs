// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An S-expression rendering of the CST without spans or trivia: what the formatter's
//! parse-stability test compares, and a readable dump for debugging the parser. For tests alone: it
//! recurses as deep as the tree and never checks the stack. `src/tests/mod.rs` and
//! `tests/fmt_properties.rs` each take it in by path, so it says `antt_elab::`, never `crate::`.

use antt_elab::cst::*;
use antt_elab::token::{TokIx, Tokens};

pub fn file(src: &str, toks: &Tokens, cst: &Cst) -> String {
    file_so(src, toks, cst, false)
}

/// `bare`: parentheses count only round several items beside others, binders are written one by one, `a ∷ b ∷ []` as a list, and the header's `use` lines that apply no module as the set of what they bring.
pub fn file_so(src: &str, toks: &Tokens, cst: &Cst, bare: bool) -> String {
    let mut w = W {
        src,
        toks,
        cst,
        bare,
        out: String::new(),
    };
    w.out.push_str("(file");
    let brought = (cst.uses().into_iter().filter(|_| bare)).map(|it| {
        let form = (
            it.groups.is_empty() || it.glob(src, toks),
            it.glob(src, toks),
        );
        let marks = (it.public, it.unfoldable, it.syntax, it.rooted(src, toks));
        let alias = it.alias.map(|alias| toks.text(src, alias));
        format!(" {:?}", (it.whole(src, toks), alias, form, marks))
    });
    w.out
        .extend(brought.collect::<std::collections::BTreeSet<_>>());
    for &d in &cst.file {
        w.member(d);
    }
    w.out.push(')');
    w.out
}

struct W<'a> {
    src: &'a str,
    toks: &'a Tokens,
    cst: &'a Cst,
    bare: bool,
    out: String,
}

impl<'a> W<'a> {
    fn tok(&mut self, t: TokIx) {
        // a token's text never contains whitespace; only the bracket tokens themselves could be
        // mistaken for structure, so those are quoted
        let s = self.toks.text(self.src, t);
        if s == "(" || s == ")" || s.is_empty() {
            self.out.push('"');
            self.out.push_str(s);
            self.out.push('"');
        } else {
            self.out.push_str(s);
        }
    }

    fn member(&mut self, d: DeclId) {
        let mut inner = self.cst.decl(d);
        while let Decl::Marked { inner: next, .. } = inner {
            inner = self.cst.decl(*next);
        }
        if !(self.bare && matches!(inner, Decl::Use(line) if line.applied.is_none())) {
            self.sp();
            self.decl(d);
        }
    }

    fn open(&mut self, head: &str) {
        self.out.push('(');
        self.out.push_str(head);
    }

    fn close(&mut self) {
        self.out.push(')');
    }

    fn sp(&mut self) {
        self.out.push(' ');
    }

    fn toks_list(&mut self, head: &str, ts: &[TokIx]) {
        self.open(head);
        for &t in ts {
            self.sp();
            self.tok(t);
        }
        self.close();
    }

    fn decl(&mut self, d: DeclId) {
        let cst = self.cst;
        match cst.decl(d) {
            Decl::Fixity(f) => self.fixity(f),
            Decl::Sig {
                name, levels, ty, ..
            } => {
                self.open("sig ");
                self.tok(*name);
                self.level_params(levels.as_ref());
                self.sp();
                self.expr(*ty);
                self.close();
            }
            Decl::Def { lhs, body, wh, .. } => {
                self.open("def ");
                self.expr(*lhs);
                self.sp();
                self.expr(*body);
                if let Some(b) = wh {
                    self.sp();
                    self.block("where", &b.items, |w, d| w.decl(*d));
                }
                self.close();
            }
            Decl::Data(dd) => {
                self.open("data ");
                self.tok(dd.name);
                self.level_params(dd.levels.as_ref());
                self.binders(&dd.params);
                self.sp();
                self.expr(dd.ty);
                self.sp();
                self.block("where", &dd.cons.items, |w, c| match c {
                    ConDecl::Con { names, ty, .. } => {
                        w.toks_list("con", names);
                        w.out.pop();
                        w.sp();
                        w.expr(*ty);
                        w.close();
                    }
                    ConDecl::Fixity(f) => w.fixity(f),
                });
                self.close();
            }
            Decl::Record(rd) => {
                self.open("record ");
                self.tok(rd.name);
                self.level_params(rd.levels.as_ref());
                self.binders(&rd.params);
                self.sp();
                self.expr(rd.ty);
                self.sp();
                self.block("where", &rd.fields.items, |w, f| match f {
                    FieldDecl::Field {
                        public,
                        name,
                        ty,
                        opened,
                        ..
                    } => {
                        w.open(if public.is_some() {
                            "pub-field "
                        } else {
                            "field "
                        });
                        w.tok(*name);
                        w.sp();
                        w.expr(*ty);
                        if let Some(line) = opened {
                            w.sp();
                            w.open(if line.public.is_some() {
                                "pub-open "
                            } else {
                                "open "
                            });
                            w.tok(line.field);
                            for item in line.list.iter().flat_map(|list| &list.items) {
                                item.under.iter().for_each(|field| w.tok(*field));
                                w.sp();
                                w.tok(item.name);
                                w.sp();
                                w.tok(item.local());
                            }
                            w.close();
                        }
                        w.close();
                    }
                    FieldDecl::Fixity(f) => w.fixity(f),
                });
                self.close();
            }
            Decl::Mutual(b) => self.block("mutual", &b.items, |w, d| w.decl(*d)),
            Decl::Module {
                levels,
                params,
                body,
                ..
            } => {
                self.open("module");
                if let Decl::Module {
                    name: Some(name), ..
                } = self.cst.decl(d)
                {
                    self.sp();
                    self.tok(*name);
                }
                self.level_params(levels.as_ref());
                self.binders(params);
                self.sp();
                self.open("where");
                body.items.iter().for_each(|d| self.member(*d));
                self.close();
                self.close();
            }
            Decl::Use(u) => {
                self.open("use ");
                self.use_tree(u, &u.tree);
                self.close();
            }
            Decl::Mod { name, .. } => {
                self.open("mod ");
                self.tok(*name);
                self.close();
            }
            Decl::Ruleset { name, list, .. } => {
                self.open("ruleset ");
                self.tok(*name);
                self.sp();
                self.expr(*list);
                self.close();
            }
            Decl::Open(o) => {
                self.open("open ");
                self.expr(o.value);
                self.sp();
                self.open("use");
                for it in &o.using.items {
                    self.sp();
                    for field in it.under.iter() {
                        self.tok(*field);
                        self.out.push('.');
                    }
                    match it.alias {
                        None => self.tok(it.name),
                        Some((_, b)) => {
                            self.open("");
                            self.tok(it.name);
                            self.sp();
                            self.tok(b);
                            self.close();
                        }
                    }
                }
                self.close();
                self.close();
            }
            Decl::Marked { mark, inner, .. } => {
                match mark {
                    Mark::Pub => self.open("pub "),
                    Mark::Unfoldable => self.open("unfoldable "),
                    Mark::Abbreviation => self.open("abbreviation "),
                    Mark::Axiom => self.open("axiom "),
                    Mark::Pattern => self.open("pattern "),
                    Mark::Instance => self.open("instance "),
                }
                self.decl(*inner);
                self.close();
            }
            Decl::Bundle { name, names, .. } => {
                self.open("bundle ");
                self.tok(*name);
                for n in names {
                    self.sp();
                    self.tok(*n);
                }
                self.close();
            }
            Decl::Unfolding { names, .. } => {
                self.open("unfolding");
                for n in names {
                    self.sp();
                    self.tok(*n);
                }
                self.close();
            }
        }
    }

    fn use_tree(&mut self, line: &UseDecl, tree: &UseTree) {
        match tree {
            UseTree::Leaf {
                syntax,
                path,
                alias,
            } => {
                self.open(if syntax.is_some() { "syntax " } else { "" });
                self.tok(*path);
                if let Some((_, b)) = alias {
                    self.sp();
                    self.tok(*b);
                }
                self.close();
            }
            UseTree::Group { path, items, .. } => {
                self.open("group ");
                self.tok(*path);
                for it in items {
                    self.sp();
                    self.use_tree(line, line.item(*it));
                }
                self.close();
            }
        }
    }

    fn block<T>(&mut self, head: &str, items: &[T], mut f: impl FnMut(&mut Self, &T)) {
        self.open(head);
        for it in items {
            self.sp();
            f(self, it);
        }
        self.close();
    }

    fn fixity(&mut self, f: &Fixity) {
        self.open(match f.assoc {
            Assoc::Non => "infix ",
            Assoc::Left => "infixl ",
            Assoc::Right => "infixr ",
        });
        self.tok(f.level);
        for &n in &f.names {
            self.sp();
            self.tok(n);
        }
        self.close();
    }

    fn level_params(&mut self, l: Option<&LevelParams>) {
        if let Some(l) = l {
            self.sp();
            self.toks_list("levels", &l.names);
            for bound in &l.bounds {
                self.sp();
                self.toks_list("at-least", &[bound.name]);
                self.level(&bound.least);
            }
        }
    }

    fn binders(&mut self, bs: &[Binder]) {
        for b in bs {
            self.sp();
            self.binder(b);
        }
    }

    /// `instance` for what `⦃` opens, else `in_braces`.
    fn by(&self, open: TokIx, in_braces: &'static str) -> &'static str {
        match self.toks.kind(open) {
            antt_elab::token::TokKind::LInstance => "instance",
            _ => in_braces,
        }
    }

    fn binder(&mut self, b: &Binder) {
        match b {
            Binder::Typed(t) => self.typed_binder("", t),
            Binder::Implicit(t) => self.typed_binder(self.by(t.open, "implicit"), t),
            Binder::Cof { cof, .. } => {
                self.open("[");
                self.cof(cof);
                self.out.push(']');
                self.close();
            }
        }
    }

    /// `(head x y : A)` — `toks_list` leaves `(head x y)`; reopen it for the type.
    fn typed_binder(&mut self, head: &str, t: &TypedBinder) {
        let each = if self.bare { 1 } else { t.names.len() };
        for (k, names) in t.names.chunks(each).enumerate() {
            if k > 0 {
                self.sp();
            }
            self.toks_list(head, names);
            self.out.pop();
            self.out.push_str(" : ");
            self.expr(t.ty);
            self.close();
        }
    }

    /// `e`, under `bare` without the parentheses round all of it.
    fn inside(&self, mut e: ExprId) -> ExprId {
        while let Expr::Seq(items) = self.cst.expr(e)
            && let ([Item::Paren { inner, .. }], true) = (&items[..], self.bare)
        {
            e = *inner;
        }
        e
    }

    fn lam_binder(&mut self, b: &LamBinder) {
        match b {
            LamBinder::Name(t) | LamBinder::Underscore(t) => self.tok(*t),
            LamBinder::Implicit {
                open, name, rename, ..
            } => {
                self.open(self.by(*open, "implicit"));
                self.sp();
                self.tok(*name);
                if let Some((_, y)) = rename {
                    self.out.push_str(" = ");
                    self.tok(*y);
                }
                self.close();
            }
            LamBinder::Typed(t) => self.typed_binder("", t),
            LamBinder::Tuple { elems, .. } => self.exprs("tuple", elems),
            LamBinder::Record { fields, .. } => self.record_fields("record", fields),
            LamBinder::Annotated { pat, ty, .. } => {
                self.open("annotated ");
                match pat {
                    AnnotatedPat::Tuple { elems, .. } => self.exprs("tuple", elems),
                    AnnotatedPat::Record { fields, .. } => self.record_fields("record", fields),
                }
                self.out.push_str(" : ");
                self.expr(*ty);
                self.close();
            }
        }
    }

    fn is_a_tail(&self, e: ExprId) -> bool {
        match self.cst.expr(e) {
            Expr::Seq(items) => {
                matches!(items[..], [Item::Paren { inner, .. }] if self.is_a_tail(inner))
            }
            other => !matches!(other, Expr::Pi { .. } | Expr::Arrow { .. }),
        }
    }

    /// Under `bare`, the elements of `a ∷ b ∷ []`.
    fn elements(&self, e: ExprId) -> Option<Vec<&'a [Item]>> {
        let is = |it: &Item, word| matches!(it, Item::Name(t) if self.toks.written(self.src, *t) == word);
        let nil = |it: &Item| match it {
            Item::Paren { inner, .. } => {
                matches!(self.cst.expr(self.inside(*inner)), Expr::Seq(it) if matches!(&it[..], [one] if is(one, "[]")))
            }
            _ => is(it, "[]"),
        };
        match self.cst.expr(self.inside(e)) {
            Expr::Seq(items) if self.bare => match &items[..] {
                [before @ .., sign, last] if is(sign, "∷") && nil(last) => {
                    Some(before.split(|it| is(it, "∷")).collect())
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn expr(&mut self, e: ExprId) {
        let cst = self.cst;
        if let Some(elements) = self.elements(e) {
            self.open("list");
            for element in elements {
                self.sp();
                match element {
                    [Item::Paren { inner, .. }] => self.expr(*inner),
                    [one] => self.item(one),
                    several => {
                        self.open("seq");
                        for it in several {
                            self.sp();
                            self.item(it);
                        }
                        self.close();
                    }
                }
            }
            return self.close();
        }
        match cst.expr(self.inside(e)) {
            Expr::Seq(items) => {
                if items.len() == 1 {
                    self.item(&items[0]);
                } else {
                    self.open("seq");
                    for it in items {
                        self.sp();
                        self.item(it);
                    }
                    self.close();
                }
            }
            Expr::Lam { binders, body, .. } => {
                self.open("λ");
                let (mut binders, mut body) = (binders, body);
                loop {
                    for b in binders {
                        self.sp();
                        self.lam_binder(b);
                    }
                    match cst.expr(self.inside(*body)) {
                        Expr::Lam {
                            binders: more,
                            body: next,
                            ..
                        } if self.bare => (binders, body) = (more, next),
                        _ => break,
                    }
                }
                self.out.push_str(" . ");
                self.expr(*body);
                self.close();
            }
            Expr::Unfold { names, body, .. } => {
                self.open("unfold");
                for n in names {
                    self.sp();
                    self.tok(*n);
                }
                self.out.push_str(" in ");
                self.expr(*body);
                self.close();
            }
            Expr::Do(block) => {
                self.open("do");
                for s in &block.items {
                    self.sp();
                    match s {
                        Stmt::Bind { binder, val, .. } => {
                            self.open("← ");
                            self.lam_binder(binder);
                            self.sp();
                            self.expr(*val);
                            self.close();
                        }
                        Stmt::Let { lhs, ty, val, .. } => {
                            self.open("let ");
                            match lhs {
                                LetLhs::Name(t) => self.tok(*t),
                                LetLhs::Instance(t) => {
                                    self.open("instance ");
                                    self.tok(*t);
                                    self.close();
                                }
                                LetLhs::Tuple { elems, .. } => self.exprs("tuple", elems),
                                LetLhs::Record { fields, .. } => {
                                    self.record_fields("record", fields)
                                }
                            }
                            if let Some((_, t)) = ty {
                                self.out.push_str(" : ");
                                self.expr(*t);
                            }
                            self.out.push_str(" = ");
                            self.expr(*val);
                            self.close();
                        }
                        Stmt::Expr(e) => self.expr(*e),
                    }
                }
                self.close();
            }
            Expr::Let {
                lhs, ty, val, body, ..
            } => {
                self.open("let ");
                match lhs {
                    LetLhs::Name(t) => self.tok(*t),
                    LetLhs::Instance(t) => {
                        self.open("instance ");
                        self.tok(*t);
                        self.close();
                    }
                    LetLhs::Tuple { elems, .. } => self.exprs("tuple", elems),
                    LetLhs::Record { fields, .. } => self.record_fields("record", fields),
                }
                if let Some((_, t)) = ty {
                    self.out.push_str(" : ");
                    self.expr(*t);
                }
                self.out.push_str(" = ");
                self.expr(*val);
                self.out.push_str(" in ");
                self.expr(*body);
                self.close();
            }
            Expr::Pi { binders, cod, .. } => {
                self.open("Π");
                self.binders(binders);
                let mut cod = cod;
                while let Expr::Pi {
                    binders, cod: next, ..
                } = cst.expr(self.inside(*cod))
                    && self.bare
                {
                    self.binders(binders);
                    cod = next;
                }
                self.sp();
                self.expr(*cod);
                self.close();
            }
            Expr::Arrow { dom, cod, .. } => {
                self.open("→ ");
                self.expr(*dom);
                self.sp();
                self.expr(*cod);
                self.close();
            }
        }
    }

    fn record_fields(&mut self, head: &str, fields: &[RecField]) {
        self.open(head);
        for f in fields {
            self.sp();
            self.open("");
            self.tok(f.name);
            self.sp();
            self.expr(f.val);
            self.close();
        }
        self.close();
    }

    fn exprs(&mut self, head: &str, es: &[ExprId]) {
        self.open(head);
        for &e in es {
            self.sp();
            self.expr(e);
        }
        self.close();
    }

    fn item(&mut self, it: &Item) {
        match it {
            Item::Name(t)
            | Item::QName(t)
            | Item::Numeral(t)
            | Item::Text(t)
            | Item::Underscore(t)
            | Item::Hole(t) => self.tok(*t),
            Item::Proj(t) | Item::Times(t) | Item::I(t) | Item::F(t) => self.tok(*t),
            Item::HoleFilled { inner, .. } => {
                self.open("{!");
                if let Some(e) = inner {
                    self.sp();
                    self.expr(*e);
                }
                self.out.push_str(" !}");
                self.close();
            }
            Item::Syntax { open, body, close } => {
                self.open("syntax ");
                self.tok(*open);
                self.tok(*body);
                self.tok(*close);
                self.close();
            }
            Item::SigmaBinder { binder, .. } => self.typed_binder("Σ", binder),
            Item::Paren { inner: e, .. } | Item::Tail(e) if self.bare && self.is_a_tail(*e) => {
                self.expr(*e)
            }
            Item::Paren { inner, .. }
                if self.bare
                    && matches!(self.cst.expr(self.inside(*inner)), Expr::Seq(it) if it.len() == 1) =>
            {
                self.expr(*inner)
            }
            Item::Paren { inner, .. } if self.elements(*inner).is_some() => self.expr(*inner),
            Item::Paren { inner, .. } => {
                self.open("paren ");
                self.expr(*inner);
                self.close();
            }
            Item::Action { inner, .. } => {
                self.open("action ");
                self.expr(*inner);
                self.close();
            }
            Item::Tail(e) => {
                self.open("tail ");
                self.expr(*e);
                self.close();
            }
            Item::Tuple { elems, .. } => self.exprs("tuple", elems),
            Item::List { elems, .. } => self.exprs("list", elems),
            Item::CofParen { cof, .. } => {
                self.open("cof ");
                self.cof(cof);
                self.close();
            }
            Item::CofBrack { cof, .. } => {
                self.open("[");
                self.cof(cof);
                self.out.push(']');
                self.close();
            }
            Item::Sys(s) => {
                self.open("sys");
                for f in &s.faces {
                    self.sp();
                    self.open("");
                    self.cof(&f.cof);
                    self.out.push_str(" ↦ ");
                    self.expr(f.body);
                    self.close();
                }
                self.close();
            }
            Item::InstancePun { name, .. } => self.toks_list("instance", &[*name]),
            Item::NamedArg {
                open, name, val, ..
            } => {
                self.open(self.by(*open, "named"));
                self.sp();
                self.tok(*name);
                self.sp();
                self.expr(*val);
                self.close();
            }
            Item::Levels { levels, .. } => {
                self.open("levels");
                for l in levels {
                    self.sp();
                    self.level(l);
                }
                self.close();
            }
            Item::RecordLit { fields, .. } => self.record_fields("record", fields),
            Item::RecordUpdate { of, fields, .. } => {
                self.open("update ");
                self.expr(*of);
                self.sp();
                self.record_fields("record", fields);
                self.close();
            }
            Item::RecTy { fields, .. } => self.record_fields("record-type", fields),
            Item::Type { level, .. } => {
                self.open("Type ");
                self.level(level);
                self.close();
            }
            Item::Coe {
                kw,
                r,
                s,
                line,
                body,
            } => {
                let word = format!("{} ", self.toks.text(self.src, *kw));
                self.open(&word);
                self.expr(*r);
                self.sp();
                self.expr(*s);
                self.sp();
                self.line(line);
                self.sp();
                self.expr(*body);
                self.close();
            }
            Item::Hcom {
                r, s, cap, tubes, ..
            } => {
                self.open("hcom ");
                self.expr(*r);
                self.sp();
                self.expr(*s);
                self.sp();
                self.expr(*cap);
                self.sp();
                self.tubes(tubes);
                self.close();
            }
            Item::Com {
                r,
                s,
                line,
                cap,
                tubes,
                ..
            } => {
                self.open("com ");
                self.expr(*r);
                self.sp();
                self.expr(*s);
                self.sp();
                self.line(line);
                self.sp();
                self.expr(*cap);
                self.sp();
                self.tubes(tubes);
                self.close();
            }
            Item::Elim {
                scrut,
                motives,
                cases,
                ..
            } => {
                self.open("elim");
                if let Some(s) = scrut {
                    self.sp();
                    self.expr(*s);
                }
                if let Some((_, ms)) = motives {
                    self.sp();
                    self.exprs("as", ms);
                }
                for c in &cases.cases {
                    self.sp();
                    self.open("case ");
                    self.expr(c.lhs);
                    self.sp();
                    self.expr(c.body);
                    self.close();
                }
                self.close();
            }
        }
    }

    fn line(&mut self, l: &Line) {
        self.open("");
        self.tok(l.name);
        self.out.push_str(". ");
        self.expr(l.body);
        self.close();
    }

    fn tubes(&mut self, t: &Tubes) {
        self.open("tubes");
        for tb in &t.tubes {
            self.sp();
            self.open("");
            self.cof(&tb.cof);
            self.out.push_str(" ↦ ");
            self.tok(tb.name);
            self.out.push_str(". ");
            self.expr(tb.body);
            self.close();
        }
        self.close();
    }

    fn cof(&mut self, c: &Cof) {
        match c {
            Cof::Eq(a, _, b) => {
                self.open("= ");
                self.tok(dim_tok(*a));
                self.sp();
                self.tok(dim_tok(*b));
                self.close();
            }
            Cof::Joined(a, op, b) => {
                self.open("");
                self.tok(*op);
                self.sp();
                self.cof(a);
                self.sp();
                self.cof(b);
                self.close();
            }
            Cof::Forall { name, body, .. } => {
                self.open("∀ ");
                self.tok(*name);
                self.sp();
                self.cof(body);
                self.close();
            }
            Cof::Paren { inner, .. } => {
                self.open("paren ");
                self.cof(inner);
                self.close();
            }
            Cof::Var(t) => self.tok(*t),
        }
    }

    fn level(&mut self, l: &Level) {
        match l {
            Level::Num(t) | Level::Var(t) => self.tok(*t),
            Level::Plus(a, _, n) => {
                self.open("+ ");
                self.level(a);
                self.sp();
                self.tok(*n);
                self.close();
            }
            Level::Max(a, _, b) => {
                self.open("⊔ ");
                self.level(a);
                self.sp();
                self.level(b);
                self.close();
            }
            Level::Paren { inner, .. } => {
                self.open("paren ");
                self.level(inner);
                self.close();
            }
        }
    }
}
