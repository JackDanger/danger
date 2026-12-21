// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Recursive-descent parser for one declaration block, producing [`crate::ast`].
//!
//! ```text
//! clause ::= name ['{' name+ '}'] ':' term          -- a type signature (one layout block)
//!          | name '=' term                           -- its defining equation (the next block)
//!          | 'data' name ('|' name)* ['{' name+ '}'] ('(' name ':' term ')')* ':' term 'where'
//!                (⏎ name ':' term)*                     -- constructors, one per line, one indentation;
//!                                                      -- the declared type is  pibind* '→' 'Type' latom
//!                                                      -- (an index telescope, then the universe)
//! term   ::= 'λ' binder+ '.' term                      binder ::= name | '(' name+ ':' ('𝕀'|'𝔽') ')'
//!          | 'λ' '[' cof ']' '.' term                    | '⟨' name+ '⟩' term
//!          | cof '→' term | cof                          cof ::= conj ('∨' conj)*  conj ::= eqn ('∧' eqn)*
//!                                                        eqn ::= app ['=' app]   (not inside a let's type)
//!          | 'let' name ':' term '=' term 'in' term
//!          | pibind+ '→' term                        pibind ::= '(' name+ ':' term ')'
//!          | sigma ['→' term]                        sigma  ::= comp ('×' comp)+
//!                                                    comp   ::= '(' name ':' term ')' | cof
//!          | app '→' term
//!          | app
//! app    ::= ('the' proj proj | proj) proj* | 'Type' latom     (left-associative application)
//!          | 'Ext' '(' name+ '.' term ')' '[' faces ']'        (the binders scope over the faces too)
//!          | 'PathP' '(' name '.' term ')' proj proj | 'Path' proj proj proj | 'Sub' proj '[' cof '↦' term ']'
//!          | ('coe' proj proj '(' name '.' term ')' proj | 'hcom' proj proj proj '[' faces ']' proj
//!            | 'in_s' proj | 'out_s' proj
//!            | 'V' proj proj proj proj | 'vin' proj proj proj proj | 'vproj' proj proj proj
//!            | 'box' proj proj '[' [cof '↦' '(' name '.' term ')' proj ('|' …)*] ']' proj
//!            | 'cap' proj proj '[' faces ']' proj) proj*
//!          | app '@' atom+                                   (extension application; looser than application)
//! proj   ::= atom ('.f')*
//! atom   ::= name | name '{' level (',' level)* '}' | '?' | '(' term ')' | 'elim' name ['{' levels '}']
//!          | '𝕀' | '0' | '1' | '𝔽' | '⊤' | '⊥' | '*' | '[' cof ']' | '[' (cof '↦' term) ('|' cof '↦' term)* ']' | '[' ']'
//!          | '{' [name ':' term (';' name ':' term)*] '}'
//!          | 'record' '{' [name '=' term (';' name '=' term)*] '}'
//! level  ::= latom ('+' n)? ('⊔' level)?                      latom ::= n | name | '(' level ')'
//! ```
//!
//! `{` after a name begins level arguments unless the next two tokens are `name :` (a record type
//! being passed as an argument), which two tokens of lookahead decide.
//!
//! Parentheses leave a node in the tree at two places, where what is read goes by them ([`Raw::Paren`]): before a projection's dot, and round the head of an application.

use crate::ast::{BinderSort, Clause, DataClause, Raw, RawLevel, Span};
use crate::lexer::{LineMap, Tok, lex};
use crate::{FrontError, FrontErrorKind};
use antt_terms::StackBudget;

pub struct Parser<'s> {
    src: &'s str,
    /// The line starts of the whole of `src`, built once by the caller for all its blocks: token
    /// offsets are absolute, and positioning them by counting from the start of the text per
    /// query made reading a file quadratic in its size.
    lines: &'s LineMap<'s>,
    toks: Vec<(Tok, Span)>,
    pos: usize,
    /// End of this block, for "unexpected end" positions.
    end: usize,
    /// Inside `let x : A = …`'s type: `=` ends the type rather than forming an equation.
    no_eq: bool,
    /// The budget of the thread this parser runs on. The descent is as deep as the term's
    /// nesting, so `term`, `atom` and `level` — between them on every cycle of the grammar —
    /// probe it and refuse, with a located [`FrontErrorKind::ResourceLimit`] error, a term nested
    /// deeper than the stack can follow, where an unprobed descent would overflow the stack and
    /// abort the process (`antt_terms::stack`; a 1 GiB thread reads about a million
    /// nested parentheses). `StackBudget::UNLIMITED` probes nothing.
    stack: StackBudget,
}

type PResult<T> = Result<T, FrontError>;

/// `f x`, where `f` begins at `start`.
#[inline(never)]
fn applied(f: PResult<Raw>, x: PResult<Raw>, start: usize) -> PResult<Raw> {
    let (f, x) = (f?, x?);
    let end = x.span().end;
    Ok(Raw::App(Box::new(f), Box::new(x), Span { start, end }))
}

impl<'s> Parser<'s> {
    /// Parse the clause (signature or defining equation) occupying `src[start..end]`; `lines`
    /// is `LineMap::new(src)`, shared by every clause of the text; `stack` is the budget of the
    /// calling thread (the session's), against which the descent is probed.
    pub fn clause(
        src: &'s str,
        lines: &'s LineMap<'s>,
        start: usize,
        end: usize,
        stack: StackBudget,
    ) -> PResult<Clause> {
        let toks = lex(src, start, end)?;
        let mut p = Parser {
            src,
            lines,
            toks,
            pos: 0,
            end,
            no_eq: false,
            stack,
        };
        let c = p.parse_clause()?;
        if let Some((t, s)) = p.toks.get(p.pos) {
            return Err(p.error_at(
                s.start,
                format!("unexpected {} after the end of the clause", t.describe()),
            ));
        }
        Ok(c)
    }

    fn error_at(&self, off: usize, mut message: String) -> FrontError {
        // a marked name at the fault or beside it is likely what went wrong: say what it is
        let at = self.toks.iter().position(|(_, s)| s.start == off);
        let tok = |k: Option<usize>| Some(&self.toks.get(k?)?.0);
        let bound = match tok(at) {
            Some(here @ Tok::Marked(..)) => Some(here),
            // (the name right before the `:`; any name of the run that ends there if a `(` opens it, a group)
            Some(Tok::Colon) => {
                let before = &self.toks[..at.unwrap_or(0)];
                let name = |t: &&(Tok, Span)| matches!(t.0, Tok::Ident(_) | Tok::Marked(..));
                let run = before.iter().rev().take_while(name).count();
                let group = matches!(before.iter().rev().nth(run), Some((Tok::LParen, _)));
                (before.iter().rev().map(|(t, _)| t))
                    .take(if group { run } else { 1 })
                    .find(|t| matches!(t, Tok::Marked(..)))
            }
            Some(Tok::LParen | Tok::KwRecord) => tok(at.map(|k| k + 1)),
            _ => None,
        };
        if let Some(Tok::Marked(x, k)) = bound {
            // (most messages at the token have just said "found marked name `x@k`")
            let it = match message.contains("marked name") {
                true => "it".to_string(),
                false => format!("`{x}@{k}` is a marked name: it"),
            };
            message += &format!(
                " ({it} stands where a name is used as a term, not where one is bound, nor for a label, a level or the sort after `elim`)"
            );
        }
        FrontError {
            kind: FrontErrorKind::Parse,
            message,
            pos: Some(self.lines.line_col(off)),
            span: Some((off, off + 1)),
            definition: None,
            limit: None,
        }
    }

    /// The refusal of a term nested deeper than the thread's stack can follow, at `off` (see the
    /// `stack` field). Cold: the probe's hot path is one compare in the caller.
    #[cold]
    #[inline(never)]
    fn too_deep(&self, off: usize) -> FrontError {
        FrontError {
            kind: FrontErrorKind::ResourceLimit,
            limit: Some(antt_terms::store::Resource::Stack),
            message: format!(
                "deep nesting: reading this term needs more than the {} MiB of stack the checker \
                 runs with — it is nested deeper than the reader can follow (a limit of this build \
                 of the checker, not a judgment about the input; inputs close to it may pass on \
                 one build and not another)",
                self.stack.bytes() >> 20
            ),
            pos: Some(self.lines.line_col(off)),
            span: Some((off, off + 1)),
            definition: None,
        }
    }

    fn here(&self) -> usize {
        self.toks.get(self.pos).map_or(self.end, |(_, s)| s.start)
    }

    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos).map(|(t, _)| t)
    }

    fn peek_at(&self, k: usize) -> Option<&Tok> {
        self.toks.get(self.pos + k).map(|(t, _)| t)
    }

    fn next(&mut self) -> Option<(Tok, Span)> {
        let t = self.toks.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn eat(&mut self, t: &Tok) -> bool {
        if self.peek() == Some(t) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, t: &Tok, context: &str) -> PResult<Span> {
        match self.next() {
            Some((u, s)) if &u == t => Ok(s),
            Some((u, s)) => Err(self.error_at(
                s.start,
                format!(
                    "expected {} {context}, found {}",
                    t.describe(),
                    u.describe()
                ),
            )),
            None => Err(self.error_at(
                self.end,
                format!(
                    "expected {} {context}, found the end of the declaration",
                    t.describe()
                ),
            )),
        }
    }

    fn name(&mut self, context: &str) -> PResult<(String, Span)> {
        match self.next() {
            Some((Tok::Ident(x), s)) => Ok((x, s)),
            Some((u, s)) => Err(self.error_at(
                s.start,
                format!("expected a name {context}, found {}", u.describe()),
            )),
            None => Err(self.error_at(
                self.end,
                format!("expected a name {context}, found the end of the declaration"),
            )),
        }
    }

    fn parse_clause(&mut self) -> PResult<Clause> {
        let start = self.here();
        if let Some(Tok::Reserved(w)) = self.peek()
            && w == "data"
        {
            self.pos += 1;
            return self.data_clause(start, "data").map(Clause::Data);
        }
        // `record Name … where` — a declared (nominal) record; `record {…}` is the literal and
        // cannot start a clause
        if self.peek() == Some(&Tok::KwRecord) && matches!(self.peek_at(1), Some(Tok::Ident(_))) {
            self.pos += 1;
            return self.data_clause(start, "record").map(Clause::Record);
        }
        if self.eat(&Tok::KwSymbol) {
            let (name, name_span) = self.name("after `symbol`")?;
            let bounded = matches!(self.peek(), Some(Tok::Ident(w)) if w == "≤");
            if bounded {
                self.pos += 1;
            }
            let bound = bounded.then(|| self.term()).transpose()?;
            return Ok(Clause::Symbol {
                name,
                name_span,
                bound,
            });
        }
        let sealed = self.eat(&Tok::KwSealed);
        let axiom = !sealed && self.eat(&Tok::KwAxiom);
        let (name, name_span) = self.name("starting a declaration")?;
        if !sealed && !axiom && self.eat(&Tok::Eq) {
            let body = self.term()?;
            return Ok(Clause::Def {
                name,
                body,
                span: Span {
                    start,
                    end: self.here(),
                },
            });
        }
        let level_params = self.level_params(start)?;
        let forms = match (sealed, axiom) {
            (true, _) => {
                format!("after `sealed {name}`: a sealed constant is `sealed {name} : type`")
            }
            (_, true) => format!("after `axiom {name}`: an axiom is `axiom {name} : type`"),
            _ => format!("after `{name}`: a declaration is `{name} : type` or `{name} = term`"),
        };
        self.expect(&Tok::Colon, &forms)?;
        let ty = self.term()?;
        if sealed {
            return Ok(Clause::Sealed {
                name,
                name_span,
                level_params,
                ty,
            });
        }
        if axiom {
            return Ok(Clause::Axiom {
                name,
                name_span,
                level_params,
                ty,
            });
        }
        Ok(Clause::Sig {
            name,
            level_params,
            ty,
            span: Span {
                start,
                end: self.here(),
            },
        })
    }

    /// The level parameters `{α β …}` after the name of the declaration that starts at `start`, if
    /// they are written. A declaration without any has one spelling, so empty braces are refused.
    fn level_params(&mut self, start: usize) -> PResult<Vec<String>> {
        let mut level_params = Vec::new();
        if self.eat(&Tok::LBrace) {
            while let Some(Tok::Ident(_)) = self.peek() {
                level_params.push(self.name("as a level parameter")?.0);
            }
            self.expect(&Tok::RBrace, "closing the level parameters")?;
            if level_params.is_empty() {
                return Err(self.error_at(
                    self.here(),
                    "empty level-parameter list; omit the braces".into(),
                ));
            }
            for (i, p) in level_params.iter().enumerate() {
                if level_params[..i].contains(p) {
                    return Err(self.error_at(
                        start,
                        format!("the level parameter `{p}` is declared twice"),
                    ));
                }
            }
        }
        Ok(level_params)
    }

    /// `data X {ᾱ} (p : A) … : Δ → Type ℓ where` then constructors `c : T`, each starting a line at
    /// one common indentation; deeper-indented lines continue the constructor above. The declared
    /// type is parsed as a term; `data.rs` splits it into the index telescope and the universe.
    fn data_clause(&mut self, start: usize, kw: &str) -> PResult<DataClause> {
        let mut names = vec![self.name(&format!("after `{kw}`"))?];
        while kw == "data" && self.eat(&Tok::Bar) {
            names.push(self.name("after `|` (another sort of the same declaration)")?);
        }
        let name = names
            .iter()
            .map(|(n, _)| n.as_str())
            .collect::<Vec<_>>()
            .join(" | ");
        let level_params = self.level_params(start)?;
        // parameters: (x y : A) groups until ':'
        let mut params: Vec<(String, Raw)> = Vec::new();
        while self.is_pi_binder() {
            self.pos += 1; // (
            let mut xs = Vec::new();
            while let Some(Tok::Ident(_)) = self.peek() {
                xs.push(self.name("as a parameter")?.0);
            }
            self.expect(&Tok::Colon, "in a parameter binder `(x : A)`")?;
            let a = self.term()?;
            self.expect(&Tok::RParen, "closing a parameter binder")?;
            if xs.len() > 1 {
                return Err(self.error_at(
                    self.here(),
                    "group each data parameter separately: `(x : A) (y : A)`".into(),
                ));
            }
            if let Some(x) = xs.pop() {
                params.push((x, a));
            }
        }
        self.expect(
            &Tok::Colon,
            &format!("after the parameters of `{kw} {name}`"),
        )?;
        // the declared type: any term here; `data.rs` requires it to be an index telescope ending
        // in a universe (`split_sort_type`) and says so if it is not. Then, in the per-sort form
        // `data A (ps) : T₁ | B : T₂ where`, further sorts each with their own declared type (the
        // shared form `data A | B (ps) : T where` named them all before the parameters).
        let mut sort_tys = vec![self.term()?];
        let shared_form = names.len() > 1;
        while kw == "data" && matches!(self.peek(), Some(Tok::Bar)) {
            let bar = self.here();
            self.pos += 1;
            if shared_form {
                return Err(self.error_at(
                    bar,
                    format!("`data {name} … : T | …` mixes the two forms of a mutual declaration: either name every sort before the parameters and give ONE type after the colon (`data A | B (ps) : T where`), or give each sort its own (`data A (ps) : T₁ | B : T₂ where`)"),
                ));
            }
            names.push(self.name("after `|` (another sort of the same declaration)")?);
            self.expect(
                &Tok::Colon,
                "after a further sort's name (`| B : (δ : Δ) → Type ℓ`)",
            )?;
            sort_tys.push(self.term()?);
        }
        let name = names
            .iter()
            .map(|(n, _)| n.as_str())
            .collect::<Vec<_>>()
            .join(" | ");
        match self.next() {
            Some((Tok::Reserved(w), _)) if w == "where" => {}
            Some((t, s)) => {
                return Err(self.error_at(
                    s.start,
                    format!(
                        "expected `where` after `{kw} {name} … : … Type ℓ`, found {}",
                        t.describe()
                    ),
                ));
            }
            None => {
                return Err(self.error_at(
                    self.end,
                    format!("expected `where` after `{kw} {name} … : … Type ℓ`"),
                ));
            }
        }
        // constructors: split the remaining tokens at line starts with the first one's column
        let mut cons = Vec::new();
        if self.pos < self.toks.len() {
            let lines = self.lines;
            let col_of = |off: usize| lines.line_col(off).1;
            let line_of = |off: usize| lines.line(off);
            let first = self.toks[self.pos].1.start;
            let col = col_of(first);
            if line_of(first) == line_of(start) {
                return Err(self.error_at(
                    first,
                    "put each constructor on its own line under `where`".into(),
                ));
            }
            let mut starts = vec![self.pos];
            for k in self.pos + 1..self.toks.len() {
                let (prev, here) = (self.toks[k - 1].1.start, self.toks[k].1.start);
                if line_of(here) == line_of(prev) {
                    continue;
                }
                let c = col_of(here);
                if c == col {
                    starts.push(k);
                } else if c < col {
                    return Err(self.error_at(here, "constructor lines must share one indentation; a continuation line is indented deeper".into()));
                }
            }
            starts.push(self.toks.len());
            let all = std::mem::take(&mut self.toks);
            for w in starts.windows(2) {
                let mut sub = Parser {
                    src: self.src,
                    lines: self.lines,
                    toks: all[w[0]..w[1]].to_vec(),
                    pos: 0,
                    end: all[w[1] - 1].1.end,
                    no_eq: false,
                    stack: self.stack,
                };
                let (cname, cspan) = sub.name("as a constructor name")?;
                sub.expect(
                    &Tok::Colon,
                    &format!("after the constructor name `{cname}`"),
                )?;
                let cty = sub.term()?;
                if let Some((t, s)) = sub.toks.get(sub.pos) {
                    return Err(sub.error_at(
                        s.start,
                        format!(
                            "unexpected {} after constructor `{cname}`'s type",
                            t.describe()
                        ),
                    ));
                }
                cons.push((cname, cspan, cty));
            }
            self.toks = all;
            self.pos = self.toks.len();
        }
        Ok(DataClause {
            names,
            level_params,
            params,
            sort_tys,
            cons,
            span: Span {
                start,
                end: self.end,
            },
        })
    }

    fn term(&mut self) -> PResult<Raw> {
        let start = self.here();
        if self.stack.exhausted() {
            return Err(self.too_deep(start));
        }
        let binds = matches!(self.peek(), Some(Tok::Lambda | Tok::LAngle | Tok::KwLet));
        if binds || self.is_pi_binder() {
            return self.term_that_binds(start);
        }
        let a = self.app();
        self.term_rest(a, start)
    }

    /// After the application `a` that begins a term. A nest of applications, `f (g (h …))`, has `term`, `app`,
    /// `app_rest`, `proj` and `atom` on the stack at each level. To keep their frames small, what follows the
    /// descent is out of line and takes the descent's `PResult` as it is.
    #[inline(never)]
    fn term_rest(&mut self, a: PResult<Raw>, start: usize) -> PResult<Raw> {
        let a = self.cof_rest(a?, start)?;
        if self.peek() == Some(&Tok::Times) {
            return self.sigma_rest(("_".into(), a), start);
        }
        self.arrow_rest(a, start)
    }

    /// A term that begins with `λ`, `⟨`, `let` or a binder `(x : A)`.
    #[inline(never)]
    fn term_that_binds(&mut self, start: usize) -> PResult<Raw> {
        match self.peek() {
            Some(Tok::Lambda) => {
                self.pos += 1;
                // λ [φ]. t — over a proof of φ
                if self.eat(&Tok::LBrack) {
                    let phi = self.bracketed(|p| p.cof())?;
                    self.expect(&Tok::RBrack, "closing `λ [φ]`")?;
                    self.expect(&Tok::Dot, "after `λ [φ]`")?;
                    let body = self.term()?;
                    let end = body.span().end;
                    return Ok(Raw::LamP(
                        Box::new(phi),
                        Box::new(body),
                        Span { start, end },
                    ));
                }
                // binders: x, or (i j : 𝕀), or (φ : 𝔽)
                let mut binders: Vec<(BinderSort, String, Span)> = Vec::new();
                loop {
                    match self.peek() {
                        Some(Tok::Ident(_)) => {
                            let (x, s) = self.name("as a λ binder")?;
                            binders.push((BinderSort::Term, x, s));
                        }
                        Some(Tok::LParen) => {
                            self.pos += 1;
                            let mut xs = Vec::new();
                            while let Some(Tok::Ident(_)) = self.peek() {
                                xs.push(self.name("as a λ binder")?);
                            }
                            // (an empty group would bind nothing: a dropped name would pass unseen)
                            if xs.is_empty() {
                                return Err(self.error_at(
                                    self.here(),
                                    "an annotated λ binder names at least one variable: `(i : 𝕀)`, `(φ ψ : 𝔽)`".into(),
                                ));
                            }
                            self.expect(
                                &Tok::Colon,
                                "in an annotated λ binder `(i : 𝕀)` / `(φ : 𝔽)`",
                            )?;
                            let sort = match self.next() {
                                Some((Tok::KwI, _)) => BinderSort::Interval,
                                Some((Tok::KwCof, _)) => BinderSort::Cof,
                                Some((t, s)) => {
                                    return Err(self.error_at(
                                        s.start,
                                        format!("a λ binder is annotated only with its sort, `𝕀` or `𝔽` (the type of a term binder comes from the ascription); found {}", t.describe()),
                                    ));
                                }
                                None => {
                                    return Err(
                                        self.error_at(self.end, "expected `𝕀` or `𝔽`".into())
                                    );
                                }
                            };
                            self.expect(&Tok::RParen, "closing an annotated λ binder")?;
                            for (x, s) in xs {
                                binders.push((sort, x, s));
                            }
                        }
                        _ => break,
                    }
                }
                if binders.is_empty() {
                    return Err(self.error_at(self.here(), "λ needs at least one binder".into()));
                }
                self.expect(
                    &Tok::Dot,
                    "after the λ binders (written `λ x y. body`, with a space after the dot)",
                )?;
                let mut body = self.term()?;
                let end = body.span().end;
                for (sort, x, s) in binders.into_iter().rev() {
                    body = Raw::Lam(
                        sort,
                        x,
                        Box::new(body),
                        Span {
                            start: s.start,
                            end,
                        },
                    );
                }
                Ok(body)
            }
            // ⟨i j⟩ t — path abstraction
            Some(Tok::LAngle) => {
                self.pos += 1;
                let mut binders = Vec::new();
                while let Some(Tok::Ident(_)) = self.peek() {
                    binders.push(self.name("as a path binder")?);
                }
                if binders.is_empty() {
                    return Err(self.error_at(self.here(), "⟨⟩ needs at least one binder".into()));
                }
                self.expect(&Tok::RAngle, "closing the path binders `⟨i⟩`")?;
                let mut body = self.term()?;
                let end = body.span().end;
                for (x, s) in binders.into_iter().rev() {
                    body = Raw::PLam(
                        x,
                        Box::new(body),
                        Span {
                            start: s.start,
                            end,
                        },
                    );
                }
                Ok(body)
            }
            Some(Tok::KwLet) => {
                self.pos += 1;
                let (x, _) = self.name("after `let`")?;
                self.expect(
                    &Tok::Colon,
                    "after the `let`-bound name (a `let` needs a type: `let x : A = t in u`)",
                )?;
                let a = self.with_no_eq(|p| p.term())?;
                self.expect(&Tok::Eq, "in `let x : A = t in u`")?;
                let t = self.term()?;
                self.expect(&Tok::KwIn, "in `let x : A = t in u`")?;
                let u = self.term()?;
                let end = u.span().end;
                Ok(Raw::Let(
                    x,
                    Box::new(a),
                    Box::new(t),
                    Box::new(u),
                    Span { start, end },
                ))
            }
            _ => {
                // (x y : A) (z : B) → C, or (x : A) × B — a named first component of a Σ
                let mut groups: Vec<(Vec<(String, Span)>, Raw)> = Vec::new();
                while self.is_pi_binder() {
                    groups.push(self.binder_group()?);
                }
                if self.peek() == Some(&Tok::Times) {
                    if groups.len() > 1 || groups[0].0.len() != 1 {
                        return Err(self.error_at(
                            start,
                            "each component of a `×` type is its own parenthesized binder of one name, with `×` between components: write `(a : A) × (b : B) × C`, not `(a b : A) × C` or `(a : A) (b : B) × C`".into(),
                        ));
                    }
                    let (xs, a) = groups.pop().expect("is_pi_binder held");
                    let (x, _) = xs.into_iter().next().expect("one binder");
                    return self.sigma_rest((x, a), start);
                }
                self.expect(
                    &Tok::Arrow,
                    "after binders `(x : A)` (`→` for a Π type, `×` for a positional record type)",
                )?;
                let mut cod = self.term()?;
                let end = cod.span().end;
                for (xs, a) in groups.into_iter().rev() {
                    let start = xs[0].1.start;
                    cod = if xs.len() == 1 {
                        let (x, _) = xs.into_iter().next().expect("one binder");
                        Raw::Pi(x, Box::new(a), Box::new(cod), Span { start, end })
                    } else {
                        Raw::Pis(xs, Box::new(a), Box::new(cod), Span { start, end })
                    };
                }
                Ok(cod)
            }
        }
    }

    /// After a term `a` that may be an arrow's domain: `a → B`, or just `a`.
    fn arrow_rest(&mut self, a: Raw, start: usize) -> PResult<Raw> {
        if self.eat(&Tok::Arrow) {
            let b = self.term()?;
            let end = b.span().end;
            Ok(Raw::Pi(
                "_".into(),
                Box::new(a),
                Box::new(b),
                Span { start, end },
            ))
        } else {
            Ok(a)
        }
    }

    /// `( x y : A )` — one parenthesized binder group (the caller checked [`Parser::is_pi_binder`]).
    fn binder_group(&mut self) -> PResult<(Vec<(String, Span)>, Raw)> {
        self.pos += 1; // (
        let mut xs = Vec::new();
        while let Some(Tok::Ident(_)) = self.peek() {
            xs.push(self.name("as a binder")?);
        }
        self.expect(&Tok::Colon, "in a binder `(x : A)`")?;
        let a = self.bracketed(|p| p.term())?;
        self.expect(&Tok::RParen, "closing a binder `(x : A)`")?;
        Ok((xs, a))
    }

    /// The rest of a `×` type after its first component, at a `×`: `first × c₂ × … × cₙ`, each
    /// later component `(b : B)` (naming its field for the components after it) or a plain
    /// term. `×` binds tighter than `→` and is flat: the chain is ONE record type with fields
    /// `0 … n-1` (`docs/surface-syntax.md` §1.5), a parenthesized `(B × C)`
    /// component a nested one. A following `→` takes the whole product as its domain.
    fn sigma_rest(&mut self, first: (String, Raw), start: usize) -> PResult<Raw> {
        let mut comps = vec![first];
        let mut last_named = None;
        while self.eat(&Tok::Times) {
            last_named = None;
            if self.is_pi_binder() {
                let (xs, a) = self.binder_group()?;
                if xs.len() != 1 {
                    return Err(self.error_at(
                        xs[0].1.start,
                        "each component of a `×` type binds one name: write `(a : A) × (b : A) × C`, not `(a b : A) × C`".into(),
                    ));
                }
                let (x, s) = xs.into_iter().next().expect("one binder");
                last_named = Some((x.clone(), s));
                comps.push((x, a));
            } else {
                comps.push(("_".into(), self.cof()?));
            }
        }
        // `(a : A) × (y : B) → C` reads as a function OUT OF THE PAIR whose last component
        // happens to be named — almost certainly not what was meant (a pair whose second
        // component is a function), and `y` would silently bind nothing. Refuse it.
        if let Some((y, s)) = last_named
            && self.peek() == Some(&Tok::Arrow)
        {
            return Err(self.error_at(
                s.start,
                format!("`{y}` would not be in scope after this `→`: `×` binds tighter than `→`, so this reads as a function out of the whole product; parenthesize the function type, `(a : A) × ((y : B) → C)`"),
            ));
        }
        let end = comps.last().expect("at least two").1.span().end;
        let sigma = Raw::Sigma(comps, Span { start, end });
        self.arrow_rest(sigma, start)
    }

    /// At `(`: is this `( name+ : ` — a Π binder or a named `×` component — rather than a
    /// parenthesized term?
    fn is_pi_binder(&self) -> bool {
        if self.peek() != Some(&Tok::LParen) {
            return false;
        }
        let mut k = 1;
        while let Some(Tok::Ident(_)) = self.peek_at(k) {
            k += 1;
        }
        k > 1 && self.peek_at(k) == Some(&Tok::Colon)
    }

    /// `φ ∨ ψ` over `φ ∧ ψ` over `r = s` over application. An equation is only read where a
    /// cofibration can stand — at this level — so a definition's or a `let`'s `=` is never taken
    /// for one: `let` parses its type with equations switched off ([`Parser::with_no_eq`]), and
    /// any bracket inside switches them back on ([`Parser::bracketed`]).
    fn cof(&mut self) -> PResult<Raw> {
        let start = self.here();
        let a = self.app()?;
        self.cof_rest(a, start)
    }

    /// After the application `a` that begins a `cof`.
    fn cof_rest(&mut self, a: Raw, start: usize) -> PResult<Raw> {
        let mut a = self.conj_rest(a, start)?;
        while self.eat(&Tok::Or) {
            let start_of_b = self.here();
            let b = self.app()?;
            let b = self.conj_rest(b, start_of_b)?;
            let end = b.span().end;
            a = Raw::CofOr(Box::new(a), Box::new(b), Span { start, end });
        }
        Ok(a)
    }

    /// After the application `a` that begins a `conj`.
    fn conj_rest(&mut self, a: Raw, start: usize) -> PResult<Raw> {
        let mut a = self.eqn_rest(a, start)?;
        while self.eat(&Tok::And) {
            let start_of_b = self.here();
            let b = self.app()?;
            let b = self.eqn_rest(b, start_of_b)?;
            let end = b.span().end;
            a = Raw::CofAnd(Box::new(a), Box::new(b), Span { start, end });
        }
        Ok(a)
    }

    fn with_no_eq<T>(&mut self, f: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<T> {
        let saved = std::mem::replace(&mut self.no_eq, true);
        let r = f(self);
        self.no_eq = saved;
        r
    }

    /// Inside any bracket — `( )`, `[ ]`, `⟨ ⟩` — an equation is a cofibration again even within a
    /// `let`'s type: the `=` that ends the type can only stand at the type's own bracket depth.
    fn bracketed<T>(&mut self, f: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<T> {
        let saved = std::mem::replace(&mut self.no_eq, false);
        let r = f(self);
        self.no_eq = saved;
        r
    }

    /// After the application `a` that begins an `eqn`.
    fn eqn_rest(&mut self, a: Raw, start: usize) -> PResult<Raw> {
        if !self.no_eq && self.eat(&Tok::Eq) {
            let b = self.app()?;
            let end = b.span().end;
            return Ok(Raw::CofEq(Box::new(a), Box::new(b), Span { start, end }));
        }
        Ok(a)
    }

    /// `(i. t)` — a term under one interval binder (a `coe` line, a `PathP` line).
    fn paren_binder(&mut self, context: &str) -> PResult<(String, Raw)> {
        self.expect(
            &Tok::LParen,
            &format!("{context}: a binder is written `(i. A)`"),
        )?;
        let (x, _) = self.name(&format!("as the bound interval variable {context}"))?;
        self.expect(
            &Tok::Dot,
            &format!("{context}: a binder is written `(i. A)`"),
        )?;
        let t = self.term()?;
        self.expect(&Tok::RParen, &format!("closing the binder {context}"))?;
        Ok((x, t))
    }

    /// `[ φ₁ ↦ body₁ | φ₂ ↦ body₂ | … ]` after the `[`; `body` parses one component's right side.
    fn faces<T>(&mut self, body: impl FnMut(&mut Self) -> PResult<T>) -> PResult<Vec<(Raw, T)>> {
        self.bracketed(|p| p.faces_inner(body))
    }

    fn faces_inner<T>(
        &mut self,
        mut body: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Vec<(Raw, T)>> {
        let mut out = Vec::new();
        if self.eat(&Tok::RBrack) {
            return Ok(out);
        }
        loop {
            let phi = self.cof()?;
            self.expect(&Tok::MapsTo, "after a face's cofibration (`φ ↦ …`)")?;
            let t = body(self)?;
            out.push((phi, t));
            if self.eat(&Tok::Bar) {
                continue;
            }
            self.expect(&Tok::RBrack, "closing a system `[ … ]`")?;
            return Ok(out);
        }
    }

    fn app(&mut self) -> PResult<Raw> {
        let start = self.here();
        if self.stack.exhausted() {
            return Err(self.too_deep(start));
        }
        if !self.starts_atom() {
            return self.app_of_a_keyword(start);
        }
        let head = self.head(start);
        self.app_rest(head, start)
    }

    /// The head of an application that begins with an atom.
    #[inline(never)]
    fn head(&mut self, start: usize) -> PResult<Raw> {
        let opens = self.peek() == Some(&Tok::LParen);
        let head = self.proj()?;
        // (parentheses end an application: in `(c t) u` the constructor `c` has the one field)
        let closes = matches!(
            self.toks.get(self.pos.wrapping_sub(1)),
            Some((Tok::RParen, _))
        );
        Ok(match opens && closes && self.starts_atom() {
            true => {
                let end = self.prev_end();
                Raw::Paren(Box::new(head), Span { start, end })
            }
            false => head,
        })
    }

    /// An application that begins with a keyword.
    #[inline(never)]
    fn app_of_a_keyword(&mut self, start: usize) -> PResult<Raw> {
        let f = match self.peek() {
            // `the A t` may head an application: `the (A → B) f x` applies the ascribed f to x
            Some(Tok::KwThe) => {
                self.pos += 1;
                let a = self.proj()?;
                let t = self.proj()?;
                let end = t.span().end;
                Raw::The(Box::new(a), Box::new(t), Span { start, end })
            }
            // Ext (i j. A) [φ ↦ u | …] — the binders scope over A and over the faces
            Some(Tok::KwExt) => {
                self.pos += 1;
                self.expect(&Tok::LParen, "after `Ext`: `(i j. A)`")?;
                let mut xs = Vec::new();
                while !self.eat(&Tok::Dot) {
                    let (x, _) = self.name("as a bound dimension of `Ext (i j. A)`")?;
                    xs.push(x);
                }
                if xs.is_empty() {
                    return Err(self.error_at(
                        self.here(),
                        "`Ext` binds at least one dimension: `Ext (i. A) […]`".into(),
                    ));
                }
                let a = self.term()?;
                self.expect(&Tok::RParen, "closing `Ext (i j. A)`")?;
                self.expect(
                    &Tok::LBrack,
                    "after `Ext (ī. A)`: the boundary `[φ ↦ u | …]`",
                )?;
                // (the `[` is eaten, so `bracketed` by hand: inside it an equation is a
                // cofibration again: an `Ext` in a `let`'s type, as the elaborator's artifacts
                // have them, would else read `j = 0` as the let's `=`)
                let faces = self.bracketed(|p| p.faces_inner(|p| p.term()))?;
                return Ok(Raw::Ext(
                    xs,
                    Box::new(a),
                    faces,
                    Span {
                        start,
                        end: self.prev_end(),
                    },
                ));
            }
            // PathP (i. A) a₀ a₁   |   Path A a₀ a₁
            Some(Tok::KwPathP) => {
                self.pos += 1;
                let (x, a) = self.paren_binder("after `PathP`")?;
                let a0 = self.proj()?;
                let a1 = self.proj()?;
                let end = a1.span().end;
                return Ok(Raw::PathP(
                    x,
                    Box::new(a),
                    Box::new(a0),
                    Box::new(a1),
                    Span { start, end },
                ));
            }
            Some(Tok::KwPath) => {
                self.pos += 1;
                let a = self.proj()?;
                let a0 = self.proj()?;
                let a1 = self.proj()?;
                let end = a1.span().end;
                return Ok(Raw::PathP(
                    "_".into(),
                    Box::new(a),
                    Box::new(a0),
                    Box::new(a1),
                    Span { start, end },
                ));
            }
            // coe r s (i. A) t
            Some(Tok::KwCoe) => {
                self.pos += 1;
                let r = self.proj()?;
                let s = self.proj()?;
                let (x, a) = self.paren_binder("after `coe r s`")?;
                let t = self.proj()?;
                let end = t.span().end;
                Raw::Coe(
                    Box::new(r),
                    Box::new(s),
                    x,
                    Box::new(a),
                    Box::new(t),
                    Span { start, end },
                )
            }
            // fcoe r s (z. X ps ē) t — like coe
            Some(Tok::KwFCoe) => {
                self.pos += 1;
                let r = self.proj()?;
                let s = self.proj()?;
                let (x, a) = self.paren_binder("after `fcoe r s`")?;
                let t = self.proj()?;
                let end = t.span().end;
                Raw::FCoe(
                    Box::new(r),
                    Box::new(s),
                    x,
                    Box::new(a),
                    Box::new(t),
                    Span { start, end },
                )
            }
            // tcoe r s (z. X ps) ⟨e₁, …, eₙ⟩ t
            Some(Tok::KwTCoe) => {
                self.pos += 1;
                let r = self.proj()?;
                let s = self.proj()?;
                let (x, a) = self.paren_binder("after `tcoe r s`")?;
                self.expect(
                    &Tok::LAngle,
                    "after `tcoe r s (z. X ps)`: the argument's index tuple `⟨e₁, …⟩`",
                )?;
                let es = self.bracketed(|p| {
                    let mut es = Vec::new();
                    if p.peek() != Some(&Tok::RAngle) {
                        es.push(p.term()?);
                        while p.eat(&Tok::Comma) {
                            es.push(p.term()?);
                        }
                    }
                    Ok(es)
                })?;
                self.expect(&Tok::RAngle, "closing the index tuple of `tcoe`")?;
                let t = self.proj()?;
                let end = t.span().end;
                Raw::TCoe(
                    Box::new(r),
                    Box::new(s),
                    x,
                    Box::new(a),
                    es,
                    Box::new(t),
                    Span { start, end },
                )
            }
            // hcom r s A [φ ↦ i. t | …] b
            Some(Tok::KwHCom) => {
                self.pos += 1;
                let r = self.proj()?;
                let s = self.proj()?;
                let a = self.proj()?;
                self.expect(
                    &Tok::LBrack,
                    "after `hcom r s A`: the tubes `[φ ↦ i. t | …]`",
                )?;
                let tubes = self.faces(|p| {
                    let (x, _) = p.name("as a tube's bound interval variable (`φ ↦ i. t`)")?;
                    p.expect(&Tok::Dot, "after a tube's binder (`φ ↦ i. t`)")?;
                    let t = p.term()?;
                    Ok((x, t))
                })?;
                let tubes = tubes.into_iter().map(|(phi, (x, t))| (phi, x, t)).collect();
                let cap = self.proj()?;
                let end = cap.span().end;
                Raw::HCom(
                    Box::new(r),
                    Box::new(s),
                    Box::new(a),
                    tubes,
                    Box::new(cap),
                    Span { start, end },
                )
            }
            Some(Tok::KwInS) => {
                self.pos += 1;
                let t = self.proj()?;
                let end = t.span().end;
                Raw::InS(Box::new(t), Span { start, end })
            }
            // the universe (docs/kernel/universe.md): V r A B e | vin r A B e u v | vproj r A B e t
            Some(Tok::KwV) => {
                self.pos += 1;
                let (a, b, c, d) = (self.proj()?, self.proj()?, self.proj()?, self.proj()?);
                let span = Span {
                    start,
                    end: d.span().end,
                };
                let (a, b, c, d) = (Box::new(a), Box::new(b), Box::new(c), Box::new(d));
                Raw::V(a, b, c, d, span)
            }
            Some(Tok::KwVIn) => {
                self.pos += 1;
                let mut parts = Vec::with_capacity(6);
                for _ in 0..6 {
                    parts.push(self.proj()?);
                }
                let span = Span {
                    start,
                    end: parts[5].span().end,
                };
                Raw::VIn(parts, span)
            }
            Some(Tok::KwVProj) => {
                self.pos += 1;
                let mut parts = Vec::with_capacity(5);
                for _ in 0..5 {
                    parts.push(self.proj()?);
                }
                let span = Span {
                    start,
                    end: parts[4].span().end,
                };
                Raw::VProj(parts, span)
            }
            // box r s A [φ ↦ (i. B) u | …] a   |   cap r s A [φ ↦ i. B | …] t
            Some(Tok::KwBox) => {
                self.pos += 1;
                let (r, s, cap_ty) = (self.proj()?, self.proj()?, self.proj()?);
                self.expect(
                    &Tok::LBrack,
                    "after `box r s A`: the sides `[φ ↦ (i. B) u | …]`",
                )?;
                let sides = self.faces(|p| {
                    let (x, b) = p.paren_binder("in a box's side `φ ↦ (i. B) u`: its tube")?;
                    let u = p.proj()?;
                    Ok((x, b, u))
                })?;
                let sides = sides
                    .into_iter()
                    .map(|(phi, (x, b, u))| (phi, x, b, u))
                    .collect();
                let a = self.proj()?;
                let span = Span {
                    start,
                    end: a.span().end,
                };
                Raw::Box(
                    Box::new(r),
                    Box::new(s),
                    Box::new(cap_ty),
                    sides,
                    Box::new(a),
                    span,
                )
            }
            Some(Tok::KwCap) => {
                self.pos += 1;
                let (r, s, cap_ty) = (self.proj()?, self.proj()?, self.proj()?);
                self.expect(
                    &Tok::LBrack,
                    "after `cap r s A`: the type's tubes `[φ ↦ i. B | …]`",
                )?;
                let tubes = self.faces(|p| {
                    let (x, _) = p.name("as a tube's bound interval variable (`φ ↦ i. B`)")?;
                    p.expect(&Tok::Dot, "after a tube's binder (`φ ↦ i. B`)")?;
                    Ok((x, p.term()?))
                })?;
                let tubes = tubes.into_iter().map(|(phi, (x, t))| (phi, x, t)).collect();
                let t = self.proj()?;
                let span = Span {
                    start,
                    end: t.span().end,
                };
                Raw::Cap(
                    Box::new(r),
                    Box::new(s),
                    Box::new(cap_ty),
                    tubes,
                    Box::new(t),
                    span,
                )
            }
            // out_s t. Nothing is written after t.
            Some(Tok::KwOutS) => {
                self.pos += 1;
                let t = self.proj()?;
                Raw::OutS(
                    Box::new(t),
                    Span {
                        start,
                        end: self.prev_end(),
                    },
                )
            }
            // Sub A [φ ↦ u]
            Some(Tok::KwSub) => {
                self.pos += 1;
                let a = self.proj()?;
                self.expect(&Tok::LBrack, "after `Sub A`: the boundary `[φ ↦ u]`")?;
                let (phi, u) = self.bracketed(|p| {
                    let phi = p.cof()?;
                    p.expect(&Tok::MapsTo, "in `Sub A [φ ↦ u]`")?;
                    Ok((phi, p.term()?))
                })?;
                self.expect(&Tok::RBrack, "closing `Sub A [φ ↦ u]`")?;
                return Ok(Raw::SubTy(
                    Box::new(a),
                    Box::new(phi),
                    Box::new(u),
                    Span {
                        start,
                        end: self.prev_end(),
                    },
                ));
            }
            // `Υ c` is never a function either
            Some(Tok::KwSym) => {
                self.pos += 1;
                let (c, at) = self.name("after `Υ` (the definition whose symbol it is)")?;
                let end = at.end;
                return Ok(Raw::CofSym(c, at, Span { start, end }));
            }
            // `Type ℓ` is never a function, so it ends the application
            Some(Tok::KwType) => {
                self.pos += 1;
                let l = self.level_atom()?;
                return Ok(Raw::Type(
                    l,
                    Span {
                        start,
                        end: self.prev_end(),
                    },
                ));
            }
            Some(Tok::Lit(..)) => match self.next() {
                Some((Tok::Lit(it), span)) => Raw::Lit(it, span),
                _ => unreachable!("peeked above"),
            },
            // (no term begins here, and `atom` says so)
            _ => self.atom()?,
        };
        self.app_rest(Ok(f), start)
    }

    /// The arguments after the head `f`.
    #[inline(never)]
    fn app_rest(&mut self, mut f: PResult<Raw>, start: usize) -> PResult<Raw> {
        while f.is_ok() {
            if self.starts_atom() {
                let x = self.proj();
                f = applied(f, x, start);
            } else if self.eat(&Tok::At) {
                f = self.at_dimensions(f, start);
            } else {
                break;
            }
        }
        f
    }

    /// `e @ r …`, after the `@`. It binds looser than application, as in cubical Agda's `p x i`. Every atom after `@` is
    /// a dimension, and nothing is written after them.
    #[inline(never)]
    fn at_dimensions(&mut self, e: PResult<Raw>, start: usize) -> PResult<Raw> {
        let e = e?;
        let mut dims = vec![self.atom()?];
        while self.starts_atom() {
            dims.push(self.atom()?);
        }
        let end = self.prev_end();
        Ok(Raw::ExtApp(Box::new(e), dims, Span { start, end }))
    }

    /// A record field name: an identifier, or a numeral (the elaborator's anonymous Σ-types are
    /// records with fields `0`, `1`, …; `t.0` projects them).
    fn field_name(&mut self) -> PResult<(String, Span)> {
        if let Some((Tok::Num(n), s)) = self.toks.get(self.pos).cloned() {
            self.pos += 1;
            return Ok((n.to_string(), s));
        }
        self.name("as a record field")
    }

    fn prev_end(&self) -> usize {
        self.toks
            .get(self.pos.wrapping_sub(1))
            .map_or(self.end, |(_, s)| s.end)
    }

    fn starts_atom(&self) -> bool {
        matches!(
            self.peek(),
            Some(
                Tok::Ident(_)
                    | Tok::Marked(..)
                    | Tok::Hole
                    | Tok::LParen
                    | Tok::LBrace
                    | Tok::KwRecord
                    | Tok::LBrack
                    | Tok::Num(_)
                    | Tok::KwI
                    | Tok::KwCof
                    | Tok::Top
                    | Tok::Bot
                    | Tok::Star
            )
        ) || matches!(self.peek(), Some(Tok::Reserved(w)) if w == "elim")
    }

    fn proj(&mut self) -> PResult<Raw> {
        let start = self.here();
        let in_parentheses = self.peek() == Some(&Tok::LParen);
        let t = self.atom();
        self.proj_rest(t, in_parentheses, start)
    }

    /// The projections after the atom `t`.
    #[inline(never)]
    fn proj_rest(
        &mut self,
        t: PResult<Raw>,
        mut in_parentheses: bool,
        start: usize,
    ) -> PResult<Raw> {
        let mut t = t?;
        // (level arguments stand after the one label that follows a name, `X.c {ℓ̄}`. Elsewhere a `{` begins an argument, a record type)
        let mut after_a_name = !in_parentheses && matches!(t, Raw::Var(..));
        loop {
            match self.peek() {
                Some(Tok::Proj(f)) => {
                    let f = f.clone();
                    // (`(x).f` is a projection, whatever `x` means)
                    if std::mem::take(&mut in_parentheses) {
                        let end = self.prev_end();
                        t = Raw::Paren(Box::new(t), Span { start, end });
                    }
                    self.pos += 1;
                    // `X.c {ℓ̄}`: a path constructor written by its sort takes its declaration's
                    // level arguments (the scope checker refuses them on a real projection)
                    let levels = if std::mem::take(&mut after_a_name) && self.level_args_follow() {
                        self.level_args()?
                    } else {
                        Vec::new()
                    };
                    t = Raw::Proj(
                        Box::new(t),
                        f,
                        levels,
                        Span {
                            start,
                            end: self.prev_end(),
                        },
                    );
                }
                _ => return Ok(t),
            }
        }
    }

    /// Whether level arguments `{ℓ, …}` follow: a `{` not followed by `name :` (a record type)
    /// nor by `}` (`{}` is the zero-field record type; level arguments are at least one).
    fn level_args_follow(&self) -> bool {
        self.peek() == Some(&Tok::LBrace)
            && self.peek_at(1) != Some(&Tok::RBrace)
            && !(matches!(self.peek_at(1), Some(Tok::Ident(_) | Tok::Num(_)))
                && self.peek_at(2) == Some(&Tok::Colon))
    }

    /// `{ℓ, …}`, the `{` having been seen to follow ([`Parser::level_args_follow`]).
    fn level_args(&mut self) -> PResult<Vec<RawLevel>> {
        self.pos += 1;
        let mut ls = vec![self.level()?];
        while self.eat(&Tok::Comma) {
            ls.push(self.level()?);
        }
        self.expect(&Tok::RBrace, "closing the level arguments")?;
        Ok(ls)
    }

    /// A name in a term's place, with its mark: alone, or with level arguments.
    fn named(&mut self, x: String, past: u32, s: Span) -> PResult<Raw> {
        if !self.level_args_follow() {
            return Ok(Raw::Var(x, past, s));
        }
        let (ls, start) = (self.level_args()?, s.start);
        let end = self.prev_end();
        Ok(Raw::Inst(x, past, ls, Span { start, end }))
    }

    fn atom(&mut self) -> PResult<Raw> {
        let start = self.here();
        // probed here too: `[ φ ]` nests atom → cof → atom without passing `term`
        if self.stack.exhausted() {
            return Err(self.too_deep(start));
        }
        if !self.eat(&Tok::LParen) {
            return self.atom_with_no_parenthesis(start);
        }
        let t = self.bracketed(|p| p.term());
        self.parenthesis_closed(t)
    }

    #[inline(never)]
    fn parenthesis_closed(&mut self, t: PResult<Raw>) -> PResult<Raw> {
        let t = t?;
        self.expect(&Tok::RParen, "closing a parenthesis")?;
        Ok(t)
    }

    #[inline(never)]
    fn atom_with_no_parenthesis(&mut self, start: usize) -> PResult<Raw> {
        match self.next() {
            Some((Tok::Ident(x), s)) => self.named(x, 0, s),
            Some((Tok::Marked(x, k), s)) => self.named(x, k, s),
            Some((Tok::Hole, s)) => Ok(Raw::Hole(s)),
            Some((Tok::KwI, s)) => Ok(Raw::I(s)),
            Some((Tok::KwCof, s)) => Ok(Raw::CofTy(s)),
            Some((Tok::Top, s)) => Ok(Raw::CofTop(s)),
            Some((Tok::Bot, s)) => Ok(Raw::CofBot(s)),
            Some((Tok::Star, s)) => Ok(Raw::Star(s)),
            Some((Tok::Num(0), s)) => Ok(Raw::I0(s)),
            Some((Tok::Num(1), s)) => Ok(Raw::I1(s)),
            Some((Tok::Num(n), s)) => Err(self.error_at(
                s.start,
                format!("the number {n} is not a term (only the interval's endpoints 0 and 1 are)"),
            )),
            // [ φ ] — the proof type — or [ φ ↦ t | … ] — a partial element by cases
            Some((Tok::LBrack, _)) => self.bracketed(|p| p.bracket_atom(start)),
            Some((Tok::Reserved(w), _)) if w == "elim" => {
                let (x, _) = self.name("after `elim` (the sort to eliminate)")?;
                let mut ls = Vec::new();
                if self.eat(&Tok::LBrace) {
                    ls.push(self.level()?);
                    while self.eat(&Tok::Comma) {
                        ls.push(self.level()?);
                    }
                    self.expect(&Tok::RBrace, "closing the eliminator's level arguments")?;
                }
                Ok(Raw::Elim(
                    x,
                    ls,
                    Span {
                        start,
                        end: self.prev_end(),
                    },
                ))
            }
            Some((Tok::LBrace, _)) => {
                // `{}` is the zero-field record type (a unit type with η, core.md)
                let mut fields = Vec::new();
                if self.peek() != Some(&Tok::RBrace) {
                    loop {
                        let (f, _) = self.field_name()?;
                        self.expect(
                            &Tok::Colon,
                            "after a field name in a record type `{f : A; …}`",
                        )?;
                        fields.push((f, self.bracketed(|p| p.term())?));
                        if !self.eat(&Tok::Semi) {
                            break;
                        }
                    }
                }
                self.expect(&Tok::RBrace, "closing a record type")?;
                Ok(Raw::RecTy(
                    fields,
                    Span {
                        start,
                        end: self.prev_end(),
                    },
                ))
            }
            Some((Tok::KwRecord, _)) => {
                self.expect(&Tok::LBrace, "after `record`")?;
                // `record {}` is the empty tuple, the zero-field record type's element
                let mut fields = Vec::new();
                if self.peek() != Some(&Tok::RBrace) {
                    loop {
                        let (f, _) = self.field_name()?;
                        self.expect(
                            &Tok::Eq,
                            "after a field name in a record literal `record {f = t; …}`",
                        )?;
                        fields.push((f, self.term()?));
                        if !self.eat(&Tok::Semi) {
                            break;
                        }
                    }
                }
                self.expect(&Tok::RBrace, "closing a record literal")?;
                Ok(Raw::Rec(
                    fields,
                    Span {
                        start,
                        end: self.prev_end(),
                    },
                ))
            }
            Some((Tok::KwType, s)) => Err(self.error_at(
                s.start,
                "`Type ℓ` in argument position needs parentheses: `(Type ℓ)`".into(),
            )),
            Some((t, s)) => {
                Err(self.error_at(s.start, format!("expected a term, found {}", t.describe())))
            }
            None => Err(self.error_at(
                self.end,
                "expected a term, found the end of the declaration".into(),
            )),
        }
    }

    /// After `[`: `[]`, `[ φ ]` or `[ φ ↦ t | … ]` (the bracket was consumed; `start` is its offset).
    fn bracket_atom(&mut self, start: usize) -> PResult<Raw> {
        if self.eat(&Tok::RBrack) {
            return Ok(Raw::Sys(
                Vec::new(),
                Span {
                    start,
                    end: self.prev_end(),
                },
            ));
        }
        let phi = self.cof()?;
        if self.eat(&Tok::RBrack) {
            return Ok(Raw::PrfTy(
                Box::new(phi),
                Span {
                    start,
                    end: self.prev_end(),
                },
            ));
        }
        self.expect(&Tok::MapsTo, "in `[φ]` or `[φ ↦ t | …]`")?;
        let first = self.term()?;
        let mut comps = vec![(phi, first)];
        if self.eat(&Tok::Bar) {
            // (`faces` takes an empty list, for `[ ]`; after a bar a face must stand)
            if self.peek() == Some(&Tok::RBrack) {
                return Err(self.error_at(
                    self.here(),
                    "a face `φ ↦ t` is expected after `|`: a system has no trailing bar".into(),
                ));
            }
            comps.extend(self.faces(|p| p.term())?);
        } else {
            self.expect(&Tok::RBrack, "closing a system `[ … ]`")?;
        }
        Ok(Raw::Sys(
            comps,
            Span {
                start,
                end: self.prev_end(),
            },
        ))
    }

    fn level(&mut self) -> PResult<RawLevel> {
        // a parenthesized level nests level → level_atom → level
        if self.stack.exhausted() {
            return Err(self.too_deep(self.here()));
        }
        let mut l = self.level_atom()?;
        if self.eat(&Tok::Plus) {
            match self.next() {
                Some((Tok::Num(n), _)) => l = RawLevel::Plus(Box::new(l), n),
                Some((t, s)) => {
                    return Err(self.error_at(
                        s.start,
                        format!(
                            "expected a number after `+` in a level, found {}",
                            t.describe()
                        ),
                    ));
                }
                None => {
                    return Err(
                        self.error_at(self.end, "expected a number after `+` in a level".into())
                    );
                }
            }
        }
        if self.eat(&Tok::Max) {
            let r = self.level()?;
            l = RawLevel::Max(Box::new(l), Box::new(r));
        }
        Ok(l)
    }

    fn level_atom(&mut self) -> PResult<RawLevel> {
        match self.next() {
            Some((Tok::Num(n), _)) => Ok(RawLevel::Num(n)),
            Some((Tok::Ident(x), s)) => Ok(RawLevel::Var(x, s)),
            Some((Tok::LParen, _)) => {
                let l = self.level()?;
                self.expect(&Tok::RParen, "closing a parenthesized level")?;
                Ok(l)
            }
            Some((t, s)) => Err(self.error_at(
                s.start,
                format!("expected a universe level, found {}", t.describe()),
            )),
            None => Err(self.error_at(self.end, "expected a universe level".into())),
        }
    }
}
