// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Agda's reflected syntax as the dump delivers it (Agda.Builtin.Reflection's Term, Pattern,
//! Clause, Definition, restricted to what agda/Agda2Antt.agda renders), and its decoding
//! from S-expressions.

use crate::sexp::Sexp;
use std::fmt;
use std::rc::Rc;

/// A qualified Agda name with its internal identity. Equality and hashing are by identity
/// (index, module hash); 'text' is what primShowQName printed.
#[derive(Clone, Debug)]
pub struct QName {
    pub text: Rc<str>,
    pub idx: u64,
    pub module_hash: u64,
}

impl PartialEq for QName {
    fn eq(&self, o: &Self) -> bool {
        self.idx == o.idx && self.module_hash == o.module_hash
    }
}
impl Eq for QName {}
impl std::hash::Hash for QName {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.idx.hash(h);
        self.module_hash.hash(h);
    }
}
impl PartialOrd for QName {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for QName {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        (&*self.text, self.idx, self.module_hash).cmp(&(&*o.text, o.idx, o.module_hash))
    }
}
impl fmt::Display for QName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Visible,
    Hidden,
    Instance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArgInfo {
    pub visibility: Visibility,
    pub relevant: bool,
    /// quantity-ω (true) or quantity-0 (false)
    pub omega: bool,
}

impl ArgInfo {
    /// What Agda's mark on a binder or a field says, if it has one, and what leaving it out would
    /// do. antt has neither mark: what has one is printed as a hole (README, "Translation rules").
    pub fn mark(&self) -> Option<&'static str> {
        match (self.relevant, self.omega) {
            (false, _) => Some(
                "irrelevant ('.') in Agda, where any two values at that place count as equal: antt has no such mark, and without it the type is another type. A hand-written override can supply what stands for it (tools/agda2antt/README.md, \"The port tree\")",
            ),
            (true, false) => Some(
                "erased ('@0') in Agda: antt has no such mark, and without it what Agda forbids of an erased thing is allowed. If the mark is no part of what is stated, take it out of the Agda source, or the flag that puts it there (--erase-record-parameters)",
            ),
            (true, true) => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg<T> {
    pub info: ArgInfo,
    pub value: T,
}

/// Decoded faithfully; the emitter reads some variants only through Debug (in hole texts).
#[allow(dead_code)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sort {
    Set(Rc<Term>),
    Lit(u64),
    Prop(Rc<Term>),
    PropLit(u64),
    Inf(u64),
    Unknown,
}

/// Decoded faithfully; most literal kinds are reported, not translated.
#[allow(dead_code)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Literal {
    Nat(u64),
    Word64(u64),
    Float(String),
    Char(String),
    String(String),
    Name(QName),
    Meta(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Var(usize, Vec<Arg<Rc<Term>>>),
    Con(QName, Vec<Arg<Rc<Term>>>),
    Def(QName, Vec<Arg<Rc<Term>>>),
    Lam(Visibility, String, Rc<Term>),
    PatLam(Vec<Clause>, Vec<Arg<Rc<Term>>>),
    Pi(Arg<Rc<Term>>, String, Rc<Term>),
    Sort(Sort),
    Lit(Literal),
    Meta(String, Vec<Arg<Rc<Term>>>),
    Unknown,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pattern {
    Con(QName, Vec<Arg<Pattern>>),
    Dot(Rc<Term>),
    Var(usize),
    Lit(Literal),
    Proj(QName),
    Absurd(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub name: String,
    pub ty: Rc<Term>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    pub tel: Vec<Binder>,
    pub pats: Vec<Arg<Pattern>>,
    /// None for an absurd clause.
    pub body: Option<Rc<Term>>,
}

impl Clause {
    /// Whether the clause binds exactly the first binders of its function's type, by plain
    /// variables, in order.
    pub fn binds_leading_binders(&self) -> bool {
        let p = self.pats.len();
        self.tel.len() == p
            && (self.pats.iter().enumerate()).all(|(j, a)| a.value == Pattern::Var(p - 1 - j))
    }
}

#[derive(Clone, Debug)]
pub enum Defn {
    Function(Vec<Clause>),
    Data {
        pars: usize,
        cons: Vec<QName>,
    },
    Record {
        con: QName,
        fields: Vec<Arg<QName>>,
    },
    /// A constructor, with the data type (or record) it belongs to.
    DataCons {
        data: QName,
        erased: bool,
    },
    Axiom,
    Prim,
    /// getType/getDefinition failed inside Agda (reported, not fatal).
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Assoc {
    Left,
    Right,
    Non,
}

/// Dumped for a future infix printer; applications are printed prefix today.
#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct Fixity {
    pub assoc: Assoc,
    /// None = Agda's 'unrelated' (no declared precedence).
    pub prec: Option<f64>,
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub name: QName,
    pub ty: Rc<Term>,
    pub defn: Defn,
    #[allow(dead_code)]
    pub fixity: Fixity,
    pub principal: Principal,
}

/// Which argument of a function Agda treats it as a projection of (Agda2Antt.agda 'rprincipal').
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Principal {
    /// the dump is older than this record
    NotSaid,
    /// Agda would not elaborate the function's bare name
    Unknown,
    None,
    /// counted from 0 among the binders of the function's type
    At(usize),
}

#[derive(Debug)]
pub struct DecodeError(pub String);

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "dump decode error: {}", self.0)
    }
}
impl std::error::Error for DecodeError {}

type R<T> = Result<T, DecodeError>;

fn bad(what: &str, s: &Sexp) -> DecodeError {
    let shown = format!("{s:?}");
    // cut at a character boundary: names and strings in a dump are full of non-ASCII
    let shown = match shown.char_indices().nth(200) {
        Some((at, _)) => format!("{}...", &shown[..at]),
        None => shown,
    };
    DecodeError(format!("expected {what}, found {shown}"))
}

fn list<'a>(s: &'a Sexp, tag: &str) -> R<&'a [Sexp]> {
    match s.as_list() {
        Some(items) if items.first().and_then(Sexp::as_atom) == Some(tag) => Ok(&items[1..]),
        _ => Err(bad(&format!("({tag} ...)"), s)),
    }
}

fn atom(s: &Sexp) -> R<&str> {
    s.as_atom().ok_or_else(|| bad("an atom", s))
}

fn num(s: &Sexp) -> R<u64> {
    atom(s)?.parse().map_err(|_| bad("a number", s))
}

fn string(s: &Sexp) -> R<String> {
    match s {
        Sexp::Str(x) => Ok(x.clone()),
        _ => Err(bad("a string", s)),
    }
}

pub(crate) fn qname(s: &Sexp) -> R<QName> {
    match s {
        Sexp::Name(t, i, m) => Ok(QName {
            text: t.as_str().into(),
            idx: *i,
            module_hash: *m,
        }),
        _ => Err(bad("a [name]", s)),
    }
}

fn arg_info(s: &Sexp) -> R<ArgInfo> {
    let a = atom(s)?;
    let mut cs = a.chars();
    let (Some(v), Some(r), Some(q), None) = (cs.next(), cs.next(), cs.next(), cs.next()) else {
        return Err(bad("arg info (three letters)", s));
    };
    let visibility = match v {
        'v' => Visibility::Visible,
        'h' => Visibility::Hidden,
        'i' => Visibility::Instance,
        _ => return Err(bad("visibility", s)),
    };
    Ok(ArgInfo {
        visibility,
        relevant: r == 'r',
        omega: q == 'w',
    })
}

fn args(items: &[Sexp]) -> R<Vec<Arg<Rc<Term>>>> {
    items
        .iter()
        .map(|s| {
            let a = list(s, "arg")?;
            if a.len() != 2 {
                return Err(bad("(arg info term)", s));
            }
            Ok(Arg {
                info: arg_info(&a[0])?,
                value: Rc::new(term(&a[1])?),
            })
        })
        .collect()
}

fn literal(s: &Sexp) -> R<Literal> {
    let items = s.as_list().ok_or_else(|| bad("a literal", s))?;
    let tag = items
        .first()
        .and_then(Sexp::as_atom)
        .ok_or_else(|| bad("a literal", s))?;
    let x = items.get(1).ok_or_else(|| bad("a literal payload", s))?;
    Ok(match tag {
        "nat" => Literal::Nat(num(x)?),
        "w64" => Literal::Word64(num(x)?),
        "float" => Literal::Float(string(x)?),
        "char" => Literal::Char(atom(x).map(str::to_string).or_else(|_| string(x))?),
        "string" => Literal::String(string(x)?),
        "qname" => Literal::Name(qname(x)?),
        "lmeta" => Literal::Meta(string(x)?),
        _ => return Err(bad("a literal tag", s)),
    })
}

fn sort(s: &Sexp) -> R<Sort> {
    if s.as_atom() == Some("(sunknown)") {
        return Ok(Sort::Unknown);
    }
    let items = s.as_list().ok_or_else(|| bad("a sort", s))?;
    if items.len() == 1 && items[0].as_atom() == Some("sunknown") {
        return Ok(Sort::Unknown);
    }
    let tag = items
        .first()
        .and_then(Sexp::as_atom)
        .ok_or_else(|| bad("a sort", s))?;
    let x = items.get(1).ok_or_else(|| bad("a sort payload", s))?;
    Ok(match tag {
        "set" => Sort::Set(Rc::new(term(x)?)),
        "slit" => Sort::Lit(num(x)?),
        "prop" => Sort::Prop(Rc::new(term(x)?)),
        "plit" => Sort::PropLit(num(x)?),
        "inf" => Sort::Inf(num(x)?),
        _ => return Err(bad("a sort tag", s)),
    })
}

pub fn term(s: &Sexp) -> R<Term> {
    let items = s.as_list().ok_or_else(|| bad("a term", s))?;
    let tag = items
        .first()
        .and_then(Sexp::as_atom)
        .ok_or_else(|| bad("a term", s))?;
    let rest = &items[1..];
    Ok(match tag {
        "var" => Term::Var(num(&rest[0])? as usize, args(&rest[1..])?),
        "con" => Term::Con(qname(&rest[0])?, args(&rest[1..])?),
        "def" => Term::Def(qname(&rest[0])?, args(&rest[1..])?),
        "lam" => {
            let v = arg_info(&Sexp::Atom(format!("{}rw", atom(&rest[0])?)))?.visibility;
            Term::Lam(v, string(&rest[1])?, Rc::new(term(&rest[2])?))
        }
        "plam" => Term::PatLam(clauses(list(&rest[0], "clauses")?)?, args(&rest[1..])?),
        "pi" => Term::Pi(
            Arg {
                info: arg_info(&rest[0])?,
                value: Rc::new(term(&rest[2])?),
            },
            string(&rest[1])?,
            Rc::new(term(&rest[3])?),
        ),
        "sort" => Term::Sort(sort(&rest[0])?),
        "lit" => Term::Lit(literal(&rest[0])?),
        "meta" => Term::Meta(string(&rest[0])?, args(&rest[1..])?),
        "unknown" => Term::Unknown,
        _ => return Err(bad("a term tag", s)),
    })
}

fn pattern(s: &Sexp) -> R<Pattern> {
    let items = s.as_list().ok_or_else(|| bad("a pattern", s))?;
    let tag = items
        .first()
        .and_then(Sexp::as_atom)
        .ok_or_else(|| bad("a pattern", s))?;
    let rest = &items[1..];
    Ok(match tag {
        "pcon" => Pattern::Con(qname(&rest[0])?, arg_patterns(&rest[1..])?),
        "pdot" => Pattern::Dot(Rc::new(term(&rest[0])?)),
        "pvar" => Pattern::Var(num(&rest[0])? as usize),
        "plit" => Pattern::Lit(literal(&rest[0])?),
        "pproj" => Pattern::Proj(qname(&rest[0])?),
        "pabsurd" => Pattern::Absurd(num(&rest[0])? as usize),
        _ => return Err(bad("a pattern tag", s)),
    })
}

fn arg_patterns(items: &[Sexp]) -> R<Vec<Arg<Pattern>>> {
    items
        .iter()
        .map(|s| {
            let a = list(s, "arg")?;
            Ok(Arg {
                info: arg_info(&a[0])?,
                value: pattern(&a[1])?,
            })
        })
        .collect()
}

fn telescope(items: &[Sexp]) -> R<Vec<Binder>> {
    items
        .iter()
        .map(|s| {
            let b = list(s, "b")?;
            // b[1] is the binder's arg-info; visibility is recoverable from the patterns
            arg_info(&b[1])?;
            Ok(Binder {
                name: string(&b[0])?,
                ty: Rc::new(term(&b[2])?),
            })
        })
        .collect()
}

fn clauses(items: &[Sexp]) -> R<Vec<Clause>> {
    items
        .iter()
        .map(|s| {
            let t = s.tag().ok_or_else(|| bad("a clause", s))?;
            let rest = &s.as_list().unwrap()[1..];
            let tel = telescope(list(&rest[0], "tel")?)?;
            let pats = arg_patterns(list(&rest[1], "pats")?)?;
            match t {
                "clause" => Ok(Clause {
                    tel,
                    pats,
                    body: Some(Rc::new(term(&rest[2])?)),
                }),
                "absurd-clause" => Ok(Clause {
                    tel,
                    pats,
                    body: None,
                }),
                _ => Err(bad("clause or absurd-clause", s)),
            }
        })
        .collect()
}

fn defn(s: &Sexp) -> R<Defn> {
    match s.tag() {
        Some("function") => Ok(Defn::Function(clauses(&s.as_list().unwrap()[1..])?)),
        Some("data") => {
            let rest = &s.as_list().unwrap()[1..];
            Ok(Defn::Data {
                pars: num(&rest[0])? as usize,
                cons: rest[1..].iter().map(qname).collect::<R<_>>()?,
            })
        }
        Some("record") => {
            let rest = &s.as_list().unwrap()[1..];
            let fields = rest[1..]
                .iter()
                .map(|f| {
                    let f = list(f, "field")?;
                    Ok(Arg {
                        info: arg_info(&f[0])?,
                        value: qname(&f[1])?,
                    })
                })
                .collect::<R<_>>()?;
            Ok(Defn::Record {
                con: qname(&rest[0])?,
                fields,
            })
        }
        Some("data-cons") => {
            let rest = &s.as_list().unwrap()[1..];
            Ok(Defn::DataCons {
                data: qname(&rest[0])?,
                erased: atom(&rest[1])? == "0",
            })
        }
        Some("axiom") => Ok(Defn::Axiom),
        Some("prim") => Ok(Defn::Prim),
        Some("error") => Ok(Defn::Error),
        _ => Err(bad("a definition", s)),
    }
}

fn fixity(s: &Sexp) -> R<Fixity> {
    let f = list(s, "fixity")?;
    let assoc = match atom(&f[0])? {
        "left" => Assoc::Left,
        "right" => Assoc::Right,
        "non" => Assoc::Non,
        _ => return Err(bad("an associativity", s)),
    };
    let prec = match &f[1] {
        Sexp::Atom(a) if a == "unrelated" => None,
        Sexp::Str(x) => Some(x.parse::<f64>().map_err(|_| bad("a precedence", s))?),
        other => return Err(bad("a precedence", other)),
    };
    Ok(Fixity { assoc, prec })
}

/// Decode one '(entry ...)' record. An '(entry [name] (error))' record decodes to an entry with
/// 'Defn::Error' and an 'Unknown' type.
pub fn entry(s: &Sexp) -> R<Entry> {
    let e = list(s, "entry")?;
    let name = qname(&e[0])?;
    if e.len() == 2 && e[1].as_atom() == Some("(error)")
        || e.get(1).and_then(Sexp::tag) == Some("error")
    {
        return Ok(Entry {
            name,
            ty: Rc::new(Term::Unknown),
            defn: Defn::Error,
            fixity: Fixity {
                assoc: Assoc::Non,
                prec: None,
            },
            principal: Principal::NotSaid,
        });
    }
    if e.len() != 4 && e.len() != 5 {
        return Err(bad(
            "(entry name (type T) defn (fixity ..) [(principal K)])",
            s,
        ));
    }
    let ty = list(&e[1], "type")?;
    let principal = match e.get(4) {
        None => Principal::NotSaid,
        Some(p) => match list(p, "principal")?.first().and_then(Sexp::as_atom) {
            Some("-") => Principal::None,
            Some("?") => Principal::Unknown,
            Some(k) => Principal::At(k.parse().map_err(|_| bad("(principal K)", p))?),
            None => return Err(bad("(principal K)", p)),
        },
    };
    Ok(Entry {
        name,
        ty: Rc::new(term(&ty[0])?),
        defn: defn(&e[2])?,
        fixity: fixity(&e[3])?,
        principal,
    })
}

impl Term {
    /// Does de Bruijn variable 'k' (counted from the innermost binder) occur free?
    pub fn mentions(&self, k: usize) -> bool {
        fn args_mention(args: &[Arg<Rc<Term>>], k: usize) -> bool {
            args.iter().any(|a| a.value.mentions(k))
        }
        match self {
            Term::Var(x, args) => *x == k || args_mention(args, k),
            Term::Con(_, args) | Term::Def(_, args) | Term::Meta(_, args) => args_mention(args, k),
            Term::Lam(_, _, b) => b.mentions(k + 1),
            Term::PatLam(cs, args) => {
                args_mention(args, k)
                    || cs.iter().any(|c| {
                        let n = c.tel.len();
                        c.tel.iter().enumerate().any(|(i, b)| b.ty.mentions(k + i))
                            || c.body.as_ref().is_some_and(|b| b.mentions(k + n))
                    })
            }
            Term::Pi(a, _, b) => a.value.mentions(k) || b.mentions(k + 1),
            Term::Sort(Sort::Set(t) | Sort::Prop(t)) => t.mentions(k),
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
        }
    }
}

/// de Bruijn machinery: shifting and simultaneous substitution with β-reduction of the redexes
/// substitution creates (Agda keeps internal syntax β-normal and so must we: antt refuses an
/// unannotated λ in function position).
pub mod db {
    use super::*;

    fn map_args(args: &[Arg<Rc<Term>>], f: &mut impl FnMut(&Term) -> Term) -> Vec<Arg<Rc<Term>>> {
        args.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(f(&a.value)),
            })
            .collect()
    }

    /// Add 'by' to every variable >= cutoff.
    pub fn shift(t: &Term, by: isize, cutoff: usize) -> Term {
        fn var(x: usize, by: isize, cutoff: usize) -> usize {
            if x >= cutoff {
                (x as isize + by) as usize
            } else {
                x
            }
        }
        match t {
            Term::Var(x, args) => Term::Var(
                var(*x, by, cutoff),
                map_args(args, &mut |a| shift(a, by, cutoff)),
            ),
            Term::Con(c, args) => {
                Term::Con(c.clone(), map_args(args, &mut |a| shift(a, by, cutoff)))
            }
            Term::Def(c, args) => {
                Term::Def(c.clone(), map_args(args, &mut |a| shift(a, by, cutoff)))
            }
            Term::Meta(m, args) => {
                Term::Meta(m.clone(), map_args(args, &mut |a| shift(a, by, cutoff)))
            }
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(shift(b, by, cutoff + 1))),
            Term::Pi(a, x, b) => Term::Pi(
                Arg {
                    info: a.info,
                    value: Rc::new(shift(&a.value, by, cutoff)),
                },
                x.clone(),
                Rc::new(shift(b, by, cutoff + 1)),
            ),
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(shift(l, by, cutoff)))),
            Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(shift(l, by, cutoff)))),
            Term::Sort(s) => Term::Sort(s.clone()),
            Term::Lit(l) => Term::Lit(l.clone()),
            // a clause's telescope entry i sees i earlier entries; its patterns and body see all n
            Term::PatLam(cs, args) => Term::PatLam(
                cs.iter()
                    .map(|c| map_clause(c, &mut |t, under| shift(t, by, cutoff + under)))
                    .collect(),
                map_args(args, &mut |a| shift(a, by, cutoff)),
            ),
            Term::Unknown => Term::Unknown,
        }
    }

    /// Apply a term to arguments, β-reducing when the head is a λ.
    pub fn apply(head: &Term, args: &[Arg<Rc<Term>>]) -> Term {
        if args.is_empty() {
            return head.clone();
        }
        match head {
            Term::Lam(_, _, body) => {
                let reduced = subst(body, 0, &[args[0].value.clone()]);
                apply(&reduced, &args[1..])
            }
            Term::Var(x, a) => Term::Var(*x, [a.as_slice(), args].concat()),
            Term::Def(f, a) => Term::Def(f.clone(), [a.as_slice(), args].concat()),
            Term::Con(c, a) => Term::Con(c.clone(), [a.as_slice(), args].concat()),
            Term::Meta(m, a) => Term::Meta(m.clone(), [a.as_slice(), args].concat()),
            Term::PatLam(cs, a) => Term::PatLam(cs.clone(), [a.as_slice(), args].concat()),
            // ill-typed application (of a Π, a sort, a literal): keep it visible as unknown
            _ => Term::Unknown,
        }
    }

    /// Substitute: variables depth..depth+σ.len() become σ[i] (terms living OUTSIDE the 'depth'
    /// local binders, so they are shifted up by depth), variables above that range drop by
    /// σ.len(), variables below depth are untouched.
    pub fn subst(t: &Term, depth: usize, sigma: &[Rc<Term>]) -> Term {
        let n = sigma.len();
        let go_args = |args: &[Arg<Rc<Term>>]| -> Vec<Arg<Rc<Term>>> {
            args.iter()
                .map(|a| Arg {
                    info: a.info,
                    value: Rc::new(subst(&a.value, depth, sigma)),
                })
                .collect()
        };
        match t {
            Term::Var(x, args) => {
                let args = go_args(args);
                if *x < depth {
                    Term::Var(*x, args)
                } else if *x < depth + n {
                    // σ is indexed like de Bruijn: σ[0] replaces the innermost of the range
                    let replacement = shift(&sigma[*x - depth], depth as isize, 0);
                    apply(&replacement, &args)
                } else {
                    Term::Var(*x - n, args)
                }
            }
            Term::Con(c, args) => Term::Con(c.clone(), go_args(args)),
            Term::Def(f, args) => Term::Def(f.clone(), go_args(args)),
            Term::Meta(m, args) => Term::Meta(m.clone(), go_args(args)),
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(subst(b, depth + 1, sigma))),
            Term::Pi(a, x, b) => Term::Pi(
                Arg {
                    info: a.info,
                    value: Rc::new(subst(&a.value, depth, sigma)),
                },
                x.clone(),
                Rc::new(subst(b, depth + 1, sigma)),
            ),
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(subst(l, depth, sigma)))),
            Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(subst(l, depth, sigma)))),
            Term::Sort(s) => Term::Sort(s.clone()),
            Term::Lit(l) => Term::Lit(l.clone()),
            Term::PatLam(cs, args) => Term::PatLam(
                cs.iter()
                    .map(|c| map_clause(c, &mut |t, under| subst(t, depth + under, sigma)))
                    .collect(),
                go_args(args),
            ),
            Term::Unknown => Term::Unknown,
        }
    }

    /// A clause with 'f(term, binders-in-scope-above-the-clause's-context)' applied to every
    /// term inside it: telescope entry i under i binders, dot patterns and the body under n.
    fn map_clause(c: &Clause, f: &mut dyn FnMut(&Term, usize) -> Term) -> Clause {
        let n = c.tel.len();
        fn map_pat(p: &Pattern, n: usize, f: &mut dyn FnMut(&Term, usize) -> Term) -> Pattern {
            match p {
                Pattern::Dot(t) => Pattern::Dot(Rc::new(f(t, n))),
                Pattern::Con(c, ps) => Pattern::Con(
                    c.clone(),
                    ps.iter()
                        .map(|a| Arg {
                            info: a.info,
                            value: map_pat(&a.value, n, f),
                        })
                        .collect(),
                ),
                other => other.clone(),
            }
        }
        Clause {
            tel: c
                .tel
                .iter()
                .enumerate()
                .map(|(i, b)| Binder {
                    name: b.name.clone(),
                    ty: Rc::new(f(&b.ty, i)),
                })
                .collect(),
            pats: c
                .pats
                .iter()
                .map(|a| Arg {
                    info: a.info,
                    value: map_pat(&a.value, n, f),
                })
                .collect(),
            body: c.body.as_ref().map(|b| Rc::new(f(b, n))),
        }
    }

    /// 'infos' has an entry for each argument a full call of 'f' passes. Returns 't' with each
    /// call that passes at least 'from' of them, and not all, completed: 'f ā' becomes
    /// 'λ x̄. f ā x̄', each new binder visible or hidden as its entry says (the same by η).
    pub fn eta_expand_calls(t: &Term, f: &QName, from: usize, infos: &[ArgInfo]) -> Term {
        let go = |t: &Term| eta_expand_calls(t, f, from, infos);
        let go_args = |args: &[Arg<Rc<Term>>]| map_args(args, &mut |a| go(a));
        match t {
            Term::Def(c, args) if c == f && (from..infos.len()).contains(&args.len()) => {
                let missing = &infos[args.len()..];
                let k = missing.len();
                let mut all: Vec<Arg<Rc<Term>>> =
                    map_args(&go_args(args), &mut |a| shift(a, k as isize, 0));
                all.extend(missing.iter().enumerate().map(|(i, info)| Arg {
                    info: *info,
                    value: Rc::new(Term::Var(k - 1 - i, Vec::new())),
                }));
                missing
                    .iter()
                    .rev()
                    .fold(Term::Def(c.clone(), all), |body, info| {
                        Term::Lam(info.visibility, "x".into(), Rc::new(body))
                    })
            }
            Term::Var(x, args) => Term::Var(*x, go_args(args)),
            Term::Con(c, args) => Term::Con(c.clone(), go_args(args)),
            Term::Def(c, args) => Term::Def(c.clone(), go_args(args)),
            Term::Meta(m, args) => Term::Meta(m.clone(), go_args(args)),
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b))),
            Term::Pi(a, x, b) => Term::Pi(
                Arg {
                    info: a.info,
                    value: Rc::new(go(&a.value)),
                },
                x.clone(),
                Rc::new(go(b)),
            ),
            Term::PatLam(cs, args) => Term::PatLam(
                cs.iter()
                    .map(|c| map_clause(c, &mut |t, _| go(t)))
                    .collect(),
                go_args(args),
            ),
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
        }
    }

    /// Instantiate the outermost binder of 'body' (a λ or Π body) with 'arg'.
    pub fn inst(body: &Term, arg: &Rc<Term>) -> Term {
        subst(body, 0, std::slice::from_ref(arg))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn v(x: usize) -> Rc<Term> {
            Rc::new(Term::Var(x, vec![]))
        }
        fn vis(t: Rc<Term>) -> Arg<Rc<Term>> {
            Arg {
                info: ArgInfo {
                    visibility: Visibility::Visible,
                    relevant: true,
                    omega: true,
                },
                value: t,
            }
        }

        #[test]
        fn substitution_beta_reduces_and_shifts() {
            // (λ y. y 1) substituted for var 0 in  (var 0) (var 1), context of one outer var:
            // body = Var(0,[Var 1]) with σ = [λ y. Var 0 [Var 1]]  →  (λy. y (outer)) (outer')…
            let lam = Rc::new(Term::Lam(
                Visibility::Visible,
                "y".into(),
                Rc::new(Term::Var(0, vec![vis(v(1))])),
            ));
            let body = Term::Var(0, vec![vis(v(1))]);
            let r = subst(&body, 0, &[lam]);
            // var 1 of body drops to var 0; the λ applied to it β-reduces to  (var 0) (var 0)
            match r {
                Term::Var(0, args) => {
                    assert_eq!(args.len(), 1);
                    assert!(matches!(&*args[0].value, Term::Var(0, a) if a.is_empty()));
                }
                other => panic!("{other:?}"),
            }
        }

        #[test]
        fn a_short_call_is_eta_expanded_and_a_full_one_is_left_alone() {
            let f = QName {
                text: "M.f".into(),
                idx: 1,
                module_hash: 2,
            };
            let hidden = ArgInfo {
                visibility: Visibility::Hidden,
                ..vis(v(0)).info
            };
            // f takes: visible, hidden, visible
            let infos = [vis(v(0)).info, hidden, vis(v(0)).info];
            // 'f (var 0)' under one binder becomes 'λ {x} x. f (var 2) {var 1} (var 0)'
            let short = Term::Def(f.clone(), vec![vis(v(0))]);
            let want = Term::Lam(
                Visibility::Hidden,
                "x".into(),
                Rc::new(Term::Lam(
                    Visibility::Visible,
                    "x".into(),
                    Rc::new(Term::Def(
                        f.clone(),
                        vec![
                            vis(v(2)),
                            Arg {
                                info: hidden,
                                value: v(1),
                            },
                            vis(v(0)),
                        ],
                    )),
                )),
            );
            assert_eq!(eta_expand_calls(&short, &f, 1, &infos), want);
            // (a call that stops before 'from' is left as it is)
            assert_eq!(eta_expand_calls(&short, &f, 2, &infos), short);
            // a full call, and a call of another function, are left as they are; a short call
            // inside an argument is found
            let full = Term::Def(
                f.clone(),
                vec![
                    vis(v(0)),
                    Arg {
                        info: hidden,
                        value: v(1),
                    },
                    vis(v(2)),
                ],
            );
            assert_eq!(eta_expand_calls(&full, &f, 1, &infos), full);
            let g = QName {
                text: "M.g".into(),
                idx: 3,
                module_hash: 2,
            };
            let other = Term::Def(g.clone(), vec![vis(Rc::new(short.clone()))]);
            assert_eq!(
                eta_expand_calls(&other, &f, 1, &infos),
                Term::Def(g, vec![vis(Rc::new(want))])
            );
        }
    }
}
