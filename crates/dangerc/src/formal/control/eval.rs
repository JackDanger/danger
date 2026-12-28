//! Symbolic evaluation of a step's local Rust code over [`Terms`].
//!
//! Integer arithmetic wraps, and every place it could overflow or panic is recorded as a
//! [`Site`] with the condition that reaches it. A construct without a meaning here is refused.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::syntax::{
    expression, refuse, statements, Block, Expr, ExprKind, Item, Pattern, Refusal, Result, MUTABLY,
};
use super::term::{Scalar, Sort, Terms, BOOL, T};
use crate::ast::{Op, Rhs, Stmt, StmtKind, Tokens};
use crate::lexer::{render, Token};
use crate::sugar::split_top;

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Unit,
    Bool,
    Int(u32, bool),
    Struct(String),
    Array(Box<Ty>, String),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    Tuple(Vec<Ty>),
    /// A `BTreeSet` or `HashSet`.
    Set(Box<Ty>),
    /// A `Pid<M>` or a `Sender`.
    Pid,
    Unknown(String),
}

/// How many values of a range a claim about a reached state is tried at.
const SEEN: u64 = 8;
const INEXACT: &str = "a quantifier over a range whose bounds are not literals, or over a set with a symbolic size, where its value has to be exact";
const MISTYPED: &str =
    "a value whose integer type is not the one declared for where it goes: annotate its `let`";
pub const UNWRITTEN: &str = "a value whose integer type is not written: annotate its `let`";

#[derive(Clone, Debug)]
pub enum Val {
    Unit,
    Never,
    Bool(T),
    Int {
        signed: bool,
        t: T,
    },
    /// An integer literal whose type its use decides.
    Lit(i128),
    /// One of a few such literals, each under a condition that excludes the others. All of them fit
    /// every integer type.
    Lits(Vec<(T, i128)>),
    Struct(String, BTreeMap<String, Val>),
    Array(Vec<Val>),
    /// A scalar array as one SMT array.
    Words {
        elem: Ty,
        len: T,
        words: T,
    },
    Tuple(Vec<Val>),
    Option {
        some: T,
        inner: Box<Val>,
    },
    Result {
        ok: T,
        good: Box<Val>,
        bad: Box<Val>,
    },
    Range(Box<Val>, Box<Val>, bool),
    Procs(usize),
    Proc(usize),
    /// `cases` holds what each variant would carry. Only the one that `tag` numbers means anything.
    Enum {
        name: String,
        tag: T,
        cases: Vec<Val>,
    },
    /// A process by its set's number and its index.
    Pid {
        set: T,
        index: T,
    },
    /// Which messages the network has seen.
    Map(T),
    Set {
        name: String,
        key: Ty,
        map: T,
    },
    /// What an iterator chain yields.
    Seq(std::sync::Arc<super::sets::Seq>),
    Opaque(String),
}

/// Whether `v` holds one of several literals: an expression may, a variable may not.
pub fn vague(v: &Val) -> bool {
    match v {
        Val::Lits(_) => true,
        Val::Struct(_, fields) => fields.values().any(vague),
        Val::Array(parts) | Val::Tuple(parts) => parts.iter().any(vague),
        Val::Option { inner, .. } => vague(inner),
        Val::Result { good, bad, .. } => vague(good) || vague(bad),
        _ => false,
    }
}

#[derive(Clone, Debug)]
pub struct Slot {
    pub set: usize,
    pub index: T,
    /// Whether the process exists: an indexed set may be smaller than its slots.
    pub exists: T,
    pub pc: T,
    pub locals: BTreeMap<String, Val>,
}

#[derive(Clone, Debug, Default)]
pub struct State {
    pub globals: BTreeMap<String, Val>,
    pub slots: Vec<Slot>,
}

pub struct Function {
    pub params: Vec<(String, bool, Ty)>,
    pub result: Ty,
    pub body: Vec<Token>,
}

pub struct ProcShape {
    pub name: String,
    /// The bounds are not both literal, so the slots stand for arbitrary members.
    pub symbolic: bool,
    pub lo: T,
    pub hi: T,
    pub labels: BTreeMap<String, Vec<u64>>,
    /// Every position where another process may run, with the name a fact gives it.
    pub places: Vec<Place>,
    /// The bounds of the index as the source writes them. None for a single process.
    pub domain: Option<String>,
    pub done: u64,
}

pub struct Place {
    pub at: u64,
    /// The label, if only this position has it.
    pub label: Option<String>,
    pub statement: String,
    /// Which of the positions with the same statement, from 1, where there are several.
    pub nth: Option<usize>,
}

/// A variant of an enum, and its fields.
pub type Variant = (String, Vec<(String, Ty)>);

#[derive(Default)]
pub struct World {
    pub structs: BTreeMap<String, Vec<(String, Ty)>>,
    /// Each variant of each enum, with the names and types of its fields.
    pub enums: BTreeMap<String, Vec<Variant>>,
    pub mail: super::mail::Mail,
    pub sets: super::sets::Sets,
    pub functions: BTreeMap<String, Function>,
    /// Params, variants and constants.
    pub constants: BTreeMap<String, Val>,
    pub auxes: Vec<String>,
    pub procs: Vec<ProcShape>,
    /// Shared items some access reaches with an ordering weaker than `seqcst`, or `#[model(havoc)]`.
    pub weak: Vec<String>,
    /// The first value of each shared word whose changes every process counts.
    pub tallied: BTreeMap<String, T>,
    /// Counts over every process of a set that claims and facts ask for.
    pub counted: Vec<Kept>,
    /// Why there is no such word for another filter.
    pub uncounted: BTreeMap<String, String>,
}

/// A count of the processes of `set` that pass a filter.
#[derive(Clone, Debug)]
pub struct Kept {
    pub set: usize,
    pub filter: String,
    /// The word that has the count, and the expression that a fact writes for it.
    pub word: String,
    pub text: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Overflow,
    Panic,
    /// An assertion in erased `aux` code: the native program runs past it.
    Ghost,
    /// Code without a meaning here, or that the exploration skips, which may overflow or panic.
    Unread,
}

impl Kind {
    /// Whether the exploration ends a run there.
    pub fn ends(self) -> bool {
        matches!(self, Kind::Overflow | Kind::Panic)
    }
}

/// Whether a run that evaluates a predicate gets to a place in it whenever `when` of that place says so.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reached {
    Always,
    /// Only if it finds the predicate true. It may stop at a member that makes it false.
    IfTrue,
    Maybe,
}

#[derive(Clone, Debug)]
pub struct Site {
    pub when: T,
    pub line: u32,
    pub kind: Kind,
    pub reached: Reached,
}

/// How a predicate is read: as something to prove, or as a hypothesis with the index terms at
/// which its quantifiers are instantiated.
#[derive(Clone, Debug)]
pub enum Reading {
    /// To prove, with the index terms among which it may find what an `exists` asks for.
    Claim(Vec<T>),
    /// Of a state that a run reaches, where a false claim is a bug: what is too large to try holds.
    Seen,
    Assume(Vec<T>),
}

pub struct Eval<'w> {
    pub world: &'w World,
    pub terms: &'w mut Terms,
    pub state: State,
    pub old: Option<State>,
    pub me: Option<usize>,
    pub guards: Vec<(String, String)>,
    pub path: Vec<T>,
    pub sites: Vec<Site>,
    /// Some value here stands for any of several, so one choice of it does not make a real run.
    pub drawn: bool,
    /// Constraints on the fresh constants an evaluation introduced.
    pub facts: Vec<T>,
    pub reading: Reading,
    /// The keys at which a hypothesis about messages or a set is instantiated.
    pub known: BTreeMap<String, Vec<Vec<T>>>,
    /// The arbitrary values at which a claim is judged.
    pub skolems: Vec<T>,
    /// Those of an earlier reading of the same claim, to be used again in the same order. The values
    /// under something that had to be looked for are always new.
    pub again: VecDeque<T>,
    /// Whether an `exists` over a range had to be looked for, and in how many the evaluation is.
    pub sought: bool,
    pub(super) seeking: usize,
    /// A claim was judged at the known messages or elements only, though others may exist.
    pub partial: bool,
    /// The message that the step receives.
    pub incoming: Option<super::mail::Incoming>,
    pub(super) scopes: Vec<BTreeMap<String, Val>>,
    pub(super) in_function: usize,
    /// The `&mut` parameters of each function being followed, the innermost last.
    borrowed: Vec<BTreeSet<String>>,
    /// Whether the expression read next stands where a mutable reference is used and not renamed.
    direct: bool,
    results: Vec<Ty>,
    ghost: bool,
    stop: T,
    skip: T,
    returned: T,
    value: Val,
    /// Whether what it reads now makes a predicate more true, or less. Nothing says so outside a
    /// predicate: there a value must be exact.
    pub(super) positive: Option<bool>,
    /// Whether it reads a predicate, and not what a program does.
    stated: bool,
    /// Whether a part of a claim that overflows makes the claim say nothing, instead of leaving the
    /// overflow in `sites`. A run ends there, or stops before it for a reason of its own.
    pub lenient: bool,
    /// The overflows that `lenient` took out of `sites`.
    pub spared: Vec<Site>,
    /// What may fail in a claim where only an inexact quantifier says that a run does not get there.
    pub risks: Vec<Site>,
    /// The part of `path` that is exact.
    pub(super) sure: Vec<T>,
    /// How many quantifiers so far may have missed something.
    pub(super) hazy: usize,
    /// Whether the predicate is true only if what it reads now is.
    pub(super) needed: bool,
    /// How many of the quantifiers around what it reads now may have missed a member, and may stop
    /// before they get to this one.
    pub(super) loose: usize,
    /// How many of them a run goes through to the end only because the predicate is true.
    pub(super) leaning: usize,
    /// Whether only what may fail counts, and the value does not.
    pub(super) probing: bool,
    /// How many arbitrary processes the predicate read so far relates.
    pub(super) depth: usize,
}

const UNROLL: usize = 512;
/// How many values a choice may have whose integer type is not written.
const UNTYPED: i128 = 32;

pub fn parse_ty(text: &str) -> Ty {
    let text: String = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let text = text.trim();
    let int = |w, s| Ty::Int(w, s);
    match text {
        "()" => return Ty::Unit,
        "bool" => return Ty::Bool,
        "u8" => return int(8, false),
        "u16" => return int(16, false),
        "u32" => return int(32, false),
        "u64" | "usize" => return int(64, false),
        "i8" => return int(8, true),
        "i16" => return int(16, true),
        "i32" => return int(32, true),
        "i64" | "isize" => return int(64, true),
        "u128" | "i128" => return Ty::Unknown(text.into()),
        _ => {}
    }
    let Ok(tokens) = crate::lexer::lex(text) else {
        return Ty::Unknown(text.into());
    };
    let inside = |from: usize| render(&tokens[from..tokens.len() - 1]);
    if tokens.first().is_some_and(|t| t.is("[")) && tokens.last().is_some_and(|t| t.is("]")) {
        let parts = split_top(&tokens[1..tokens.len() - 1], ";");
        if let [elem, len] = parts.as_slice() {
            return Ty::Array(Box::new(parse_ty(&render(elem))), render(len));
        }
    }
    if tokens.first().is_some_and(|t| t.is("(")) && tokens.last().is_some_and(|t| t.is(")")) {
        let parts = split_top(&tokens[1..tokens.len() - 1], ",");
        return Ty::Tuple(
            parts
                .iter()
                .filter(|p| !p.is_empty())
                .map(|p| parse_ty(&render(p)))
                .collect(),
        );
    }
    if tokens.len() == 1 && tokens[0].is("Sender") {
        return Ty::Pid;
    }
    if tokens.len() > 3 && tokens[1].is("<") && tokens.last().is_some_and(|t| t.is(">")) {
        if tokens[0].is("Pid") {
            return Ty::Pid;
        }
        if tokens[0].is("BTreeSet") || tokens[0].is("HashSet") {
            return Ty::Set(Box::new(parse_ty(&inside(2))));
        }
        if tokens[0].is("Option") {
            return Ty::Option(Box::new(parse_ty(&inside(2))));
        }
        if tokens[0].is("Result") {
            let parts = split_top(&tokens[2..tokens.len() - 1], ",");
            if let [good, bad] = parts.as_slice() {
                return Ty::Result(
                    Box::new(parse_ty(&render(good))),
                    Box::new(parse_ty(&render(bad))),
                );
            }
        }
    }
    if tokens.len() == 1 && tokens[0].is_ident() {
        return Ty::Struct(text.into());
    }
    Ty::Unknown(text.into())
}

enum Step {
    Field(String),
    Index(Val),
}

impl<'w> Eval<'w> {
    pub fn new(world: &'w World, terms: &'w mut Terms, state: State) -> Self {
        let no = terms.bool(false);
        Eval {
            world,
            terms,
            state,
            old: None,
            me: None,
            guards: Vec::new(),
            path: Vec::new(),
            sites: Vec::new(),
            drawn: false,
            facts: Vec::new(),
            reading: Reading::Claim(Vec::new()),
            known: BTreeMap::new(),
            skolems: Vec::new(),
            again: VecDeque::new(),
            sought: false,
            seeking: 0,
            partial: false,
            incoming: None,
            scopes: Vec::new(),
            in_function: 0,
            borrowed: Vec::new(),
            direct: false,
            results: Vec::new(),
            ghost: false,
            stop: no,
            skip: no,
            returned: no,
            value: Val::Never,
            positive: None,
            stated: false,
            lenient: false,
            spared: Vec::new(),
            risks: Vec::new(),
            sure: Vec::new(),
            hazy: 0,
            probing: false,
            needed: false,
            loose: 0,
            leaning: 0,
            depth: 0,
        }
    }

    pub(super) fn site(&mut self, when: T, line: u32, kind: Kind) {
        let fails = when;
        let mut all = self.path.clone();
        all.push(when);
        let when = self.terms.and(&all);
        let kind = if self.ghost && kind == Kind::Panic {
            Kind::Ghost
        } else {
            kind
        };
        if self.stated && (self.probing || self.sure.len() < self.path.len()) {
            let mut sure = self.sure.clone();
            sure.push(fails);
            let when = self.terms.and(&sure);
            if self.terms.as_bool(when) != Some(false) {
                self.risks.push(Site {
                    when,
                    line,
                    kind,
                    reached: Reached::Maybe,
                });
            }
        }
        if !self.probing && self.terms.as_bool(when) != Some(false) {
            let reached = match (
                self.stated && self.loose == 0 && self.sure.len() == self.path.len(),
                self.leaning,
            ) {
                (false, _) => Reached::Maybe,
                (true, 0) => Reached::Always,
                (true, _) => Reached::IfTrue,
            };
            self.sites.push(Site {
                when,
                line,
                kind,
                reached,
            });
        }
    }

    /// Evaluates what a run gets to only if `cond` holds, which is `exact` or may be so for another
    /// reason.
    pub(super) fn under<X>(
        &mut self,
        cond: T,
        exact: bool,
        run: impl FnOnce(&mut Self) -> Result<X>,
    ) -> Result<X> {
        let (path, sure) = (self.path.len(), self.sure.len());
        self.path.push(cond);
        if exact {
            self.sure.push(cond);
        }
        let out = run(self);
        self.path.truncate(path);
        self.sure.truncate(sure);
        out
    }

    /// Code that may do anything when `when` holds.
    pub fn unread(&mut self, when: T, line: u32) {
        self.site(when, line, Kind::Unread);
    }

    /// Evaluates the values that a message shows when `when` holds.
    fn shown(&mut self, values: &[Vec<Token>], when: T, line: u32) {
        for value in values {
            let named = value.len() > 2 && value[0].is_ident() && value[1].is("=");
            let _ = self.under(when, true, |s| {
                let (sites, risks) = (s.sites.len(), s.risks.len());
                if s.unsigned(|s| s.tokens(if named { &value[2..] } else { value }, line))
                    .is_err()
                {
                    s.sites.truncate(sites);
                    s.risks.truncate(risks);
                    let yes = s.terms.bool(true);
                    s.unread(yes, line);
                }
                Ok(())
            });
        }
    }

    pub fn require(&mut self, holds: T, line: u32) {
        let fails = self.terms.not(holds);
        self.site(fails, line, Kind::Panic);
    }

    pub fn fresh(&mut self, ty: &Ty, name: &str) -> Val {
        match ty {
            Ty::Pid => Val::Pid {
                set: self
                    .terms
                    .fresh(&format!("{name}.set"), Sort::Scalar(Scalar::Bv(8))),
                index: self.terms.fresh(name, Sort::Scalar(Scalar::Bv(64))),
            },
            Ty::Set(key) => {
                let map = self.terms.fresh(name, Sort::Map(Scalar::Bool));
                Val::Set {
                    name: name.to_owned(),
                    key: (**key).clone(),
                    map,
                }
            }
            Ty::Struct(s) if self.world.enums.contains_key(s) => {
                let world = self.world;
                let tag = self
                    .terms
                    .fresh(&format!("{name} variant"), Sort::Scalar(Scalar::Bv(8)));
                let cases = world.enums[s].iter().map(|(v, fields)| {
                    let field = |s: &mut Self, (f, ty): &(String, Ty)| {
                        s.fresh(ty, &format!("{name}.{v}.{f}"))
                    };
                    Val::Tuple(fields.iter().map(|f| field(self, f)).collect())
                });
                Val::Enum {
                    name: s.clone(),
                    cases: cases.collect(),
                    tag,
                }
            }
            Ty::Unit => Val::Unit,
            Ty::Bool => Val::Bool(self.terms.fresh(name, BOOL)),
            Ty::Int(w, signed) => Val::Int {
                signed: *signed,
                t: self.terms.fresh(name, Sort::Scalar(Scalar::Bv(*w))),
            },
            Ty::Struct(s) => match self.world.structs.get(s) {
                Some(fields) => Val::Struct(
                    s.clone(),
                    fields
                        .clone()
                        .iter()
                        .map(|(f, ty)| (f.clone(), self.fresh(ty, &format!("{name}.{f}"))))
                        .collect(),
                ),
                None => Val::Opaque(format!("the type `{s}` of `{name}`")),
            },
            Ty::Array(elem, len) => match self.array_len(len) {
                Ok(Err(count)) if count <= 16 => Val::Array(
                    (0..count)
                        .map(|k| self.fresh(elem, &format!("{name}[{k}]")))
                        .collect(),
                ),
                Ok(len) => match scalar_of(elem) {
                    Some(sort) => {
                        let len = match len {
                            Ok(t) => t,
                            Err(count) => self.terms.bv(64, count),
                        };
                        Val::Words {
                            elem: (**elem).clone(),
                            len,
                            words: self.terms.fresh(name, Sort::Array(sort)),
                        }
                    }
                    None => Val::Opaque(format!("`{name}`, a long array of compound values")),
                },
                Err(_) => Val::Opaque(format!("the length `{len}` of `{name}`")),
            },
            Ty::Tuple(parts) => Val::Tuple(
                parts
                    .iter()
                    .enumerate()
                    .map(|(k, ty)| self.fresh(ty, &format!("{name}.{k}")))
                    .collect(),
            ),
            Ty::Option(inner) => Val::Option {
                some: self.terms.fresh(&format!("{name}.is_some()"), BOOL),
                inner: Box::new(self.fresh(inner, &format!("{name}.unwrap()"))),
            },
            Ty::Result(good, bad) => Val::Result {
                ok: self.terms.fresh(&format!("{name}.is_ok()"), BOOL),
                good: Box::new(self.fresh(good, &format!("{name}.unwrap()"))),
                bad: Box::new(self.fresh(bad, &format!("{name}.unwrap_err()"))),
            },
            Ty::Unknown(ty) => Val::Opaque(format!("the type `{ty}` of `{name}`")),
        }
    }

    /// The value `Default::default()` gives, which every local holds before its `let`.
    pub fn zero(&mut self, ty: &Ty, name: &str) -> Val {
        match ty {
            Ty::Unit => Val::Unit,
            Ty::Bool => Val::Bool(self.terms.bool(false)),
            Ty::Int(w, signed) => Val::Int {
                signed: *signed,
                t: self.terms.bv(*w, 0),
            },
            Ty::Tuple(parts) => Val::Tuple(parts.iter().map(|ty| self.zero(ty, name)).collect()),
            Ty::Option(inner) => Val::Option {
                some: self.terms.bool(false),
                inner: Box::new(self.fresh(inner, name)),
            },
            Ty::Pid => Val::Pid {
                set: self.terms.bv(8, 0),
                index: self.terms.bv(64, 0),
            },
            Ty::Set(key) => {
                let no = self.terms.bool(false);
                Val::Set {
                    name: name.to_owned(),
                    key: (**key).clone(),
                    map: self.terms.constant_map(no),
                }
            }
            Ty::Struct(s) if self.world.enums.contains_key(s) => {
                let world = self.world;
                let case = |e: &mut Self, fields: &Vec<(String, Ty)>| {
                    Val::Tuple(fields.iter().map(|(_, ty)| e.zero(ty, name)).collect())
                };
                let cases = world.enums[s]
                    .iter()
                    .map(|(_, fields)| case(self, fields))
                    .collect();
                Val::Enum {
                    name: s.clone(),
                    tag: self.terms.bv(8, 0),
                    cases,
                }
            }
            Ty::Array(elem, len) => match (self.array_len(len), &**elem) {
                (Ok(Err(count)), _) if count <= 16 => {
                    Val::Array((0..count).map(|_| self.zero(elem, name)).collect())
                }
                (Ok(len), Ty::Bool | Ty::Int(..)) => {
                    let len = len.unwrap_or_else(|count| self.terms.bv(64, count));
                    let zero = match &**elem {
                        Ty::Int(w, _) => self.terms.bv(*w, 0),
                        _ => self.terms.bool(false),
                    };
                    Val::Words {
                        elem: (**elem).clone(),
                        len,
                        words: self.terms.constant_array(zero),
                    }
                }
                _ => self.fresh(ty, name),
            },
            _ => self.fresh(ty, name),
        }
    }

    fn array_len(&mut self, text: &str) -> Result<std::result::Result<T, u64>> {
        let tokens = crate::lexer::lex(text).map_err(|_| Refusal {
            line: 0,
            what: text.into(),
        })?;
        let e = expression(&tokens, 0)?;
        let v = self.expr(&e)?;
        let t = self.int(v, 64, 0)?;
        Ok(match self.terms.as_bv(t) {
            Some(count) => Err(count),
            None => Ok(t),
        })
    }

    pub fn truth(&mut self, v: Val, line: u32) -> Result<T> {
        match v {
            Val::Bool(t) => Ok(t),
            Val::Never => Ok(self.terms.bool(false)),
            Val::Opaque(what) => refuse(line, what),
            _ => refuse(line, "a condition that is not a bool"),
        }
    }

    pub fn int(&mut self, v: Val, width: u32, line: u32) -> Result<T> {
        match v {
            Val::Lit(n) => Ok(self.terms.bv(width, n as u64)),
            Val::Lits(all) => Ok(self.chosen(&all, width)),
            Val::Int { t, .. } if self.terms.width(t) == width => Ok(t),
            Val::Never => Ok(self.terms.bv(width, 0)),
            Val::Opaque(what) => refuse(line, what),
            _ => refuse(
                line,
                format!("an expression that is not a {width}-bit integer"),
            ),
        }
    }

    pub fn coerce(&mut self, v: Val, ty: &Ty, line: u32) -> Result<Val> {
        match (v, ty) {
            (Val::Lit(n), Ty::Int(w, signed)) => Ok(Val::Int {
                signed: *signed,
                t: self.terms.bv(*w, n as u64),
            }),
            (Val::Lits(all), Ty::Int(w, signed)) => Ok(Val::Int {
                signed: *signed,
                t: self.chosen(&all, *w),
            }),
            (Val::Int { signed, t }, Ty::Int(w, declared))
                if signed != *declared || self.terms.width(t) != *w =>
            {
                refuse(line, MISTYPED)
            }
            (Val::Array(parts), Ty::Array(elem, len)) => {
                let shape = self.array_len(len)?;
                let parts: Vec<Val> = parts
                    .into_iter()
                    .map(|p| self.coerce(p, elem, line))
                    .collect::<Result<_>>()?;
                match shape {
                    Err(count) if count <= 16 => Ok(Val::Array(parts)),
                    shape => {
                        let Some(sort) = scalar_of(elem) else {
                            return refuse(line, "a long array of compound values");
                        };
                        let len = match shape {
                            Ok(t) => {
                                let count = self.terms.bv(64, parts.len() as u64);
                                let same = self.terms.eq(t, count);
                                self.require(same, line);
                                t
                            }
                            Err(count) => self.terms.bv(64, count),
                        };
                        let mut words = self.terms.fresh("array", Sort::Array(sort));
                        for (k, p) in parts.into_iter().enumerate() {
                            let (k, p) = (self.terms.bv(64, k as u64), self.word(p, line)?);
                            words = self.terms.store(words, k, p);
                        }
                        Ok(Val::Words {
                            elem: (**elem).clone(),
                            len,
                            words,
                        })
                    }
                }
            }
            (Val::Option { some, inner }, Ty::Option(ty)) => {
                let inner = match *inner {
                    Val::Never => self.fresh(ty, "absent"),
                    v => self.coerce(v, ty, line)?,
                };
                Ok(Val::Option {
                    some,
                    inner: Box::new(inner),
                })
            }
            (Val::Tuple(parts), Ty::Tuple(tys)) if parts.len() == tys.len() => Ok(Val::Tuple(
                parts
                    .into_iter()
                    .zip(tys)
                    .map(|(p, ty)| self.coerce(p, ty, line))
                    .collect::<Result<_>>()?,
            )),
            (v, _) => Ok(v),
        }
    }

    /// Whether `v` is an integer of another type than `like`, which the program cannot mean.
    fn mistyped(&self, like: &Val, v: &Val) -> bool {
        match (like, v) {
            (
                Val::Int { signed, t },
                Val::Int {
                    signed: other,
                    t: u,
                },
            ) => signed != other || self.terms.width(*t) != self.terms.width(*u),
            _ => false,
        }
    }

    fn word(&mut self, v: Val, line: u32) -> Result<T> {
        match v {
            Val::Bool(t) | Val::Int { t, .. } => Ok(t),
            Val::Opaque(what) => refuse(line, what),
            _ => refuse(line, "an array element that is not a word"),
        }
    }

    /// `v` in the shape `like` has, for an assignment.
    fn shaped(&mut self, like: &Val, v: Val) -> Val {
        match (like, v) {
            (Val::Int { signed, t }, Val::Lit(n)) => {
                let w = self.terms.width(*t);
                Val::Int {
                    signed: *signed,
                    t: self.terms.bv(w, n as u64),
                }
            }
            (Val::Int { signed, t }, Val::Lits(all)) => {
                let w = self.terms.width(*t);
                Val::Int {
                    signed: *signed,
                    t: self.chosen(&all, w),
                }
            }
            (Val::Enum { cases: old, .. }, Val::Enum { name, tag, cases }) => {
                let cases = old
                    .iter()
                    .zip(cases)
                    .map(|(o, n)| {
                        if matches!(n, Val::Never) {
                            o.clone()
                        } else {
                            self.shaped(o, n)
                        }
                    })
                    .collect();
                Val::Enum { name, tag, cases }
            }
            (Val::Set { name, key, .. }, Val::Set { map, .. }) => Val::Set {
                name: name.clone(),
                key: key.clone(),
                map,
            },
            (Val::Option { inner: old, .. }, Val::Option { some, inner }) => {
                let inner = match *inner {
                    Val::Never => (**old).clone(),
                    v => self.shaped(old, v),
                };
                Val::Option {
                    some,
                    inner: Box::new(inner),
                }
            }
            (Val::Tuple(old), Val::Tuple(new)) if old.len() == new.len() => Val::Tuple(
                old.iter()
                    .zip(new)
                    .map(|(o, n)| self.shaped(o, n))
                    .collect(),
            ),
            (_, v) => v,
        }
    }

    /// The literals that `v` may be, and when.
    fn options(&mut self, v: Val) -> Vec<(T, i128)> {
        match v {
            Val::Lit(n) => vec![(self.terms.bool(true), n)],
            Val::Lits(all) => all,
            _ => Vec::new(),
        }
    }

    /// The literal whose conditions hold, as long as each fits every integer type: then no use can
    /// give it a type in which it differs.
    fn few(&mut self, all: Vec<(Vec<T>, i128)>, line: u32) -> Result<Val> {
        let mut by: BTreeMap<i128, Vec<T>> = BTreeMap::new();
        for (when, n) in all {
            let when = self.terms.and(&when);
            if self.terms.as_bool(when) != Some(false) {
                by.entry(n).or_default().push(when);
            }
        }
        if by.keys().any(|n| !(0..=i128::from(i8::MAX)).contains(n)) {
            return refuse(line, UNWRITTEN);
        }
        let all: Vec<(T, i128)> = by
            .into_iter()
            .map(|(n, when)| (self.terms.or(&when), n))
            .collect();
        Ok(match all[..] {
            [(_, n)] => Val::Lit(n),
            _ => Val::Lits(all),
        })
    }

    fn chosen(&mut self, all: &[(T, i128)], width: u32) -> T {
        let mut out = self.terms.bv(width, all.last().map_or(0, |a| a.1 as u64));
        for (when, n) in all.iter().rev().skip(1) {
            let n = self.terms.bv(width, *n as u64);
            out = self.terms.ite(*when, n, out);
        }
        out
    }

    pub fn merge(&mut self, c: T, a: Val, b: Val, line: u32) -> Result<Val> {
        if let Some(c) = self.terms.as_bool(c) {
            return Ok(if c { a } else { b });
        }
        Ok(match (a, b) {
            (Val::Never, v) | (v, Val::Never) => v,
            (Val::Unit, _) | (_, Val::Unit) => Val::Unit,
            (Val::Opaque(what), _) | (_, Val::Opaque(what)) => Val::Opaque(what),
            (Val::Bool(a), Val::Bool(b)) => Val::Bool(self.terms.ite(c, a, b)),
            (Val::Lit(a), Val::Lit(b)) if a == b => Val::Lit(a),
            (a @ (Val::Lit(_) | Val::Lits(_)), b @ (Val::Lit(_) | Val::Lits(_))) => {
                let other = self.terms.not(c);
                let (a, b) = (self.options(a), self.options(b));
                let under = |c: T, all: Vec<(T, i128)>| {
                    all.into_iter().map(move |(when, n)| (vec![c, when], n))
                };
                self.few(under(c, a).chain(under(other, b)).collect(), line)?
            }
            (Val::Int { signed, t }, Val::Lits(all)) => {
                let w = self.terms.width(t);
                let u = self.chosen(&all, w);
                Val::Int {
                    signed,
                    t: self.terms.ite(c, t, u),
                }
            }
            (Val::Lits(all), Val::Int { signed, t }) => {
                let w = self.terms.width(t);
                let u = self.chosen(&all, w);
                Val::Int {
                    signed,
                    t: self.terms.ite(c, u, t),
                }
            }
            (a, b) if self.mistyped(&a, &b) => return refuse(line, MISTYPED),
            (Val::Int { signed, t }, Val::Int { t: u, .. }) => Val::Int {
                signed,
                t: self.terms.ite(c, t, u),
            },
            (Val::Int { signed, t }, Val::Lit(n)) => {
                let w = self.terms.width(t);
                let u = self.terms.bv(w, n as u64);
                Val::Int {
                    signed,
                    t: self.terms.ite(c, t, u),
                }
            }
            (Val::Lit(n), Val::Int { signed, t }) => {
                let w = self.terms.width(t);
                let u = self.terms.bv(w, n as u64);
                Val::Int {
                    signed,
                    t: self.terms.ite(c, u, t),
                }
            }
            (Val::Struct(name, a), Val::Struct(_, b)) => {
                Val::Struct(name, self.merge_map(c, a, b, line)?)
            }
            (
                Val::Enum { name, tag, cases },
                Val::Enum {
                    tag: other,
                    cases: beside,
                    ..
                },
            ) => Val::Enum {
                name,
                tag: self.terms.ite(c, tag, other),
                cases: cases
                    .into_iter()
                    .zip(beside)
                    .map(|(a, b)| self.merge(c, a, b, line))
                    .collect::<Result<_>>()?,
            },
            (
                Val::Pid { set, index },
                Val::Pid {
                    set: other,
                    index: beside,
                },
            ) => Val::Pid {
                set: self.terms.ite(c, set, other),
                index: self.terms.ite(c, index, beside),
            },
            (Val::Map(a), Val::Map(b)) => Val::Map(self.terms.ite(c, a, b)),
            (Val::Set { name, key, map }, Val::Set { map: other, .. }) => Val::Set {
                name,
                key,
                map: self.terms.ite(c, map, other),
            },
            (Val::Array(a), Val::Array(b)) if a.len() == b.len() => Val::Array(
                a.into_iter()
                    .zip(b)
                    .map(|(a, b)| self.merge(c, a, b, line))
                    .collect::<Result<_>>()?,
            ),
            (Val::Tuple(a), Val::Tuple(b)) if a.len() == b.len() => Val::Tuple(
                a.into_iter()
                    .zip(b)
                    .map(|(a, b)| self.merge(c, a, b, line))
                    .collect::<Result<_>>()?,
            ),
            (Val::Words { elem, len, words }, Val::Words { words: other, .. }) => Val::Words {
                elem,
                len,
                words: self.terms.ite(c, words, other),
            },
            (
                Val::Option { some, inner },
                Val::Option {
                    some: other,
                    inner: beside,
                },
            ) => Val::Option {
                some: self.terms.ite(c, some, other),
                inner: Box::new(self.merge(c, *inner, *beside, line)?),
            },
            (
                Val::Result { ok, good, bad },
                Val::Result {
                    ok: ok2,
                    good: good2,
                    bad: bad2,
                },
            ) => Val::Result {
                ok: self.terms.ite(c, ok, ok2),
                good: Box::new(self.merge(c, *good, *good2, line)?),
                bad: Box::new(self.merge(c, *bad, *bad2, line)?),
            },
            _ => return refuse(line, "a merge of two differently shaped values"),
        })
    }

    pub fn merge_map(
        &mut self,
        c: T,
        a: BTreeMap<String, Val>,
        mut b: BTreeMap<String, Val>,
        line: u32,
    ) -> Result<BTreeMap<String, Val>> {
        let mut out = BTreeMap::new();
        for (name, v) in a {
            let v = match b.remove(&name) {
                Some(w) => {
                    let v = self.merge(c, v, w, line)?;
                    if vague(&v) {
                        return refuse(line, UNWRITTEN);
                    }
                    v
                }
                None => v,
            };
            out.insert(name, v);
        }
        out.extend(b);
        Ok(out)
    }

    pub fn merge_state(&mut self, c: T, a: State, b: State, line: u32) -> Result<State> {
        let globals = self.merge_map(c, a.globals, b.globals, line)?;
        let mut slots = Vec::new();
        for (a, b) in a.slots.into_iter().zip(b.slots) {
            let locals = self.merge_map(c, a.locals, b.locals, line)?;
            let pc = self.terms.ite(c, a.pc, b.pc);
            slots.push(Slot { locals, pc, ..b });
        }
        Ok(State { globals, slots })
    }

    pub(super) fn lookup(&mut self, name: &str, line: u32) -> Result<Val> {
        if let Some(v) = self.scopes.iter().rev().find_map(|s| s.get(name)) {
            return Ok(v.clone());
        }
        if self.in_function == 0 {
            if self.world.sets.derived.contains_key(name) {
                return self.derived(name, line);
            }
            if let Some((_, lock)) = self.guards.iter().rev().find(|(g, _)| g == name) {
                return Ok(self.state.globals[lock].clone());
            }
            if let Some(v) = self.me.and_then(|me| self.state.slots[me].locals.get(name)) {
                return Ok(v.clone());
            }
            if name == "old" {
                if let Some(old) = &self.old {
                    return Ok(Val::Struct("old".into(), old.globals.clone()));
                }
            }
            if self.world.weak.iter().any(|w| w == name) {
                return refuse(
                    line,
                    format!(
                        "`{name}`, which some access reaches with an ordering weaker than seqcst"
                    ),
                );
            }
            if let Some(v) = self.state.globals.get(name) {
                return Ok(v.clone());
            }
            if let Some(k) = self.world.procs.iter().position(|p| p.name == name) {
                return Ok(Val::Procs(k));
            }
        }
        match self.world.constants.get(name) {
            Some(v) => Ok(v.clone()),
            None => refuse(line, format!("the name `{name}`")),
        }
    }

    /// Whether `name` is a mutable reference: a lock's data, or a `&mut` parameter.
    fn refers(&self, name: &str) -> bool {
        match self.scopes.iter().rposition(|s| s.contains_key(name)) {
            Some(0) if self.in_function > 0 => {
                self.borrowed.last().is_some_and(|b| b.contains(name))
            }
            Some(_) => false,
            None => self.in_function == 0 && self.guards.iter().any(|(g, _)| g == name),
        }
    }

    /// The value of `e` where a mutable reference is read or passed on, which gives it no second name.
    pub(super) fn used(&mut self, e: &Expr) -> Result<Val> {
        self.direct = matches!(&*e.kind, ExprKind::Name(_));
        self.expr(e)
    }

    fn write(&mut self, name: &str, v: Val, line: u32) -> Result<()> {
        if vague(&v) {
            return refuse(line, UNWRITTEN);
        }
        if let Some(scope) = self.scopes.iter_mut().rev().find(|s| s.contains_key(name)) {
            scope.insert(name.to_owned(), v);
            return Ok(());
        }
        if self.in_function == 0 {
            if let Some((_, lock)) = self.guards.iter().rev().find(|(g, _)| g == name).cloned() {
                self.state.globals.insert(lock, v);
                return Ok(());
            }
            if let Some(me) = self.me {
                if self.state.slots[me].locals.contains_key(name) {
                    self.state.slots[me].locals.insert(name.to_owned(), v);
                    return Ok(());
                }
            }
            if self.world.auxes.iter().any(|a| a == name) {
                self.state.globals.insert(name.to_owned(), v);
                return Ok(());
            }
        }
        refuse(line, format!("a write to `{name}`"))
    }

    fn place(&mut self, e: &Expr) -> Result<(String, Vec<Step>)> {
        match &*e.kind {
            ExprKind::Name(name) => Ok((name.clone(), Vec::new())),
            ExprKind::Unary('*', e) => match &*e.kind {
                ExprKind::Name(name) if !self.refers(name) => {
                    refuse(e.line, format!("a write through `{name}`, which is neither a lock's data nor a `&mut` parameter"))
                }
                _ => self.place(e),
            },
            ExprKind::Unary('&' | MUTABLY, e) => self.place(e),
            ExprKind::Field(base, field) => {
                let (name, mut steps) = self.place(base)?;
                steps.push(Step::Field(field.clone()));
                Ok((name, steps))
            }
            ExprKind::Index(base, index) => {
                let (name, mut steps) = self.place(base)?;
                let index = self.expr(index)?;
                steps.push(Step::Index(index));
                Ok((name, steps))
            }
            _ => refuse(e.line, "this assignment target"),
        }
    }

    fn updated(&mut self, base: Val, steps: &[Step], v: Val, line: u32) -> Result<Val> {
        let Some(step) = steps.first() else {
            return if self.mistyped(&base, &v) {
                refuse(line, MISTYPED)
            } else {
                Ok(self.shaped(&base, v))
            };
        };
        match (step, base) {
            (_, Val::Opaque(what)) => Ok(Val::Opaque(what)),
            (Step::Field(f), Val::Struct(name, mut fields)) => {
                let Some(old) = fields.get(f).cloned() else {
                    return refuse(line, format!("the field `{f}`"));
                };
                let new = self.updated(old, &steps[1..], v, line)?;
                fields.insert(f.clone(), new);
                Ok(Val::Struct(name, fields))
            }
            (Step::Field(f), Val::Tuple(mut parts)) => {
                let k: usize = f.parse().map_err(|_| Refusal {
                    line,
                    what: format!("the field `{f}`"),
                })?;
                let old = parts[k].clone();
                parts[k] = self.updated(old, &steps[1..], v, line)?;
                Ok(Val::Tuple(parts))
            }
            (Step::Index(index), Val::Array(mut parts)) => {
                let index = self.int(index.clone(), 64, line)?;
                for (k, part) in parts.iter_mut().enumerate() {
                    let here = self.terms.bv(64, k as u64);
                    let here = self.terms.eq(index, here);
                    if self.terms.as_bool(here) == Some(false) {
                        continue;
                    }
                    let new = self.updated(part.clone(), &steps[1..], v.clone(), line)?;
                    *part = self.merge(here, new, part.clone(), line)?;
                }
                Ok(Val::Array(parts))
            }
            (Step::Index(index), Val::Words { elem, len, words }) if steps.len() == 1 => {
                let index = self.int(index.clone(), 64, line)?;
                let v = self.coerce(v, &elem, line)?;
                let v = self.word(v, line)?;
                Ok(Val::Words {
                    elem,
                    len,
                    words: self.terms.store(words, index, v),
                })
            }
            _ => refuse(line, "this assignment target"),
        }
    }

    pub(super) fn assign(&mut self, target: &Expr, v: Val) -> Result<()> {
        let target = if let ExprKind::Unary(MUTABLY, place) = &*target.kind {
            place
        } else {
            target
        };
        let line = target.line;
        let (name, steps) = self.place(target)?;
        if name == "_" {
            return Ok(());
        }
        if !steps.is_empty() {
            self.expr(target)?;
        }
        let base = self.lookup(&name, line)?;
        let new = if steps.is_empty() && matches!(base, Val::Opaque(_)) {
            v
        } else {
            self.updated(base, &steps, v, line)?
        };
        self.write(&name, new, line)
    }

    pub fn set_local(&mut self, name: &str, v: Val, line: u32) -> Result<()> {
        if name == "_" {
            return Ok(());
        }
        let old = self.lookup(name, line)?;
        if self.mistyped(&old, &v) {
            return refuse(line, MISTYPED);
        }
        let v = self.shaped(&old, v);
        self.write(name, v, line)
    }

    pub fn index(&mut self, base: Val, index: Val, line: u32) -> Result<Val> {
        match base {
            Val::Array(parts) => {
                let index = self.int(index, 64, line)?;
                if let Some(k) = self.terms.as_bv(index) {
                    if let Some(v) = parts.get(k as usize) {
                        return Ok(v.clone());
                    }
                }
                let len = self.terms.bv(64, parts.len() as u64);
                let inside = self.terms.cmp("bvult", index, len);
                self.require(inside, line);
                let mut out = Val::Never;
                for (k, v) in parts.into_iter().enumerate().rev() {
                    let here = self.terms.bv(64, k as u64);
                    let here = self.terms.eq(index, here);
                    out = self.merge(here, v, out, line)?;
                }
                Ok(out)
            }
            Val::Words { elem, len, words } => {
                let index = self.int(index, 64, line)?;
                let inside = self.terms.cmp("bvult", index, len);
                self.require(inside, line);
                let t = self.terms.select(words, index);
                Ok(match elem {
                    Ty::Int(_, signed) => Val::Int { signed, t },
                    _ => Val::Bool(t),
                })
            }
            Val::Procs(set) => {
                let index = self.int(index, 64, line)?;
                let shape = &self.world.procs[set];
                for (k, slot) in self.state.slots.iter().enumerate() {
                    if slot.set == set && slot.index == index {
                        return Ok(Val::Proc(k));
                    }
                }
                refuse(
                    line,
                    format!(
                        "`{}` at an index that names no process by `forall` or a literal in range",
                        shape.name
                    ),
                )
            }
            Val::Opaque(what) => refuse(line, what),
            _ => refuse(line, "an index into a value that is not an array"),
        }
    }

    pub fn binary(&mut self, op: &str, a: Val, b: Val, line: u32) -> Result<Val> {
        let (a, b) = match (a, b) {
            (Val::Never, _) | (_, Val::Never) => return Ok(Val::Never),
            (Val::Opaque(what), _) | (_, Val::Opaque(what)) => return refuse(line, what),
            (Val::Lit(x), Val::Lit(y)) => return self.literals(op, x, y, line),
            (a @ (Val::Lit(_) | Val::Lits(_)), b @ (Val::Lit(_) | Val::Lits(_))) => {
                return self.each(op, a, b, line)
            }
            (Val::Lits(all), Val::Int { signed, t }) if !matches!(op, "<<" | ">>") => {
                let w = self.terms.width(t);
                (
                    Val::Int {
                        signed,
                        t: self.chosen(&all, w),
                    },
                    Val::Int { signed, t },
                )
            }
            (Val::Int { signed, t }, Val::Lits(all)) => {
                let w = self.terms.width(t);
                (
                    Val::Int { signed, t },
                    Val::Int {
                        signed,
                        t: self.chosen(&all, w),
                    },
                )
            }
            (Val::Lit(n), Val::Int { signed, t }) if !matches!(op, "<<" | ">>") => {
                let w = self.terms.width(t);
                (
                    Val::Int {
                        signed,
                        t: self.terms.bv(w, n as u64),
                    },
                    Val::Int { signed, t },
                )
            }
            (Val::Int { signed, t }, Val::Lit(n)) => {
                let w = self.terms.width(t);
                (
                    Val::Int { signed, t },
                    Val::Int {
                        signed,
                        t: self.terms.bv(w, n as u64),
                    },
                )
            }
            pair => pair,
        };
        match (op, a, b) {
            (op, a @ Val::Seq(_), b) | (op, a, b @ Val::Seq(_)) => self.counted(op, a, b, line),
            ("==", a, b) => Ok(Val::Bool(self.equal(a, b, line)?)),
            ("!=", a, b) => {
                let same = self.equal(a, b, line)?;
                Ok(Val::Bool(self.terms.not(same)))
            }
            ("&", Val::Bool(a), Val::Bool(b)) => Ok(Val::Bool(self.terms.and(&[a, b]))),
            ("|", Val::Bool(a), Val::Bool(b)) => Ok(Val::Bool(self.terms.or(&[a, b]))),
            ("^", Val::Bool(a), Val::Bool(b)) => {
                let same = self.terms.eq(a, b);
                Ok(Val::Bool(self.terms.not(same)))
            }
            (
                _,
                Val::Int { signed, t: a },
                Val::Int {
                    signed: other,
                    t: b,
                },
            ) => self.words(op, signed, a, other, b, line),
            ("<", a, b) | (">", b, a) => Ok(Val::Bool(self.below(a, b, line)?)),
            (">=", a, b) | ("<=", b, a) => {
                let below = self.below(a, b, line)?;
                Ok(Val::Bool(self.terms.not(below)))
            }
            _ => refuse(line, format!("`{op}` on these values")),
        }
    }

    /// `op` on every pair of the literals that the operands may be.
    fn each(&mut self, op: &str, a: Val, b: Val, line: u32) -> Result<Val> {
        let (a, b) = (self.options(a), self.options(b));
        if matches!(op, "<<" | ">>") && b.iter().any(|(_, by)| *by >= 8) {
            return refuse(line, UNWRITTEN);
        }
        let (mut holds, mut numbers) = (Vec::new(), Vec::new());
        for (p, x) in &a {
            for (q, y) in &b {
                match self.literals(op, *x, *y, line)? {
                    Val::Bool(t) => holds.push(self.terms.and(&[*p, *q, t])),
                    Val::Lit(n) => numbers.push((vec![*p, *q], n)),
                    _ => return refuse(line, UNWRITTEN),
                }
            }
        }
        if numbers.is_empty() {
            Ok(Val::Bool(self.terms.or(&holds)))
        } else {
            self.few(numbers, line)
        }
    }

    /// The order that `derive(PartialOrd)` gives compound values.
    fn below(&mut self, a: Val, b: Val, line: u32) -> Result<T> {
        match (a, b) {
            (Val::Bool(a), Val::Bool(b)) => {
                let not = self.terms.not(a);
                Ok(self.terms.and(&[not, b]))
            }
            (Val::Tuple(a), Val::Tuple(b)) if a.len() == b.len() => {
                let mut below = self.terms.bool(false);
                for (a, b) in a.into_iter().zip(b).rev() {
                    let less = self.below(a.clone(), b.clone(), line)?;
                    let same = self.equal(a, b, line)?;
                    let later = self.terms.and(&[same, below]);
                    below = self.terms.or(&[less, later]);
                }
                Ok(below)
            }
            (
                Val::Option { some, inner },
                Val::Option {
                    some: other,
                    inner: beside,
                },
            ) => {
                let none = self.terms.not(some);
                let first = self.terms.and(&[none, other]);
                let inside = match (*inner, *beside) {
                    (Val::Never, _) | (_, Val::Never) => self.terms.bool(false),
                    (a, b) => self.below(a, b, line)?,
                };
                let second = self.terms.and(&[some, other, inside]);
                Ok(self.terms.or(&[first, second]))
            }
            (a @ (Val::Int { .. } | Val::Lit(_)), b @ (Val::Int { .. } | Val::Lit(_))) => {
                let v = self.binary("<", a, b, line)?;
                self.truth(v, line)
            }
            (Val::Opaque(what), _) | (_, Val::Opaque(what)) => refuse(line, what),
            _ => refuse(line, "an order between these values"),
        }
    }

    fn literals(&mut self, op: &str, x: i128, y: i128, line: u32) -> Result<Val> {
        let compared = match op {
            "==" => Some(x == y),
            "!=" => Some(x != y),
            "<" => Some(x < y),
            "<=" => Some(x <= y),
            ">" => Some(x > y),
            ">=" => Some(x >= y),
            _ => None,
        };
        if let Some(b) = compared {
            return Ok(Val::Bool(self.terms.bool(b)));
        }
        let v = match op {
            "+" => x + y,
            "-" => x - y,
            "*" => x.checked_mul(y).unwrap_or(-1),
            "/" if y != 0 => x / y,
            "%" if y != 0 => x % y,
            "&" => x & y,
            "|" => x | y,
            "^" => x ^ y,
            "<<" if (0..31).contains(&y) => x << y,
            ">>" if (0..31).contains(&y) => x >> y,
            _ => -1,
        };
        if x < 0 || y < 0 || !(0..=i128::from(i32::MAX)).contains(&v) {
            return refuse(
                line,
                format!("`{op}` on literals whose integer type is not written"),
            );
        }
        Ok(Val::Lit(v))
    }

    fn words(&mut self, op: &str, signed: bool, a: T, other: bool, b: T, line: u32) -> Result<Val> {
        let w = self.terms.width(a);
        let wrap = |t| Ok(Val::Int { signed, t });
        if matches!(op, "<<" | ">>") {
            let limit = self.terms.width(b);
            let bits = self.terms.bv(limit, u64::from(w));
            let small = self.terms.cmp("bvult", b, bits);
            let large = self.terms.not(small);
            self.site(large, line, Kind::Overflow);
            let amount = self.terms.resize(b, w, other);
            let low = self.terms.bv(w, u64::from(w) - 1);
            let amount = self.terms.bin("bvand", amount, low);
            let name = match (op, signed) {
                ("<<", _) => "bvshl",
                (_, true) => "bvashr",
                _ => "bvlshr",
            };
            return wrap(self.terms.bin(name, a, amount));
        }
        if self.terms.width(b) != w || signed != other {
            return refuse(line, format!("`{op}` on two integer types"));
        }
        let (lt, le) = if signed {
            ("bvslt", "bvsle")
        } else {
            ("bvult", "bvule")
        };
        match op {
            "<" => return Ok(Val::Bool(self.terms.cmp(lt, a, b))),
            "<=" => return Ok(Val::Bool(self.terms.cmp(le, a, b))),
            ">" => return Ok(Val::Bool(self.terms.cmp(lt, b, a))),
            ">=" => return Ok(Val::Bool(self.terms.cmp(le, b, a))),
            "&" => return wrap(self.terms.bin("bvand", a, b)),
            "|" => return wrap(self.terms.bin("bvor", a, b)),
            "^" => return wrap(self.terms.bin("bvxor", a, b)),
            _ => {}
        }
        if matches!(op, "/" | "%") {
            let zero = self.terms.bv(w, 0);
            let zero = self.terms.eq(b, zero);
            self.site(zero, line, Kind::Panic);
            if signed {
                let (least, minus) = (self.terms.bv(w, 1 << (w - 1)), self.terms.bv(w, u64::MAX));
                let (p, q) = (self.terms.eq(a, least), self.terms.eq(b, minus));
                let both = self.terms.and(&[p, q]);
                self.site(both, line, Kind::Panic);
                self.site(both, line, Kind::Overflow);
            }
            let name = match (op, signed) {
                ("/", false) => "bvudiv",
                ("%", false) => "bvurem",
                ("/", true) => "bvsdiv",
                _ => "bvsrem",
            };
            return wrap(self.terms.bin(name, a, b));
        }
        let name = match op {
            "+" => "bvadd",
            "-" => "bvsub",
            "*" => "bvmul",
            _ => return refuse(line, format!("the operator `{op}`")),
        };
        let out = self.terms.bin(name, a, b);
        let lost = self.overflows(op, signed, a, b, out);
        self.site(lost, line, Kind::Overflow);
        wrap(out)
    }

    fn overflows(&mut self, op: &str, signed: bool, a: T, b: T, out: T) -> T {
        let w = self.terms.width(a);
        if op == "*" {
            if w > 32 {
                let zero = self.terms.bv(w, 0);
                let nothing = self.terms.eq(b, zero);
                if self.terms.as_bv(b).is_some_and(|k| k != 0) && !signed {
                    let k = self.terms.as_bv(b).unwrap();
                    let most = self.terms.bv(w, u64::MAX / k);
                    return self.terms.cmp("bvult", most, a);
                }
                if signed {
                    return self.terms.not(nothing);
                }
                let back = self.terms.bin("bvudiv", out, b);
                let same = self.terms.eq(back, a);
                let fine = self.terms.or(&[nothing, same]);
                return self.terms.not(fine);
            }
            let (x, y) = (
                self.terms.resize(a, 64, signed),
                self.terms.resize(b, 64, signed),
            );
            let (wide, kept) = (
                self.terms.bin("bvmul", x, y),
                self.terms.resize(out, 64, signed),
            );
            let same = self.terms.eq(wide, kept);
            return self.terms.not(same);
        }
        if !signed {
            return if op == "+" {
                self.terms.cmp("bvult", out, a)
            } else {
                self.terms.cmp("bvult", a, b)
            };
        }
        let zero = self.terms.bv(w, 0);
        let (na, nb, no) = (
            self.terms.cmp("bvslt", a, zero),
            self.terms.cmp("bvslt", b, zero),
            self.terms.cmp("bvslt", out, zero),
        );
        let alike = self.terms.eq(na, nb);
        let alike = if op == "+" {
            alike
        } else {
            self.terms.not(alike)
        };
        let kept = self.terms.eq(na, no);
        let changed = self.terms.not(kept);
        self.terms.and(&[alike, changed])
    }

    pub fn equal(&mut self, a: Val, b: Val, line: u32) -> Result<T> {
        Ok(match (a, b) {
            (Val::Bool(a), Val::Bool(b)) => self.terms.eq(a, b),
            (Val::Lit(a), Val::Lit(b)) => self.terms.bool(a == b),
            (Val::Lits(all), v) | (v, Val::Lits(all)) => {
                let v = match v {
                    v @ (Val::Lit(_) | Val::Lits(_)) => self.each("==", Val::Lits(all), v, line)?,
                    Val::Int { signed, t } => {
                        let w = self.terms.width(t);
                        let u = self.chosen(&all, w);
                        return self.equal(Val::Int { signed, t }, Val::Int { signed, t: u }, line);
                    }
                    _ => return refuse(line, UNWRITTEN),
                };
                return self.truth(v, line);
            }
            (Val::Int { t, .. }, Val::Lit(n)) | (Val::Lit(n), Val::Int { t, .. }) => {
                let w = self.terms.width(t);
                let n = self.terms.bv(w, n as u64);
                self.terms.eq(t, n)
            }
            (Val::Int { t: a, .. }, Val::Int { t: b, .. })
                if self.terms.width(a) == self.terms.width(b) =>
            {
                self.terms.eq(a, b)
            }
            (Val::Tuple(a), Val::Tuple(b)) | (Val::Array(a), Val::Array(b))
                if a.len() == b.len() =>
            {
                let parts = a
                    .into_iter()
                    .zip(b)
                    .map(|(a, b)| self.equal(a, b, line))
                    .collect::<Result<Vec<_>>>()?;
                self.terms.and(&parts)
            }
            (
                Val::Option { some, inner },
                Val::Option {
                    some: other,
                    inner: beside,
                },
            ) => {
                let alike = self.terms.eq(some, other);
                let inside = match (*inner, *beside) {
                    (Val::Never, _) | (_, Val::Never) => self.terms.bool(true),
                    (a, b) => self.equal(a, b, line)?,
                };
                let inside = self.terms.implies(some, inside);
                self.terms.and(&[alike, inside])
            }
            (Val::Struct(name, a), Val::Struct(other, b))
                if name == other && a.len() == b.len() =>
            {
                let parts = a
                    .into_values()
                    .zip(b.into_values())
                    .map(|(a, b)| self.equal(a, b, line))
                    .collect::<Result<Vec<_>>>()?;
                self.terms.and(&parts)
            }
            (Val::Unit, Val::Unit) => self.terms.bool(true),
            (
                Val::Pid { set, index },
                Val::Pid {
                    set: other,
                    index: beside,
                },
            ) => self.terms.same(&[set, index], &[other, beside]),
            (
                Val::Enum { tag, cases, .. },
                Val::Enum {
                    tag: other,
                    cases: beside,
                    ..
                },
            ) => {
                let mut parts = vec![self.terms.eq(tag, other)];
                for (k, (a, b)) in cases.into_iter().zip(beside).enumerate() {
                    if matches!(a, Val::Never) || matches!(b, Val::Never) {
                        continue;
                    }
                    let k = self.terms.bv(8, k as u64);
                    let (here, inside) = (self.terms.eq(tag, k), self.equal(a, b, line)?);
                    parts.push(self.terms.implies(here, inside));
                }
                self.terms.and(&parts)
            }
            (Val::Opaque(what), _) | (_, Val::Opaque(what)) => return refuse(line, what),
            _ => return refuse(line, "an equality between these values"),
        })
    }

    /// Any value of `range`, of the type that is written for it. Rust takes the type of a range of
    /// literals from where its value goes, so without one the value stays a choice of literals.
    pub fn choose(&mut self, range: Val, ty: Option<&Ty>, line: u32) -> Result<Val> {
        let Val::Range(mut lo, mut hi, inclusive) = range else {
            return refuse(line, "`choose` over something other than a range");
        };
        if let (Val::Lit(a), Val::Lit(b)) = (&*lo, &*hi) {
            let (a, b) = (*a, *b + i128::from(inclusive));
            match ty {
                Some(ty @ Ty::Int(..)) => {
                    (*lo, *hi) = (
                        self.coerce(Val::Lit(a), ty, line)?,
                        self.coerce(Val::Lit(b - i128::from(inclusive)), ty, line)?,
                    )
                }
                _ if a < 0 || b <= a || b - a > UNTYPED => {
                    return refuse(line, "`choose` over literals whose integer type is not written: annotate its `let`");
                }
                _ => {
                    let picked = self.terms.fresh("choice", Sort::Scalar(Scalar::Bv(64)));
                    let all: Vec<(Vec<T>, i128)> = (a..b)
                        .map(|n| {
                            let at = self.terms.bv(64, n as u64);
                            (vec![self.terms.eq(picked, at)], n)
                        })
                        .collect();
                    let any: Vec<T> = all.iter().map(|(when, _)| when[0]).collect();
                    let fact = self.terms.or(&any);
                    self.facts.push(fact);
                    return self.few(all, line);
                }
            }
        }
        let (ty, lo, hi) = self.range(*lo, *hi, line)?;
        let picked = self.fresh(&ty, "choice");
        let Val::Int { signed, t } = picked else {
            unreachable!()
        };
        let (lt, le) = if signed {
            ("bvslt", "bvsle")
        } else {
            ("bvult", "bvule")
        };
        let above = self.terms.cmp(le, lo, t);
        let below = self.terms.cmp(if inclusive { le } else { lt }, t, hi);
        let inside = self.terms.and(&[above, below]);
        let empty = {
            let some = self.terms.cmp(if inclusive { le } else { lt }, lo, hi);
            self.terms.not(some)
        };
        let fact = self.terms.or(&[inside, empty]);
        self.facts.push(fact);
        let some = self.terms.cmp(if inclusive { le } else { lt }, lo, hi);
        self.require(some, line);
        if signed {
            let zero = self.terms.bv(self.terms.width(lo), 0);
            let natural = self.terms.cmp("bvsle", zero, lo);
            self.require(natural, line);
        }
        Ok(Val::Int { signed, t })
    }

    pub(super) fn range(&mut self, lo: Val, hi: Val, line: u32) -> Result<(Ty, T, T)> {
        let ty = match (&lo, &hi) {
            (Val::Int { signed, t }, _) | (_, Val::Int { signed, t }) => {
                Ty::Int(self.terms.width(*t), *signed)
            }
            _ => Ty::Int(64, false),
        };
        let Ty::Int(w, _) = ty else { unreachable!() };
        let (lo, hi) = (self.int(lo, w, line)?, self.int(hi, w, line)?);
        Ok((ty, lo, hi))
    }

    pub(super) fn typed(&mut self, e: &Expr, ty: &Ty) -> Result<Val> {
        match (&*e.kind, ty) {
            (ExprKind::Call(name, args), Ty::Set(key))
                if args.is_empty()
                    && matches!(
                        name.as_str(),
                        "BTreeSet::new" | "HashSet::new" | "Default::default"
                    ) =>
            {
                let no = self.terms.bool(false);
                Ok(Val::Set {
                    name: String::new(),
                    key: (**key).clone(),
                    map: self.terms.constant_map(no),
                })
            }
            (ExprKind::Repeat(item, count), Ty::Array(elem, len)) => {
                let item = self.typed(item, elem)?;
                let count = self.expr(count)?;
                let count = self.int(count, 64, e.line)?;
                let shape = self.array_len(len)?;
                if let (Err(n), Some(m)) = (&shape, self.terms.as_bv(count)) {
                    if *n == m && m <= 16 {
                        return Ok(Val::Array(vec![item; m as usize]));
                    }
                }
                let item = self.word(item, e.line)?;
                let len = match shape {
                    Ok(t) => t,
                    Err(n) => self.terms.bv(64, n),
                };
                Ok(Val::Words {
                    elem: (**elem).clone(),
                    len,
                    words: self.terms.constant_array(item),
                })
            }
            (ExprKind::Closure(var, body), Ty::Array(elem, len)) => {
                let shape = self.array_len(len)?;
                if let Err(n) = shape {
                    if n <= 16 {
                        let parts = (0..n)
                            .map(|k| {
                                let k = Val::Int {
                                    signed: false,
                                    t: self.terms.bv(64, k),
                                };
                                self.applied(var, k, body, Some(elem))
                            })
                            .collect::<Result<_>>()?;
                        return Ok(Val::Array(parts));
                    }
                }
                let bound = self.terms.fresh("k", Sort::Scalar(Scalar::Bv(64)));
                let sites = self.sites.len();
                let item = self.applied(
                    var,
                    Val::Int {
                        signed: false,
                        t: bound,
                    },
                    body,
                    Some(elem),
                )?;
                if self.sites[sites..].iter().any(|s| s.kind != Kind::Overflow) {
                    return refuse(e.line, "an array initializer that may panic");
                }
                let risky = self.sites.len() > sites;
                self.sites.truncate(sites);
                let item = self.word(item, e.line)?;
                let len = match shape {
                    Ok(t) => t,
                    Err(n) => self.terms.bv(64, n),
                };
                let indexes = match shape {
                    _ if !risky => Vec::new(),
                    Err(n) if n <= 256 => (0..n).map(|k| self.terms.bv(64, k)).collect(),
                    _ => {
                        self.drawn = true;
                        vec![self.terms.fresh("k", Sort::Scalar(Scalar::Bv(64)))]
                    }
                };
                for k in indexes {
                    let inside = self.terms.cmp("bvult", k, len);
                    self.under(inside, true, |s| {
                        s.applied(
                            var,
                            Val::Int {
                                signed: false,
                                t: k,
                            },
                            body,
                            Some(elem),
                        )
                    })?;
                }
                Ok(Val::Words {
                    elem: (**elem).clone(),
                    len,
                    words: self.terms.lambda(bound, item),
                })
            }
            (ExprKind::Call(name, args), Ty::Int(..))
                if name == "__dg_choose" && args.len() == 1 =>
            {
                let range = self.expr(&args[0])?;
                self.choose(range, Some(ty), e.line)
            }
            (ExprKind::If(cond, then, otherwise), _) => {
                self.conditional(cond, then, otherwise.as_ref(), Some(ty), e.line)
            }
            (ExprKind::Match(on, arms), _) => {
                let on = self.unsigned(|s| s.expr(on))?;
                self.arms(&on, arms, Some(ty), e.line)
            }
            (ExprKind::Block(b), _) => self.block(b, Some(ty)),
            _ => {
                let v = self.expr(e)?;
                self.coerce(v, ty, e.line)
            }
        }
    }

    fn maybe_typed(&mut self, e: &Expr, ty: Option<&Ty>) -> Result<Val> {
        match ty {
            Some(ty) => self.typed(e, ty),
            None => self.expr(e),
        }
    }

    fn conditional(
        &mut self,
        cond: &Expr,
        then: &Block,
        otherwise: Option<&Expr>,
        ty: Option<&Ty>,
        line: u32,
    ) -> Result<Val> {
        let cond = self.unsigned(|s| s.expr(cond))?;
        let cond = self.truth(cond, line)?;
        self.branch(
            cond,
            line,
            |s| s.block(then, ty),
            |s| match otherwise {
                Some(e) => s.maybe_typed(e, ty),
                None => Ok(Val::Unit),
            },
        )
    }

    pub fn typed_tokens(&mut self, tokens: &[Token], ty: &Ty, line: u32) -> Result<Val> {
        let e = expression(tokens, line)?;
        self.typed(&e, ty)
    }

    /// Reads a predicate, whose quantifiers may err on the safe side.
    pub fn predicate(&mut self, tokens: &[Token], line: u32) -> Result<Val> {
        (self.positive, self.stated, self.needed) = (Some(true), true, true);
        self.tokens(tokens, line)
    }

    pub fn tokens(&mut self, tokens: &[Token], line: u32) -> Result<Val> {
        let e = expression(tokens, line)?;
        self.expr(&e)
    }

    pub(super) fn applied(
        &mut self,
        var: &str,
        v: Val,
        body: &Expr,
        ty: Option<&Ty>,
    ) -> Result<Val> {
        self.scopes.push(BTreeMap::from([(var.to_owned(), v)]));
        let out = self.maybe_typed(body, ty);
        self.scopes.pop();
        out
    }

    pub fn bind(&mut self, var: &str, v: Val, body: &Expr) -> Result<Val> {
        self.applied(var, v, body, None)
    }

    /// Reads the members of a quantifier. A run that finds the predicate true has tried all of those
    /// of a needed `all`. Of any other it may have tried only some, and the proof may know only some
    /// of those unless it is `exact`.
    pub(super) fn through<X>(
        &mut self,
        all: bool,
        exact: bool,
        run: impl FnOnce(&mut Self) -> Result<X>,
    ) -> Result<X> {
        let around = (self.needed, self.loose, self.leaning);
        self.needed &= all;
        self.loose += usize::from(!exact && !self.needed);
        self.leaning += usize::from(!exact && self.needed);
        let out = run(self);
        (self.needed, self.loose, self.leaning) = around;
        out
    }

    pub(super) fn unsigned<X>(&mut self, run: impl FnOnce(&mut Self) -> Result<X>) -> Result<X> {
        let positive = self.positive.take();
        let out = run(self);
        self.positive = positive;
        out
    }

    /// The value of `e`. Only a part whose truth can but help the whole, or only hurt it, keeps the
    /// side on which a quantifier may err. Everywhere else a quantifier is exact or refused.
    pub fn expr(&mut self, e: &Expr) -> Result<Val> {
        use ExprKind as Is;
        let helps = match &*e.kind {
            Is::Unary(op, _) => matches!(op, '&' | '*' | '!'),
            Is::Method(_, name, _) => {
                matches!(name.as_str(), "all" | "any" | "is_empty" | "contains")
            }
            Is::Macro(name, _) => name == super::mail::MACRO,
            Is::Binary(op, ..) => matches!(
                op.as_str(),
                "&&" | "||" | "==" | "!=" | "<" | "<=" | ">" | ">="
            ),
            Is::If(..) | Is::Match(..) | Is::Block(_) => true,
            Is::Int(..)
            | Is::Bool(_)
            | Is::Text(_)
            | Is::Name(_)
            | Is::Assign(..)
            | Is::Cast(..)
            | Is::Call(..) => false,
            Is::Field(..)
            | Is::Index(..)
            | Is::Array(_)
            | Is::Repeat(..)
            | Is::Tuple(_)
            | Is::Struct(..)
            | Is::Range(..) => false,
            Is::Closure(..)
            | Is::Lambda(..)
            | Is::For(..)
            | Is::While(..)
            | Is::Loop(_)
            | Is::Break
            | Is::Continue
            | Is::Return(_) => false,
        };
        let from = self.sites.len();
        let needed = self.needed;
        self.needed &= match &*e.kind {
            Is::Binary(op, ..) => op == "&&",
            Is::Block(b) => b.stmts.is_empty(),
            Is::Method(_, name, _) => name == "all",
            Is::Macro(..) => true,
            _ => false,
        };
        let v = if helps {
            self.value_of(e)
        } else {
            self.unsigned(|s| s.value_of(e))
        };
        self.needed = needed;
        let v = v?;
        let (true, Some(positive), Val::Bool(holds)) = (self.lenient, self.positive, &v) else {
            return Ok(v);
        };
        let (over, rest): (Vec<Site>, Vec<Site>) = self
            .sites
            .drain(from..)
            .partition(|s| s.kind == Kind::Overflow);
        self.sites.extend(rest);
        if over.is_empty() {
            return Ok(v);
        }
        let mut any: Vec<T> = over.iter().map(|s| s.when).collect();
        self.spared.extend(over);
        if positive {
            any.push(*holds);
            return Ok(Val::Bool(self.terms.or(&any)));
        }
        let any = self.terms.or(&any);
        let fine = self.terms.not(any);
        Ok(Val::Bool(self.terms.and(&[*holds, fine])))
    }

    fn value_of(&mut self, e: &Expr) -> Result<Val> {
        let line = e.line;
        let direct = std::mem::take(&mut self.direct);
        match &*e.kind {
            ExprKind::Int(n, None) => Ok(Val::Lit(*n)),
            ExprKind::Int(n, Some(ty)) => self.coerce(Val::Lit(*n), &parse_ty(ty), line),
            ExprKind::Bool(b) => Ok(Val::Bool(self.terms.bool(*b))),
            ExprKind::Text(_) => refuse(line, "a string here"),
            ExprKind::Name(name) => match name.as_str() {
                "None" => Ok(Val::Option { some: self.terms.bool(false), inner: Box::new(Val::Never) }),
                "u8::MAX" | "u16::MAX" | "u32::MAX" | "u64::MAX" | "usize::MAX" => {
                    self.coerce(Val::Lit(-1), &parse_ty(name.trim_end_matches("::MAX")), line)
                }
                _ => match self.variant(name) {
                    Some((ty, k)) => self.enumerated(&ty, k, Vec::new(), line),
                    None if !direct && self.refers(name) => {
                        refuse(line, format!("a second name for the mutable reference `{name}`: use `{name}` itself, or read `*{name}`"))
                    }
                    None => self.lookup(name, line),
                },
            },
            ExprKind::Unary('&' | '*', e) => self.used(e),
            ExprKind::Unary(MUTABLY, _) => refuse(line, "a `&mut` that is not an argument of a function in this file"),
            ExprKind::Unary('!', inner) => {
                self.positive = self.positive.map(|p| !p);
                let v = self.expr(inner);
                self.positive = self.positive.map(|p| !p);
                match v? {
                    Val::Bool(t) => Ok(Val::Bool(self.terms.not(t))),
                    Val::Lit(n) => Ok(Val::Lit(-n - 1)),
                    Val::Int { signed, t } => {
                        let w = self.terms.width(t);
                        let ones = self.terms.bv(w, u64::MAX);
                        Ok(Val::Int { signed, t: self.terms.bin("bvxor", t, ones) })
                    }
                    Val::Opaque(what) => refuse(line, what),
                    _ => refuse(line, "`!` on this value"),
                }
            }
            ExprKind::Unary(_, inner) => match self.expr(inner)? {
                Val::Lit(n) => Ok(Val::Lit(-n)),
                Val::Int { signed: true, t } => {
                    let w = self.terms.width(t);
                    let zero = Val::Int { signed: true, t: self.terms.bv(w, 0) };
                    self.binary("-", zero, Val::Int { signed: true, t }, line)
                }
                _ => refuse(line, "`-` on this value"),
            },
            ExprKind::Binary(op, a, b) if op == "&&" || op == "||" => {
                let hazy = self.hazy;
                let a = self.expr(a)?;
                let a = self.truth(a, line)?;
                let runs = if op == "&&" { a } else { self.terms.not(a) };
                if self.hazy == hazy && self.terms.as_bool(runs) == Some(false) {
                    return Ok(Val::Bool(a));
                }
                let b = self.under(runs, self.hazy == hazy, |s| s.expr(b))?;
                let b = self.truth(b, line)?;
                Ok(Val::Bool(if op == "&&" { self.terms.and(&[a, b]) } else { self.terms.or(&[a, b]) }))
            }
            ExprKind::Binary(op, x, y) => {
                let (a, b) = self.unsigned(|s| Ok((s.used(x)?, s.used(y)?)))?;
                let untyped = matches!((&a, &b), (Val::Lit(_), Val::Lit(_)));
                let out = self.binary(op, a, b, line)?;
                match out {
                    Val::Lit(n) if untyped && n > i128::from(i8::MAX) && (named(x) || named(y)) => {
                        refuse(line, format!("`{op}` on a name whose integer type is not written: annotate its `let`"))
                    }
                    out => Ok(out),
                }
            }
            ExprKind::Assign(op, target, value) => {
                if let ExprKind::Name(name) = &*target.kind {
                    if self.refers(name) {
                        return refuse(line, format!("a write to the reference `{name}` and not to what it refers to"));
                    }
                }
                let v = self.expr(value)?;
                let v = if op.is_empty() {
                    v
                } else {
                    let old = self.expr(target)?;
                    self.binary(op, old, v, line)?
                };
                self.assign(target, v)?;
                Ok(Val::Unit)
            }
            ExprKind::Cast(e, ty) => {
                let v = self.expr(e)?;
                let v = self.number(v, line)?;
                let to = parse_ty(ty);
                match (v, &to) {
                    (v @ (Val::Lit(_) | Val::Lits(_)), Ty::Int(..)) => self.coerce(v, &to, line),
                    (Val::Int { signed, t }, Ty::Int(w, s)) => Ok(Val::Int { signed: *s, t: self.terms.resize(t, *w, signed) }),
                    (Val::Bool(t), Ty::Int(w, s)) => {
                        let (one, zero) = (self.terms.bv(*w, 1), self.terms.bv(*w, 0));
                        Ok(Val::Int { signed: *s, t: self.terms.ite(t, one, zero) })
                    }
                    (Val::Opaque(what), _) => refuse(line, what),
                    _ => refuse(line, format!("a cast to `{ty}`")),
                }
            }
            ExprKind::Call(name, args) => self.call(name, args, line),
            ExprKind::Method(base, name, args) => self.method(base, name, args, line),
            ExprKind::Field(base, field) => {
                let base = self.used(base)?;
                match base {
                    Val::Struct(kind, fields) => {
                        if kind == "old" && self.world.weak.iter().any(|w| w == field) {
                            return refuse(line, format!("`{field}`, which some access reaches with an ordering weaker than seqcst"));
                        }
                        fields.get(field).cloned().map_or_else(|| refuse(line, format!("the field `{field}`")), Ok)
                    }
                    Val::Tuple(parts) => match field.parse::<usize>().ok().and_then(|k| parts.get(k).cloned()) {
                        Some(v) => Ok(v),
                        None => refuse(line, format!("the field `{field}`")),
                    },
                    Val::Proc(k) => match self.state.slots[k].locals.get(field) {
                        Some(v) => Ok(v.clone()),
                        None => refuse(line, format!("the process local `{field}`")),
                    },
                    Val::Procs(set) if !self.world.procs[set].symbolic => {
                        let mut mine = self.state.slots.iter().filter(|s| s.set == set);
                        match (mine.next(), mine.next()) {
                            (Some(slot), None) if slot.locals.contains_key(field) => Ok(slot.locals[field].clone()),
                            _ => refuse(line, format!("the process local `{field}`")),
                        }
                    }
                    Val::Opaque(what) => refuse(line, what),
                    _ => refuse(line, format!("the field `{field}`")),
                }
            }
            ExprKind::Index(base, index) => {
                let base = self.used(base)?;
                let index = self.unsigned(|s| s.typed(index, &Ty::Int(64, false)))?;
                self.index(base, index, line)
            }
            ExprKind::If(cond, then, otherwise) => self.conditional(cond, then, otherwise.as_ref(), None, line),
            ExprKind::Match(on, arms) => {
                let on = self.unsigned(|s| s.expr(on))?;
                self.arms(&on, arms, None, line)
            }
            ExprKind::Block(b) => self.block(b, None),
            ExprKind::Array(parts) => Ok(Val::Array(parts.iter().map(|p| self.expr(p)).collect::<Result<_>>()?)),
            ExprKind::Repeat(item, count) => {
                let item = self.expr(item)?;
                let count = self.expr(count)?;
                let count = self.int(count, 64, line)?;
                match self.terms.as_bv(count) {
                    Some(n) if n <= 64 => Ok(Val::Array(vec![item; n as usize])),
                    _ => refuse(line, "a repeat array whose type is not written"),
                }
            }
            ExprKind::Tuple(parts) if parts.is_empty() => Ok(Val::Unit),
            ExprKind::Tuple(parts) => Ok(Val::Tuple(parts.iter().map(|p| self.expr(p)).collect::<Result<_>>()?)),
            ExprKind::Struct(name, fields) if self.variant(name).is_some() => {
                let (ty, k) = self.variant(name).unwrap();
                let world = self.world;
                let mut values = Vec::new();
                for (f, ty) in &world.enums[&ty][k].1 {
                    let Some((_, e)) = fields.iter().find(|(n, _)| n == f) else { return refuse(line, format!("a `{name}` without its `{f}`")) };
                    values.push(self.typed(e, ty)?);
                }
                self.enumerated(&ty, k, values, line)
            }
            ExprKind::Struct(name, fields) => {
                let Some(types) = self.world.structs.get(name) else { return refuse(line, format!("the type `{name}`")) };
                let mut out = BTreeMap::new();
                for (f, e) in fields {
                    let Some((_, ty)) = types.iter().find(|(n, _)| n == f) else { return refuse(line, format!("the field `{f}`")) };
                    out.insert(f.clone(), self.typed(e, ty)?);
                }
                if out.len() != types.len() {
                    return refuse(line, format!("a partial `{name}` literal"));
                }
                Ok(Val::Struct(name.clone(), out))
            }
            ExprKind::Range(lo, hi, inclusive) => {
                Ok(Val::Range(Box::new(self.expr(lo)?), Box::new(self.expr(hi)?), *inclusive))
            }
            ExprKind::Closure(..) | ExprKind::Lambda(..) => refuse(line, "a closure here"),
            ExprKind::For(var, range, body) => {
                let range = self.expr(range)?;
                self.for_loop(var, range, line, &mut |s| s.block(body, None).map(|_| ()))?;
                Ok(Val::Unit)
            }
            ExprKind::While(cond, body) => {
                self.repeat(line, &mut |s| {
                    let cond = s.expr(cond)?;
                    let cond = s.truth(cond, line)?;
                    s.leave_unless(cond);
                    s.when_active(line, &mut |s| s.block(body, None).map(|_| ()))
                })?;
                Ok(Val::Unit)
            }
            ExprKind::Loop(body) => {
                self.repeat(line, &mut |s| s.block(body, None).map(|_| ()))?;
                Ok(Val::Unit)
            }
            ExprKind::Break => {
                self.stop = self.terms.bool(true);
                Ok(Val::Never)
            }
            ExprKind::Continue => {
                self.skip = self.terms.bool(true);
                Ok(Val::Never)
            }
            ExprKind::Return(value) => {
                if self.in_function == 0 {
                    return refuse(line, "`return` inside an expression");
                }
                let ty = self.results.last().cloned();
                self.value = match value {
                    Some(e) => self.maybe_typed(e, ty.as_ref())?,
                    None => Val::Unit,
                };
                self.returned = self.terms.bool(true);
                Ok(Val::Never)
            }
            ExprKind::Macro(name, body) => self.macro_call(name, body, line),
        }
    }

    fn macro_call(&mut self, name: &str, body: &[Token], line: u32) -> Result<Val> {
        let parts = split_top(body, ",");
        match name {
            super::mail::MACRO => self.messages(body, line),
            "log" | "println" | "eprintln" | "print" | "eprint" => {
                let writes = |t: &Token| {
                    t.is("mut")
                        || t.is("{")
                        || (t.text.ends_with('=')
                            && !matches!(t.text.as_str(), "==" | "<=" | ">=" | "!=")
                            && t.kind == crate::lexer::Kind::Punct)
                };
                if body.iter().any(writes) {
                    return refuse(line, format!("an effect inside `{name}!`"));
                }
                let sites = self.sites.len();
                let yes = self.terms.bool(true);
                self.shown(parts.get(1..).unwrap_or_default(), yes, line);
                for site in &mut self.sites[sites..] {
                    site.kind = Kind::Unread;
                }
                Ok(Val::Unit)
            }
            "assert" | "debug_assert" => {
                let around = self.positive.replace(true);
                let v = self.tokens(&parts[0], line);
                self.positive = around;
                let holds = self.truth(v?, line)?;
                let fails = self.terms.not(holds);
                self.shown(parts.get(2..).unwrap_or_default(), fails, line);
                self.require(holds, line);
                Ok(Val::Unit)
            }
            "assert_eq" | "assert_ne" | "debug_assert_eq" if parts.len() >= 2 => {
                let (a, b) = (self.tokens(&parts[0], line)?, self.tokens(&parts[1], line)?);
                let same = self.equal(a, b, line)?;
                let holds = if name == "assert_ne" {
                    self.terms.not(same)
                } else {
                    same
                };
                let fails = self.terms.not(holds);
                self.shown(parts.get(3..).unwrap_or_default(), fails, line);
                self.require(holds, line);
                Ok(Val::Unit)
            }
            "panic" | "unreachable" | "todo" | "unimplemented" => {
                let yes = self.terms.bool(true);
                self.shown(parts.get(1..).unwrap_or_default(), yes, line);
                self.site(yes, line, Kind::Panic);
                Ok(Val::Never)
            }
            _ => refuse(line, format!("the macro `{name}!`")),
        }
    }

    fn arms(
        &mut self,
        on: &Val,
        arms: &[(Pattern, Option<Expr>, Expr)],
        ty: Option<&Ty>,
        line: u32,
    ) -> Result<Val> {
        let Some((pattern, guard, body)) = arms.first() else {
            let yes = self.terms.bool(true);
            self.site(yes, line, Kind::Panic);
            return Ok(Val::Never);
        };
        let mut bound = BTreeMap::new();
        let mut fits = self.fits(pattern, on, &mut bound, line)?;
        if let Some(guard) = guard {
            self.scopes.push(bound.clone());
            let g = self.under(fits, true, |s| s.unsigned(|s| s.expr(guard)));
            self.scopes.pop();
            let g = g?;
            let g = self.truth(g, line)?;
            fits = self.terms.and(&[fits, g]);
        }
        self.branch(
            fits,
            line,
            |s| {
                s.scopes.push(bound);
                let v = s.maybe_typed(body, ty);
                s.scopes.pop();
                v
            },
            |s| s.arms(on, &arms[1..], ty, line),
        )
    }

    /// The number of a variant written `Enum::Variant`, and its enum.
    pub fn variant(&self, path: &str) -> Option<(String, usize)> {
        let (ty, variant) = path.rsplit_once("::")?;
        let k = self
            .world
            .enums
            .get(ty)?
            .iter()
            .position(|(v, _)| v == variant)?;
        Some((ty.to_owned(), k))
    }

    pub fn enumerated(&mut self, ty: &str, k: usize, values: Vec<Val>, line: u32) -> Result<Val> {
        let variants = &self.world.enums[ty];
        if variants[k].1.len() != values.len() {
            return refuse(line, format!("a partial `{ty}::{}`", variants[k].0));
        }
        let mut cases = vec![Val::Never; variants.len()];
        cases[k] = Val::Tuple(values);
        Ok(Val::Enum {
            name: ty.to_owned(),
            tag: self.terms.bv(8, k as u64),
            cases,
        })
    }

    pub fn fits(
        &mut self,
        p: &Pattern,
        v: &Val,
        bound: &mut BTreeMap<String, Val>,
        line: u32,
    ) -> Result<T> {
        Ok(match (p, v) {
            (Pattern::Path(path, fields), Val::Enum { name, tag, cases }) => {
                let Some((_, k)) = self.variant(path).filter(|(ty, _)| ty == name) else {
                    return refuse(line, format!("the pattern `{path}`"));
                };
                let number = self.terms.bv(8, k as u64);
                let here = self.terms.eq(*tag, number);
                let world = self.world;
                let mut parts = vec![here];
                for (f, p) in fields {
                    let Some(at) = world.enums[name][k].1.iter().position(|(n, _)| n == f) else {
                        return refuse(line, format!("the field `{f}` of `{path}`"));
                    };
                    match &cases[k] {
                        Val::Tuple(values) => parts.push(self.fits(p, &values[at], bound, line)?),
                        _ if self.terms.as_bool(here) == Some(false) => {
                            names(p, &mut |n| drop(bound.insert(n.to_owned(), Val::Never)));
                        }
                        _ => return refuse(line, format!("the pattern `{path}` here")),
                    }
                }
                self.terms.and(&parts)
            }
            (Pattern::Path(path, fields), Val::Struct(name, values)) if path == name => {
                let mut parts = Vec::new();
                for (f, p) in fields {
                    let Some(v) = values.get(f) else {
                        return refuse(line, format!("the field `{f}` of `{path}`"));
                    };
                    parts.push(self.fits(p, v, bound, line)?);
                }
                self.terms.and(&parts)
            }
            (Pattern::Any, _) => self.terms.bool(true),
            (Pattern::Bind(name), v) => {
                bound.insert(name.clone(), v.clone());
                self.terms.bool(true)
            }
            (Pattern::Int(n), v) => self.equal(v.clone(), Val::Lit(*n), line)?,
            (Pattern::Bool(b), Val::Bool(t)) => {
                if *b {
                    *t
                } else {
                    self.terms.not(*t)
                }
            }
            (Pattern::Or(all), v) => {
                let parts = all
                    .iter()
                    .map(|p| self.fits(p, v, bound, line))
                    .collect::<Result<Vec<_>>>()?;
                self.terms.or(&parts)
            }
            (Pattern::Tuple(all), Val::Tuple(vs)) if all.len() == vs.len() => {
                let parts = all
                    .iter()
                    .zip(vs)
                    .map(|(p, v)| self.fits(p, v, bound, line))
                    .collect::<Result<Vec<_>>>()?;
                self.terms.and(&parts)
            }
            (Pattern::Tuple(all), Val::Never) => {
                all.iter()
                    .for_each(|p| names(p, &mut |n| drop(bound.insert(n.to_owned(), Val::Never))));
                self.terms.bool(true)
            }
            (Pattern::Variant(name, inner), Val::Option { some, inner: v }) => {
                match (name.as_str(), inner) {
                    ("Some", Some(p)) => {
                        let inside = self.fits(p, v, bound, line)?;
                        self.terms.and(&[*some, inside])
                    }
                    ("None", None) => self.terms.not(*some),
                    _ => return refuse(line, format!("the pattern `{name}`")),
                }
            }
            (Pattern::Variant(name, Some(p)), Val::Result { ok, good, bad }) => {
                let (tag, v) = if name == "Ok" {
                    (*ok, good)
                } else {
                    (self.terms.not(*ok), bad)
                };
                let inside = self.fits(p, v, bound, line)?;
                self.terms.and(&[tag, inside])
            }
            (_, Val::Opaque(what)) => return refuse(line, what.clone()),
            _ => return refuse(line, "this pattern"),
        })
    }

    /// Runs both sides from the same state and merges what they did.
    pub fn branch(
        &mut self,
        cond: T,
        line: u32,
        then: impl FnOnce(&mut Self) -> Result<Val>,
        otherwise: impl FnOnce(&mut Self) -> Result<Val>,
    ) -> Result<Val> {
        match self.terms.as_bool(cond) {
            Some(true) => return then(self),
            Some(false) => return otherwise(self),
            None => {}
        }
        let before = (
            self.state.clone(),
            self.scopes.clone(),
            self.stop,
            self.skip,
            self.returned,
            self.value.clone(),
        );
        let a = self.under(cond, true, then)?;
        let after = (
            std::mem::replace(&mut self.state, before.0),
            std::mem::replace(&mut self.scopes, before.1),
            std::mem::replace(&mut self.stop, before.2),
            std::mem::replace(&mut self.skip, before.3),
            std::mem::replace(&mut self.returned, before.4),
            std::mem::replace(&mut self.value, before.5),
        );
        let not = self.terms.not(cond);
        let b = self.under(not, true, otherwise)?;
        let other = std::mem::take(&mut self.state);
        self.state = self.merge_state(cond, after.0, other, line)?;
        let others = std::mem::take(&mut self.scopes);
        for (a, b) in after.1.into_iter().zip(others) {
            let merged = self.merge_map(cond, a, b, line)?;
            self.scopes.push(merged);
        }
        self.stop = self.terms.ite(cond, after.2, self.stop);
        self.skip = self.terms.ite(cond, after.3, self.skip);
        self.returned = self.terms.ite(cond, after.4, self.returned);
        let value = std::mem::replace(&mut self.value, Val::Never);
        self.value = self.merge(cond, after.5, value, line)?;
        self.merge(cond, a, b, line)
    }

    fn when_active(
        &mut self,
        line: u32,
        run: &mut dyn FnMut(&mut Self) -> Result<()>,
    ) -> Result<()> {
        let left = self.terms.or(&[self.stop, self.skip, self.returned]);
        let active = self.terms.not(left);
        self.branch(
            active,
            line,
            |s| run(s).map(|()| Val::Unit),
            |_| Ok(Val::Unit),
        )
        .map(|_| ())
    }

    fn leave_unless(&mut self, cond: T) {
        let not = self.terms.not(cond);
        self.stop = self.terms.or(&[self.stop, not]);
    }

    fn repeat(&mut self, line: u32, body: &mut dyn FnMut(&mut Self) -> Result<()>) -> Result<()> {
        let (stop, skip) = (self.stop, self.skip);
        for _ in 0..UNROLL {
            self.when_active(line, body)?;
            self.skip = skip;
            let left = self.terms.or(&[self.stop, self.returned]);
            if self.terms.as_bool(left) == Some(true) {
                self.stop = stop;
                return Ok(());
            }
        }
        refuse(
            line,
            "a loop without an interleaving point whose bound is not a literal",
        )
    }

    fn for_loop(
        &mut self,
        var: &str,
        range: Val,
        line: u32,
        body: &mut dyn FnMut(&mut Self) -> Result<()>,
    ) -> Result<()> {
        let Val::Range(lo, hi, inclusive) = range else {
            return refuse(line, "a `for` over something other than a range");
        };
        let (ty, lo, hi) = match (*lo, *hi) {
            (Val::Lit(a), Val::Lit(b)) => (None, a, b),
            (a, b) => {
                let (ty, a, b) = self.range(a, b, line)?;
                let (Some(a), Some(b)) = (self.terms.as_bv(a), self.terms.as_bv(b)) else {
                    return refuse(
                        line,
                        "a `for` without an interleaving point whose range is not literal",
                    );
                };
                (Some(ty), i128::from(a), i128::from(b))
            }
        };
        let hi = hi + i128::from(inclusive);
        if hi - lo > UNROLL as i128 {
            return refuse(
                line,
                format!(
                    "a `for` of {} iterations without an interleaving point",
                    hi - lo
                ),
            );
        }
        let (stop, skip) = (self.stop, self.skip);
        for n in lo..hi {
            let v = match &ty {
                Some(ty) => self.coerce(Val::Lit(n), ty, line)?,
                None => Val::Lit(n),
            };
            self.when_active(line, &mut |s| {
                s.scopes.push(BTreeMap::from([(var.to_owned(), v.clone())]));
                let out = body(s);
                s.scopes.pop();
                out
            })?;
            self.skip = skip;
        }
        self.stop = stop;
        Ok(())
    }

    fn block(&mut self, b: &Block, ty: Option<&Ty>) -> Result<Val> {
        self.scopes.push(BTreeMap::new());
        let out = self.block_here(b, ty);
        self.scopes.pop();
        out
    }

    fn block_here(&mut self, b: &Block, ty: Option<&Ty>) -> Result<Val> {
        for item in &b.stmts {
            let line = match item {
                Item::Let { line, .. } | Item::Unpack { line, .. } => *line,
                Item::Expr(e) => e.line,
            };
            self.when_active(line, &mut |s| {
                s.unsigned(|s| match item {
                    Item::Let {
                        name, ty, value, ..
                    } => {
                        let ty = ty.as_ref().map(|t| parse_ty(&render(t)));
                        let v = match (value, &ty) {
                            (Some(e), Some(ty)) => s.typed(e, ty)?,
                            (Some(e), None) => s.expr(e)?,
                            (None, Some(ty)) => s.fresh(ty, name),
                            (None, None) => {
                                return refuse(line, format!("`let {name};` without a type"))
                            }
                        };
                        s.scopes.last_mut().unwrap().insert(name.clone(), v);
                        Ok(())
                    }
                    Item::Unpack {
                        pattern,
                        value,
                        line,
                    } => s.unpack(pattern, value, *line),
                    Item::Expr(e) => s.expr(e).map(|_| ()),
                })
            })?;
        }
        let Some(value) = &b.value else {
            let left = self.terms.or(&[self.stop, self.skip, self.returned]);
            return Ok(if self.terms.as_bool(left) == Some(true) {
                Val::Never
            } else {
                Val::Unit
            });
        };
        let left = self.terms.or(&[self.stop, self.skip, self.returned]);
        let active = self.terms.not(left);
        self.branch(
            active,
            value.line,
            |s| s.maybe_typed(value, ty),
            |_| Ok(Val::Never),
        )
    }

    /// `let PATTERN = VALUE;` in the innermost scope.
    fn unpack(&mut self, pattern: &Pattern, value: &Expr, line: u32) -> Result<()> {
        let v = self.expr(value)?;
        let mut bound = BTreeMap::new();
        self.fits(pattern, &v, &mut bound, line)?;
        match self.scopes.last_mut() {
            Some(scope) => scope.extend(bound),
            None => return refuse(line, "a `let` with a pattern here"),
        }
        Ok(())
    }

    fn call(&mut self, name: &str, args: &[Expr], line: u32) -> Result<Val> {
        if let Some((ty, k)) = self.variant(name) {
            let world = self.world;
            let fields = &world.enums[&ty][k].1;
            if fields.len() != args.len() {
                return refuse(line, format!("the call `{name}(..)`"));
            }
            let values = args
                .iter()
                .zip(fields)
                .map(|(e, (_, ty))| self.typed(e, ty))
                .collect::<Result<_>>()?;
            return self.enumerated(&ty, k, values, line);
        }
        match (name, args) {
            ("Some", [e]) => {
                let inner = Box::new(self.expr(e)?);
                return Ok(Val::Option {
                    some: self.terms.bool(true),
                    inner,
                });
            }
            ("__dg_choose", [e]) => {
                let range = self.expr(e)?;
                return self.choose(range, None, line);
            }
            _ => {}
        }
        let world = self.world;
        let Some(f) = world.functions.get(name) else {
            return match (
                name,
                args.iter().map(|a| &*a.kind).collect::<Vec<_>>().as_slice(),
            ) {
                ("locked", [ExprKind::Name(lock)]) => {
                    match self.state.globals.get(&super::steps::held(lock)) {
                        Some(held) => Ok(held.clone()),
                        None => refuse(line, format!("`locked({lock})`, which is not a mutex")),
                    }
                }
                ("total", [ExprKind::Name(word)]) => self.total(word, line),
                _ => refuse(line, format!("the call `{name}(..)`")),
            };
        };
        if self.in_function >= 16 || f.params.len() != args.len() {
            return refuse(line, format!("the call `{name}(..)`"));
        }
        let mut scope = BTreeMap::new();
        for ((param, _, ty), arg) in f.params.iter().zip(args) {
            let read = if let ExprKind::Unary(MUTABLY, place) = &*arg.kind {
                place
            } else {
                arg
            };
            let v = self.unsigned(|s| {
                s.direct = matches!(&*read.kind, ExprKind::Name(_));
                s.typed(read, ty)
            })?;
            scope.insert(param.clone(), v);
        }
        let body = statements(&f.body, line)?;
        let no = self.terms.bool(false);
        let scopes = std::mem::replace(&mut self.scopes, vec![scope]);
        let flags = (
            std::mem::replace(&mut self.stop, no),
            std::mem::replace(&mut self.skip, no),
            std::mem::replace(&mut self.returned, no),
            std::mem::replace(&mut self.value, Val::Never),
            self.positive.take(),
        );
        self.in_function += 1;
        self.results.push(f.result.clone());
        self.borrowed.push(
            f.params
                .iter()
                .filter(|(_, by_ref, _)| *by_ref)
                .map(|(param, ..)| param.clone())
                .collect(),
        );
        let tail = self.block(&body, Some(&f.result));
        self.borrowed.pop();
        self.results.pop();
        self.in_function -= 1;
        let inner = std::mem::replace(&mut self.scopes, scopes);
        let (returned, value) = (self.returned, std::mem::replace(&mut self.value, flags.3));
        (self.stop, self.skip, self.returned, self.positive) = (flags.0, flags.1, flags.2, flags.4);
        let tail = tail?;
        for ((param, by_ref, _), arg) in f.params.iter().zip(args) {
            if *by_ref {
                let v = inner[0][param].clone();
                self.assign(arg, v)?;
            }
        }
        let out = self.merge(returned, value, tail, line)?;
        self.coerce(out, &f.result, line)
    }

    fn method(&mut self, base: &Expr, name: &str, args: &[Expr], line: u32) -> Result<Val> {
        if let ("take", []) | ("insert", [_]) = (name, args) {
            return self.mutate(base, name, args, line);
        }
        if let (ExprKind::Name(of), "into_iter") = (&*base.kind, name) {
            if self.refers(of) {
                return refuse(
                    line,
                    format!("`{of}.into_iter()`, which hands out references into `{of}`"),
                );
            }
        }
        let on = self.unsigned(|s| s.used(base))?;
        if let (Val::Procs(set), Some(label)) = (
            &on,
            name.strip_prefix("at_")
                .or(matches!(name, "started" | "done").then_some(name)),
        ) {
            let _ = label;
            let set = *set;
            let mine: Vec<usize> = (0..self.state.slots.len())
                .filter(|k| self.state.slots[*k].set == set)
                .collect();
            return match mine.as_slice() {
                [one] if !self.world.procs[set].symbolic => self.located(*one, name, line),
                _ => refuse(
                    line,
                    format!(
                        "`.{name}()` on the whole set `{}`",
                        self.world.procs[set].name
                    ),
                ),
            };
        }
        if let "at" | "added" = name {
            return self.stands(&on, name, args, line);
        }
        match (on, name, args) {
            (Val::Opaque(what), ..) => refuse(line, what),
            (Val::Proc(k), ..) => self.located(k, name, line),
            (v, "into_iter" | "iter" | "clone" | "copied" | "to_owned", []) => Ok(v),
            (Val::Words { len, .. }, "len", []) => Ok(Val::Int {
                signed: false,
                t: len,
            }),
            (Val::Array(parts), "len", []) => Ok(Val::Int {
                signed: false,
                t: self.terms.bv(64, parts.len() as u64),
            }),
            (domain, "all" | "any", [f]) => match &*f.kind {
                ExprKind::Closure(var, body)
                    if !matches!(domain, Val::Set { .. } | Val::Seq(_) | Val::Array(_)) =>
                {
                    self.quantified(domain, name == "all", var, body, line)
                }
                ExprKind::Closure(var, body) => self.over(
                    domain,
                    name == "all",
                    &Pattern::Bind(var.clone()),
                    body,
                    line,
                ),
                ExprKind::Lambda(pattern, body) => {
                    self.over(domain, name == "all", pattern, body, line)
                }
                _ => refuse(line, format!("`.{name}(..)` without a closure")),
            },
            (Val::Result { ok, .. }, "is_ok", []) => Ok(Val::Bool(ok)),
            (Val::Result { ok, .. }, "is_err", []) => Ok(Val::Bool(self.terms.not(ok))),
            (Val::Option { some, .. }, "is_some", []) => Ok(Val::Bool(some)),
            (Val::Option { some, .. }, "is_none", []) => Ok(Val::Bool(self.terms.not(some))),
            (Val::Option { some, inner }, "unwrap" | "expect", _) => {
                self.require(some, line);
                Ok(*inner)
            }
            (Val::Result { ok, good, .. }, "unwrap" | "expect", _) => {
                self.require(ok, line);
                Ok(*good)
            }
            (Val::Result { ok, bad, .. }, "unwrap_err", []) => {
                let not = self.terms.not(ok);
                self.require(not, line);
                Ok(*bad)
            }
            (Val::Int { signed, t }, _, [arg]) => {
                let w = self.terms.width(t);
                let arg = self.expr(arg)?;
                if let Some(op) = name.strip_prefix("wrapping_") {
                    let op = match op {
                        "add" => "bvadd",
                        "sub" => "bvsub",
                        "mul" => "bvmul",
                        _ => return refuse(line, format!("the method `{name}`")),
                    };
                    let b = self.int(arg, w, line)?;
                    return Ok(Val::Int {
                        signed,
                        t: self.terms.bin(op, t, b),
                    });
                }
                let b = self.int(arg, w, line)?;
                let lt = if signed { "bvslt" } else { "bvult" };
                let less = self.terms.cmp(lt, t, b);
                match name {
                    "min" => Ok(Val::Int {
                        signed,
                        t: self.terms.ite(less, t, b),
                    }),
                    "max" => Ok(Val::Int {
                        signed,
                        t: self.terms.ite(less, b, t),
                    }),
                    "saturating_sub" if !signed => {
                        let (zero, gap) = (self.terms.bv(w, 0), self.terms.bin("bvsub", t, b));
                        Ok(Val::Int {
                            signed,
                            t: self.terms.ite(less, zero, gap),
                        })
                    }
                    _ => refuse(line, format!("the method `{name}`")),
                }
            }
            (v @ (Val::Set { .. } | Val::Seq(_) | Val::Range(..)), ..) => {
                self.chained(v, name, args, line)
            }
            _ => refuse(line, format!("the method `{name}`")),
        }
    }

    /// The first value of `word` and everything that the processes added to it.
    fn total(&mut self, word: &str, line: u32) -> Result<Val> {
        let Some(first) = self.world.tallied.get(word) else {
            return refuse(line, format!("`total({word})`, which needs a word that only `fetch +=` and `fetch -=` of a fixed set of processes change"));
        };
        let (mut sum, ledger) = (*first, super::steps::tally(word));
        let mut of_sign = false;
        for slot in &self.state.slots {
            if let Some(Val::Int { signed, t }) = slot.locals.get(&ledger) {
                of_sign = *signed;
                sum = self.terms.bin("bvadd", sum, *t);
            }
        }
        Ok(Val::Int {
            signed: of_sign,
            t: sum,
        })
    }

    /// `p.at("STATEMENT")`, `p.at("STATEMENT", NTH)` and `p.added(WORD)`, which only facts use. An
    /// access also stands for the statements that keep what it returns.
    fn stands(&mut self, on: &Val, name: &str, args: &[Expr], line: u32) -> Result<Val> {
        let k = match on {
            Val::Proc(k) => *k,
            Val::Procs(set) => {
                let mut mine =
                    (0..self.state.slots.len()).filter(|k| self.state.slots[*k].set == *set);
                match (mine.next(), mine.next()) {
                    (Some(one), None) if !self.world.procs[*set].symbolic => one,
                    _ => {
                        return refuse(
                            line,
                            format!(
                                "`.{name}(..)` on the whole set `{}`",
                                self.world.procs[*set].name
                            ),
                        )
                    }
                }
            }
            _ => {
                return refuse(
                    line,
                    format!("`.{name}(..)` on something other than a process"),
                )
            }
        };
        let slot = &self.state.slots[k];
        let shape = &self.world.procs[slot.set];
        let (statement, nth) = match (
            name,
            args.iter().map(|a| &*a.kind).collect::<Vec<_>>().as_slice(),
        ) {
            ("added", [ExprKind::Name(word)]) => {
                return match slot.locals.get(&super::steps::tally(word)) {
                    Some(v) => Ok(v.clone()),
                    None => refuse(line, format!("`.added({word})`, which needs a word that only `fetch +=` and `fetch -=` of a fixed set of processes change")),
                };
            }
            ("at", [ExprKind::Text(text)]) => (text, None),
            ("at", [ExprKind::Text(text), ExprKind::Int(n, _)]) => (text, usize::try_from(*n).ok()),
            _ => return refuse(line, format!("`.{name}(..)` with these arguments")),
        };
        let wanted = crate::lexer::lex(statement)
            .map_or_else(|_| statement.clone(), |t| crate::lexer::pretty(&t));
        let whole = shape.places.iter().any(|p| p.statement == wanted);
        let access = ["fetch ", "load ", "swap ", "cas "]
            .iter()
            .any(|op| wanted.starts_with(op));
        let read = |p: &Place| {
            !whole
                && access
                && p.statement
                    .strip_suffix(wanted.as_str())
                    .is_some_and(|before| before.ends_with("= "))
        };
        let same = shape
            .places
            .iter()
            .filter(|p| p.statement == wanted || read(p));
        let at: Vec<u64> = same
            .filter(|p| nth.is_none() || p.nth == nth || (p.nth.is_none() && nth == Some(1)))
            .map(|p| p.at)
            .collect();
        if at.is_empty() {
            let known: Vec<String> = shape
                .places
                .iter()
                .map(|p| format!("`{}`", p.statement))
                .collect();
            return refuse(
                line,
                format!(
                    "the position \"{statement}\", which `{}` does not have. It stops at {}",
                    shape.name,
                    known.join(", ")
                ),
            );
        }
        let pc = slot.pc;
        let parts: Vec<T> = at
            .into_iter()
            .map(|n| {
                let n = self.terms.bv(16, n);
                self.terms.eq(pc, n)
            })
            .collect();
        Ok(Val::Bool(self.terms.or(&parts)))
    }

    pub fn located(&mut self, k: usize, name: &str, line: u32) -> Result<Val> {
        let slot = &self.state.slots[k];
        let shape = &self.world.procs[slot.set];
        let pc = slot.pc;
        let at: Vec<u64> = match name.strip_prefix("at_") {
            Some(label) => match shape.labels.get(label) {
                Some(at) => at.clone(),
                None => {
                    return refuse(
                        line,
                        format!("the label `{label}`, which `{}` never reaches", shape.name),
                    )
                }
            },
            None if name == "started" => {
                let start = self.terms.bv(16, 0);
                let waits = self.terms.eq(pc, start);
                return Ok(Val::Bool(self.terms.not(waits)));
            }
            None if name == "done" => vec![shape.done],
            None if name == "panicked" => Vec::new(),
            None => return refuse(line, format!("the process method `{name}`")),
        };
        let parts: Vec<T> = at
            .into_iter()
            .map(|n| {
                let n = self.terms.bv(16, n);
                self.terms.eq(pc, n)
            })
            .collect();
        Ok(Val::Bool(self.terms.or(&parts)))
    }

    fn bounds(&mut self, domain: &Val, line: u32) -> Result<Option<(Ty, T, T, bool)>> {
        let Val::Range(lo, hi, inclusive) = domain else {
            return Ok(None);
        };
        let (ty, lo, hi) = self.range((**lo).clone(), (**hi).clone(), line)?;
        Ok(Some((ty, lo, hi, *inclusive)))
    }

    /// `forall` and `exists`. Over a symbolic set or range the result must err on the safe side: a
    /// claim may only get stronger and a hypothesis weaker.
    fn quantified(
        &mut self,
        domain: Val,
        all: bool,
        var: &str,
        body: &Expr,
        line: u32,
    ) -> Result<Val> {
        let mut parts = Vec::new();
        let set = match &domain {
            Val::Procs(set) => Some((*set, true)),
            Val::Range(..) => {
                let (_, lo, hi, inclusive) = self.bounds(&domain, line)?.unwrap();
                let named = self.set_indexed_by(var, body);
                named
                    .filter(|set| {
                        let shape = &self.world.procs[*set];
                        shape.symbolic && !inclusive && shape.lo == lo && shape.hi == hi
                    })
                    .map(|set| (set, false))
            }
            _ => return refuse(line, "a quantifier over this domain"),
        };
        if let Some((set, as_process)) = set {
            let symbolic = self.world.procs[set].symbolic;
            if symbolic {
                let Some(positive) = self.positive.filter(|_| self.stated) else {
                    return refuse(line, INEXACT);
                };
                self.drawn = true;
                if matches!(self.reading, Reading::Assume(_)) && all != positive {
                    return Ok(Val::Bool(self.terms.fresh("quantifier", BOOL)));
                }
            }
            let (path, sure) = (self.path.len(), self.sure.len());
            let before = std::mem::take(&mut self.depth);
            let mut inner = 0;
            for k in 0..self.state.slots.len() {
                let slot = &self.state.slots[k];
                if slot.set != set {
                    continue;
                }
                let (exists, index) = (slot.exists, slot.index);
                let v = if as_process {
                    Val::Proc(k)
                } else {
                    Val::Int {
                        signed: false,
                        t: index,
                    }
                };
                self.depth = 0;
                let hazy = self.hazy;
                let v = self.through(all, !symbolic, |s| {
                    s.under(exists, true, |s| {
                        let v = s.applied(var, v, body, None)?;
                        s.truth(v, line)
                    })
                });
                inner = inner.max(self.depth);
                let v = match v {
                    Ok(v) => v,
                    Err(refusal) => {
                        self.path.truncate(path);
                        self.sure.truncate(sure);
                        return Err(refusal);
                    }
                };
                if !symbolic {
                    self.goes_on(all, v, self.hazy == hazy);
                }
                parts.push(if all {
                    self.terms.implies(exists, v)
                } else {
                    self.terms.and(&[exists, v])
                });
            }
            self.path.truncate(path);
            self.sure.truncate(sure);
            self.hazy += usize::from(symbolic);
            self.depth = before + inner + usize::from(symbolic);
            if self.depth > 2 && !matches!(self.reading, Reading::Assume(_)) {
                return refuse(
                    line,
                    "a claim that relates more than two processes of sets with a symbolic size",
                );
            }
            return Ok(Val::Bool(if all {
                self.terms.and(&parts)
            } else {
                self.terms.or(&parts)
            }));
        }
        let (ty, lo, hi, inclusive) = self.bounds(&domain, line)?.unwrap();
        let Ty::Int(w, signed) = ty else {
            unreachable!()
        };
        if let (Some(a), Some(b)) = (self.terms.as_bv(lo), self.terms.as_bv(hi)) {
            let b = b + u64::from(inclusive);
            if b.saturating_sub(a) <= 256 {
                let (path, sure) = (self.path.len(), self.sure.len());
                let untyped = matches!(&domain, Val::Range(lo, hi, _) if matches!((&**lo, &**hi), (Val::Lit(_), Val::Lit(_))));
                for n in a..b {
                    let v = if untyped {
                        Val::Lit(i128::from(n))
                    } else {
                        Val::Int {
                            signed,
                            t: self.terms.bv(w, n),
                        }
                    };
                    let hazy = self.hazy;
                    let v = self
                        .through(all, true, |s| s.applied(var, v, body, None))
                        .and_then(|v| self.truth(v, line));
                    let Ok(v) = v else {
                        self.path.truncate(path);
                        self.sure.truncate(sure);
                        return v.map(Val::Bool);
                    };
                    self.goes_on(all, v, self.hazy == hazy);
                    parts.push(v);
                }
                self.path.truncate(path);
                self.sure.truncate(sure);
                return Ok(Val::Bool(if all {
                    self.terms.and(&parts)
                } else {
                    self.terms.or(&parts)
                }));
            }
        }
        let Some(positive) = self.positive else {
            return refuse(line, INEXACT);
        };
        let skolem = match self.reading {
            Reading::Claim(_) | Reading::Seen => all == positive,
            Reading::Assume(_) => all != positive,
        };
        if !skolem && !self.stated {
            return refuse(line, INEXACT);
        }
        self.hazy += 1;
        self.drawn = true;
        let at: Vec<T> = if skolem {
            vec![self.skolem(var, Scalar::Bv(w))]
        } else {
            let known = match self.reading.clone() {
                Reading::Assume(known) => known,
                Reading::Claim(known) => {
                    self.sought = true;
                    known
                }
                Reading::Seen => (0..SEEN).map(|n| self.terms.bv(w, n)).collect(),
            };
            known
                .into_iter()
                .map(|t| self.terms.resize(t, w, false))
                .collect()
        };
        self.seeking += usize::from(!skolem);
        let (lt, le) = if signed {
            ("bvslt", "bvsle")
        } else {
            ("bvult", "bvule")
        };
        if !skolem && matches!(self.reading, Reading::Seen) {
            let most = self.terms.bv(w, SEEN);
            let zero = self.terms.bv(w, 0);
            let (low, high) = (self.terms.cmp(le, zero, lo), self.terms.cmp(lt, hi, most));
            let all_tried = self.terms.and(&[low, high]);
            parts.push(if all {
                all_tried
            } else {
                self.terms.not(all_tried)
            });
        }
        for t in at {
            let above = self.terms.cmp(le, lo, t);
            let below = self.terms.cmp(if inclusive { le } else { lt }, t, hi);
            let inside = self.terms.and(&[above, below]);
            let v = self.through(all, false, |s| {
                s.under(inside, true, |s| {
                    s.applied(var, Val::Int { signed, t }, body, None)
                })
            });
            if v.is_err() {
                self.seeking -= usize::from(!skolem);
            }
            let v = v?;
            let v = self.truth(v, line)?;
            parts.push(if all {
                self.terms.implies(inside, v)
            } else {
                self.terms.and(&[inside, v])
            });
        }
        if !skolem && matches!(self.reading, Reading::Claim(_)) {
            let t = self.terms.fresh(var, Sort::Scalar(Scalar::Bv(w)));
            let above = self.terms.cmp(le, lo, t);
            let below = self.terms.cmp(if inclusive { le } else { lt }, t, hi);
            let inside = self.terms.and(&[above, below]);
            let around = std::mem::replace(&mut self.probing, true);
            let v = self.through(all, false, |s| {
                s.under(inside, true, |s| {
                    s.applied(var, Val::Int { signed, t }, body, None)
                })
            });
            self.probing = around;
            if let Err(refusal) = v {
                self.seeking -= 1;
                return Err(refusal);
            }
        }
        self.seeking -= usize::from(!skolem);
        Ok(Val::Bool(if all {
            self.terms.and(&parts)
        } else {
            self.terms.or(&parts)
        }))
    }

    /// A run tries the next member only if the last one, of which the body says `v`, does not settle
    /// the quantifier.
    pub(super) fn goes_on(&mut self, all: bool, v: T, exact: bool) {
        let on = if all { v } else { self.terms.not(v) };
        self.path.push(on);
        if exact {
            self.sure.push(on);
        }
    }

    /// The process set that `body` indexes by exactly `var`, if any.
    fn set_indexed_by(&self, var: &str, body: &Expr) -> Option<usize> {
        let mut found = None;
        visit(body, &mut |e| {
            if let ExprKind::Index(base, index) = &*e.kind {
                if let (ExprKind::Name(base), ExprKind::Name(index)) = (&*base.kind, &*index.kind) {
                    if index == var {
                        found = found.or(self.world.procs.iter().position(|p| p.name == *base));
                    }
                }
            }
        });
        found
    }

    /// Runs `aux` code. It can change only `aux` state, so code with no meaning here makes the
    /// `aux` state it names unreadable instead of stopping the proof.
    pub fn ghost(
        &mut self,
        tokens: &[Token],
        target: Option<(&str, &Ty)>,
        line: u32,
    ) -> Result<()> {
        let (state, scopes, sites) = (self.state.clone(), self.scopes.clone(), self.sites.len());
        let flags = (
            self.stop,
            self.skip,
            self.returned,
            self.value.clone(),
            self.positive,
            self.depth,
        );
        self.ghost = true;
        let ran = match target {
            Some((_, ty)) => self.typed_tokens(tokens, ty, line).map(Some),
            None => statements(tokens, line)
                .and_then(|b| self.block(&b, None))
                .map(|_| None),
        };
        self.ghost = false;
        match (ran, target) {
            (Ok(Some(v)), Some((name, _))) => self.put_local(name, v),
            (Ok(_), _) => {}
            (Err(refusal), _) => {
                self.state = state;
                self.scopes = scopes;
                (
                    self.stop,
                    self.skip,
                    self.returned,
                    self.value,
                    self.positive,
                    self.depth,
                ) = flags;
                self.sites.truncate(sites);
                let yes = self.terms.bool(true);
                self.ghost = true;
                self.site(yes, line, Kind::Panic);
                self.unread(yes, line);
                self.ghost = false;
                let why = format!(
                    "aux state that line {} computes with {}",
                    refusal.line, refusal.what
                );
                let named: Vec<String> = tokens
                    .iter()
                    .filter(|t| t.is_ident())
                    .map(|t| t.text.clone())
                    .collect();
                for name in named
                    .iter()
                    .map(String::as_str)
                    .chain(target.map(|(n, _)| n))
                {
                    if self.world.auxes.iter().any(|a| a == name) {
                        self.state
                            .globals
                            .insert(name.to_owned(), Val::Opaque(why.clone()));
                    }
                }
                if let Some((name, _)) = target {
                    self.put_local(name, Val::Opaque(why));
                }
            }
        }
        Ok(())
    }

    fn put_local(&mut self, name: &str, v: Val) {
        let v = if vague(&v) {
            Val::Opaque(UNWRITTEN.into())
        } else {
            v
        };
        if let Some(scope) = self.scopes.iter_mut().rev().find(|s| s.contains_key(name)) {
            scope.insert(name.to_owned(), v);
        } else if let Some(me) = self.me {
            self.state.slots[me].locals.insert(name.to_owned(), v);
        }
    }

    /// A statement with no interleaving point. At the outer level a `let` writes a process local.
    /// What it writes may be read in any way later, so a quantifier in it must be exact.
    pub fn structured(
        &mut self,
        s: &Stmt,
        outer: bool,
        types: &BTreeMap<String, Ty>,
    ) -> Result<()> {
        self.unsigned(|e| e.statement(s, outer, types))
    }

    fn statement(&mut self, s: &Stmt, outer: bool, types: &BTreeMap<String, Ty>) -> Result<()> {
        let line = s.line;
        match &s.kind {
            StmtKind::Let {
                name,
                aux: true,
                rhs: Rhs::Expr(e),
                ..
            } => {
                let ty = types.get(name).cloned().unwrap_or(Ty::Unknown("?".into()));
                self.ghost(e, Some((name, &ty)), line)
            }
            StmtKind::Let { name, ty, rhs, .. } => {
                let ty = ty.as_ref().map(|t| parse_ty(&render(t))).or_else(|| {
                    if outer {
                        types.get(name).cloned()
                    } else {
                        None
                    }
                });
                let v = match (rhs, &ty) {
                    (Rhs::Expr(e), Some(ty)) => self.typed_tokens(e, ty, line)?,
                    (Rhs::Expr(e), None) => self.tokens(e, line)?,
                    (Rhs::Op(Op::Choose(range)), ty) => {
                        let range = self.tokens(range, line)?;
                        let v = self.choose(range, ty.as_ref(), line)?;
                        match ty {
                            Some(ty) => self.coerce(v, ty, line)?,
                            None => v,
                        }
                    }
                    (Rhs::Op(_), _) => return refuse(line, "a shared operation outside a step"),
                };
                if outer {
                    self.set_local(name, v, line)
                } else {
                    match self.scopes.last_mut() {
                        Some(scope) => scope.insert(name.clone(), v),
                        None => return refuse(line, "a nested `let`"),
                    };
                    Ok(())
                }
            }
            StmtKind::Assign {
                name,
                op: Op::Choose(range),
            } => {
                let range = self.tokens(range, line)?;
                let ty = match self.lookup(name, line)? {
                    Val::Int { signed, t } => Some(Ty::Int(self.terms.width(t), signed)),
                    _ => None,
                };
                let v = self.choose(range, ty.as_ref(), line)?;
                self.set_local(name, v, line)
            }
            StmtKind::Aux(tokens) => self.ghost(self.world.sets.strip(tokens), None, line),
            StmtKind::If {
                cond,
                then,
                otherwise,
            } => {
                let cond = self.tokens(cond, line)?;
                let cond = self.truth(cond, line)?;
                self.branch(
                    cond,
                    line,
                    |s| s.sequence(then, types).map(|()| Val::Unit),
                    |s| {
                        s.sequence(otherwise.as_deref().unwrap_or(&[]), types)
                            .map(|()| Val::Unit)
                    },
                )
                .map(|_| ())
            }
            StmtKind::While { cond, body } => self.repeat(line, &mut |s| {
                let cond = s.tokens(cond, line)?;
                let cond = s.truth(cond, line)?;
                s.leave_unless(cond);
                s.when_active(line, &mut |s| s.sequence(body, types))
            }),
            StmtKind::Loop { body } => self.repeat(line, &mut |s| s.sequence(body, types)),
            StmtKind::For { var, iter, body } => {
                let range = self.tokens(iter, line)?;
                self.for_loop(var, range, line, &mut |s| s.sequence(body, types))
            }
            StmtKind::Match {
                scrutinee, arms, ..
            } => {
                let on = self.tokens(scrutinee, line)?;
                self.match_arms(&on, arms, line, types)
            }
            StmtKind::Block(body) => self.sequence(body, types),
            StmtKind::Break => {
                self.stop = self.terms.bool(true);
                Ok(())
            }
            StmtKind::Continue => {
                self.skip = self.terms.bool(true);
                Ok(())
            }
            StmtKind::Rust(tokens) => {
                let b = statements(tokens, line)?;
                if let ([Item::Unpack { pattern, value, .. }], None) =
                    (b.stmts.as_slice(), &b.value)
                {
                    return self.unpack(pattern, value, line);
                }
                self.block(&b, None).map(|_| ())
            }
            StmtKind::Send {
                target, message, ..
            } => self.send(target, message, line),
            StmtKind::Start { .. } => refuse(line, "`start`"),
            _ => refuse(line, format!("the statement `{}`", s.source)),
        }
    }

    fn match_arms(
        &mut self,
        on: &Val,
        arms: &[(Tokens, Vec<Stmt>)],
        line: u32,
        types: &BTreeMap<String, Ty>,
    ) -> Result<()> {
        let Some((pattern, body)) = arms.first() else {
            let yes = self.terms.bool(true);
            self.site(yes, line, Kind::Panic);
            return Ok(());
        };
        let text = crate::sugar::toks(
            &format!("match __v {{ {} => {{}} }}", render(pattern)),
            line,
        );
        let parsed = expression(&text, line)?;
        let ExprKind::Match(_, parsed) = *parsed.kind else {
            unreachable!()
        };
        let (pattern, guard, _) = &parsed[0];
        let mut bound = BTreeMap::new();
        let mut fits = self.fits(pattern, on, &mut bound, line)?;
        if let Some(guard) = guard {
            self.scopes.push(bound.clone());
            let g = self.under(fits, true, |s| s.expr(guard));
            self.scopes.pop();
            let g = g?;
            let g = self.truth(g, line)?;
            fits = self.terms.and(&[fits, g]);
        }
        self.branch(
            fits,
            line,
            |s| {
                s.scopes.push(bound);
                let out = s.sequence(body, types);
                s.scopes.pop();
                out.map(|()| Val::Unit)
            },
            |s| {
                s.match_arms(on, &arms[1..], line, types)
                    .map(|()| Val::Unit)
            },
        )
        .map(|_| ())
    }

    pub(super) fn sequence(&mut self, body: &[Stmt], types: &BTreeMap<String, Ty>) -> Result<()> {
        self.scopes.push(BTreeMap::new());
        for stmt in body {
            if let Err(e) = self.when_active(stmt.line, &mut |s| s.structured(stmt, false, types)) {
                self.scopes.pop();
                return Err(e);
            }
        }
        self.scopes.pop();
        Ok(())
    }
}

fn named(e: &Expr) -> bool {
    let mut found = false;
    visit(e, &mut |e| found |= matches!(&*e.kind, ExprKind::Name(_)));
    found
}

pub fn scalar_of(ty: &Ty) -> Option<Scalar> {
    match ty {
        Ty::Bool => Some(Scalar::Bool),
        Ty::Int(w, _) => Some(Scalar::Bv(*w)),
        _ => None,
    }
}

/// The names that a pattern binds.
pub fn names(p: &Pattern, f: &mut dyn FnMut(&str)) {
    match p {
        Pattern::Bind(name) => f(name),
        Pattern::Variant(_, Some(p)) => names(p, f),
        Pattern::Tuple(all) | Pattern::Or(all) => all.iter().for_each(|p| names(p, f)),
        Pattern::Path(_, fields) => fields.iter().for_each(|(_, p)| names(p, f)),
        _ => {}
    }
}

pub(super) fn visit(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    let block = |b: &Block, f: &mut dyn FnMut(&Expr)| {
        for item in &b.stmts {
            match item {
                Item::Let { value: Some(e), .. }
                | Item::Unpack { value: e, .. }
                | Item::Expr(e) => visit(e, f),
                Item::Let { .. } => {}
            }
        }
        if let Some(e) = &b.value {
            visit(e, f);
        }
    };
    match &*e.kind {
        ExprKind::Unary(_, a)
        | ExprKind::Cast(a, _)
        | ExprKind::Field(a, _)
        | ExprKind::Closure(_, a)
        | ExprKind::Lambda(_, a) => visit(a, f),
        ExprKind::Binary(_, a, b)
        | ExprKind::Assign(_, a, b)
        | ExprKind::Index(a, b)
        | ExprKind::Range(a, b, _)
        | ExprKind::Repeat(a, b) => {
            visit(a, f);
            visit(b, f);
        }
        ExprKind::Call(_, args) | ExprKind::Array(args) | ExprKind::Tuple(args) => {
            args.iter().for_each(|a| visit(a, f))
        }
        ExprKind::Method(a, _, args) => {
            visit(a, f);
            args.iter().for_each(|a| visit(a, f));
        }
        ExprKind::If(c, then, otherwise) => {
            visit(c, f);
            block(then, f);
            if let Some(e) = otherwise {
                visit(e, f);
            }
        }
        ExprKind::Block(b) => block(b, f),
        ExprKind::Match(on, arms) => {
            visit(on, f);
            arms.iter().for_each(|(_, _, e)| visit(e, f));
        }
        _ => {}
    }
}
