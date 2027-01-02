//! Symbolic evaluation of a step's local Rust code over [`Terms`].
//!
//! Integer arithmetic wraps, and every place it could overflow or panic is recorded as a
//! [`Site`] with the condition that reaches it. A construct without a meaning here is refused.

pub(super) mod induction;

use crate::formal::control::vals::Vals;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::syntax::{expression, known_expression, known_statements, refuse, Block, Expr, ExprKind, Item, LoopSpec, Pattern, Refusal, Result, MUTABLY};
use super::term::{Scalar, Sort, Terms, BOOL, INT, T};
use crate::ast::{Op, Rhs, Stmt, StmtKind, Tokens};
use crate::lexer::{render, Token};
use crate::sugar::split_top;

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Unit,
    Bool,
    Int(u32, bool),
    MathInt,
    Struct(String),
    Array(Box<Ty>, String),
    Slice(Box<Ty>),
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
pub const MISTYPED: &str = "a value whose integer type is not the one declared for where it goes: annotate its `let`";
pub const UNWRITTEN: &str = "a value whose integer type is not written: annotate its `let`";

#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    Unit,
    Never,
    Bool(T),
    Int { signed: bool, t: T },
    MathInt(T),
    /// An integer literal whose type its use decides, with what the steps that computed it need of
    /// that type.
    Lit(i128, Need),
    /// One of a few such literals, each under a condition that excludes the others, with what the
    /// steps of every one of them need.
    Lits(Vec<(T, i128)>, Need),
    Struct(String, Vals),
    Array(Vec<Val>),
    /// Shared slice. Unlike a fixed array, selecting another binding
    /// changes both its length and its contents.
    Slice { elem: Ty, len: T, words: T },
    /// A scalar array as one SMT array.
    Words { elem: Ty, len: T, words: T },
    Tuple(Vec<Val>),
    Option { some: T, inner: Box<Val> },
    Result { ok: T, good: Box<Val>, bad: Box<Val> },
    Range(Box<Val>, Box<Val>, bool),
    Procs(usize),
    Proc(usize),
    /// `cases` holds what each variant would carry. Only the one that `tag` numbers means anything.
    Enum { name: String, tag: T, cases: Vec<Val> },
    /// A process by its set's number and its index.
    Pid { set: T, index: T },
    /// Which messages the network has seen.
    Map(T),
    Set { name: String, key: Ty, map: T },
    /// What an iterator chain yields.
    Seq(std::sync::Arc<super::sets::Seq>),
    /// A second name for one of a few mutable references, each under a condition that excludes the
    /// others: a parameter of the function it is in, or the data of a lock that a step holds.
    Ref(Vec<(T, String)>),
    /// A pointer the model itself made from a place it owns, as `v.as_ptr().add(k)`: the place it
    /// reads at, how far it has moved, and what the word it points at is. A read through it is the
    /// read of the place's words at the offset it stands at; a write through it is the same store.
    Ptr { root: String, steps: Vec<Step>, offset: T, elem: Ty },
    Opaque(String),
}

/// The fewest bits of the integer type of a literal that the steps computing it need. rustc gives
/// every literal of an expression the one type of its use, whichever branch runs, and each step
/// overflows, or is refused, in that type, so a type holds the result only if it holds every
/// operand and every intermediate result, and is wider than every shift amount.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Need {
    /// The most bits an operand or a result of a step takes, unsigned.
    bits: u32,
    /// One more than the largest amount a step shifts by.
    shift: u32,
    /// Whether a step negates it with `-`, which only a signed type has.
    minus: bool,
    /// Whether a step applied bitwise `!`, so a negative `n = !x` stands for the `width`-bit
    /// complement of `x` in both signed and unsigned integer types.
    flipped: bool,
}

impl Need {
    /// What `x op y = v` needs, on literals that are all at least 0. A shift amount has a type of
    /// its own, so only the width it needs counts.
    fn step(op: &str, x: i128, y: i128, v: i128) -> Need {
        match op {
            "<<" | ">>" => Need { bits: bits(x).max(bits(v)), shift: y as u32 + 1, minus: false, flipped: false },
            _ => Need { bits: bits(x).max(bits(y)).max(bits(v)), ..Need::default() },
        }
    }

    fn max(self, other: Need) -> Need {
        Need {
            bits: self.bits.max(other.bits),
            shift: self.shift.max(other.shift),
            minus: self.minus || other.minus,
            flipped: self.flipped || other.flipped,
        }
    }

    /// What a range that ends at `n` needs beside this.
    fn reaching(self, n: i128) -> Need {
        self.max(Need { bits: bits(n), ..Need::default() })
    }

    /// Whether a `width`-bit integer holds every step: a signed one takes a bit more for a value.
    fn holds(self, width: u32, signed: bool) -> bool {
        (signed || !self.minus) && self.shift <= width && self.bits + u32::from(signed) <= width
    }
}

/// How many bits `n`, at least 0, takes unsigned.
fn bits(n: i128) -> u32 {
    128 - n.max(0).leading_zeros()
}

/// What the steps of the literals in `v` need.
fn need(v: &Val) -> Need {
    match v {
        Val::Lit(_, need) | Val::Lits(_, need) => *need,
        _ => Need::default(),
    }
}

impl Val {
    /// A literal as the source writes it, which no step computed.
    pub fn lit(n: i128) -> Val {
        Val::Lit(n, Need::default())
    }
}

/// Whether `v` holds one of several literals: an expression may, a variable may not.
pub fn vague(v: &Val) -> bool {
    match v {
        Val::Lits(..) => true,
        Val::Struct(_, fields) => fields.values().any(vague),
        Val::Array(parts) | Val::Tuple(parts) => parts.iter().any(vague),
        Val::Option { inner, .. } => vague(inner),
        Val::Result { good, bad, .. } => vague(good) || vague(bad),
        _ => false,
    }
}

/// Whether `Eval::merge` gives `v` back for `v` on both branches: it refuses a few kinds of values whatever they are.
fn merges_with_itself(v: &Val) -> bool {
    match v {
        Val::Lits(..) | Val::Range(..) | Val::Procs(_) | Val::Proc(_) | Val::Seq(_) => false,
        Val::Struct(_, fields) => fields.values().all(merges_with_itself),
        Val::Array(parts) | Val::Tuple(parts) | Val::Enum { cases: parts, .. } => parts.iter().all(merges_with_itself),
        Val::Option { inner, .. } => merges_with_itself(inner),
        Val::Result { good, bad, .. } => merges_with_itself(good) && merges_with_itself(bad),
        Val::Unit | Val::Never | Val::Bool(_) | Val::Int { .. } | Val::MathInt(_) | Val::Lit(..) | Val::Slice { .. } | Val::Words { .. } => true,
        Val::Pid { .. } | Val::Map(_) | Val::Set { .. } | Val::Ref(_) | Val::Ptr { .. } | Val::Opaque(_) => true,
    }
}

/// Whether `v` has a mutable reference in it, which has no meaning outside the block that names it.
pub fn refers(v: &Val) -> bool {
    match v {
        Val::Ref(_) => true,
        Val::Struct(_, fields) => fields.values().any(refers),
        Val::Array(parts) | Val::Tuple(parts) | Val::Enum { cases: parts, .. } => parts.iter().any(refers),
        Val::Option { inner, .. } => refers(inner),
        Val::Result { good, bad, .. } => refers(good) || refers(bad),
        _ => false,
    }
}

const ESCAPES: &str = "a mutable reference that leaves the block that names it";

#[derive(Clone, Debug, PartialEq)]
pub struct Slot {
    pub set: usize,
    pub index: T,
    /// Whether the process exists: an indexed set may be smaller than its slots.
    pub exists: T,
    pub pc: T,
    pub locals: Vals,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct State {
    pub globals: Vals,
    pub slots: Vec<Slot>,
}

#[derive(Clone)]
pub struct Function {
    pub params: Vec<(String, bool, Ty)>,
    pub result: Ty,
    pub body: Vec<Token>,
    pub module: Option<String>,
    pub contract: crate::ast::FnContract,
    pub proved_summary: bool,
    pub type_params: BTreeMap<String, String>,
}

/// Active function contract being verified (for recursive `#[decreases]` checks and inductive
/// self-call summaries).
#[derive(Clone)]
pub(super) struct ActiveContract {
    pub name: String,
    pub entry_measures: Vec<(Val, u32)>,
}

/// A contract obligation checked at a function call site (callee `#[requires]`, recursive
/// `#[decreases]`) or inductive loop (`#[invariant]`, `#[decreases]`).
#[derive(Clone, Debug)]
pub(super) struct CallObligation {
    pub candidate: Option<(u32, String)>,
    pub kind: &'static str,
    pub when: T,
    pub line: u32,
    pub detail: String,
    pub extra_leaves: Vec<(String, Val)>,
}

#[derive(Clone)]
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
    /// For each lock, the positions where the process holds it, with the local that keeps which one
    /// of an array it is: what `m.held_by(p)` reads (src/parser/holders.rs).
    pub holding: BTreeMap<String, Vec<(u64, Option<String>)>>,
    /// For each `blocking for D` effect, the positions where the process waits out a call's ticks:
    /// what `p.in_effect(E)` reads.
    pub inside: BTreeMap<String, Vec<u64>>,
    /// A dormant process that another starts (`Program::gated`): the starter's set, and the places of the
    /// starter from which it has run the `start`. The process leaves its first place only while the
    /// starter stands at one of them.
    pub gate: Option<(usize, Vec<u64>)>,
    /// For each label, the places that every path from the start to them passes it at, the label's own
    /// among them: what `p.after(LABEL)` reads.
    pub after: BTreeMap<String, Vec<u64>>,
}

#[derive(Clone)]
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

/// A `monitor NAME observes TYPE { .. }` specification machine.
#[derive(Clone, Debug)]
pub struct MonitorDef {
    pub state_enum: String,
    pub observes: Ty,
    pub start: usize,
    pub vars: Vec<(String, Ty, Tokens)>,
    pub states: Vec<crate::ast::MonitorState>,
}

#[derive(Default)]
pub struct World {
    pub structs: BTreeMap<String, Vec<(String, Ty)>>,
    /// Each variant of each enum, with the names and types of its fields.
    pub enums: BTreeMap<String, Vec<Variant>>,
    pub mail: super::mail::Mail,
    pub sets: super::sets::Sets,
    pub functions: BTreeMap<String, Function>,
    /// Verified trait method summaries keyed by `(canonical_trait, method)`.
    pub trait_methods: BTreeMap<(String, String), Function>,
    /// Verified impl method summaries keyed by `(canonical_type, method)`.
    pub impl_methods: BTreeMap<(String, String), Function>,
    /// Monitors lowered from `monitor NAME observes TYPE { .. }`, keyed by `__<Name>Monitor`.
    pub monitors: BTreeMap<String, MonitorDef>,
    /// Imported type aliases mapping short or re-exported names to their canonical qualified name.
    pub aliases: BTreeMap<String, String>,
    /// Params, variants and constants.
    pub constants: Vals,
    /// An arbitrary process that a promise speaks of, and the sets of which it is the last slot.
    pub me: Option<(T, Vec<String>)>,
    /// The most that a param may be, where a constraint says so.
    pub limits: BTreeMap<T, u64>,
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

impl World {
    pub fn canonical<'a>(&'a self, name: &'a str) -> &'a str {
        let mut cur = name;
        for _ in 0..16 {
            match self.aliases.get(cur) {
                Some(next) if next != cur => cur = next.as_str(),
                _ => break,
            }
        }
        cur
    }

    pub fn same_type(&self, a: &str, b: &str) -> bool {
        a == b || self.canonical(a) == self.canonical(b)
    }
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

/// The keys at which hypotheses are instantiated, by group, and the groups that an evaluation asked
/// for. It would be the same with any others that agree on those.
#[derive(Default)]
pub struct Offered {
    keys: BTreeMap<String, Vec<Vec<T>>>,
    read: BTreeSet<String>,
}

impl Offered {
    pub fn new(keys: &BTreeMap<String, Vec<Vec<T>>>) -> Offered {
        Offered { keys: keys.clone(), read: BTreeSet::new() }
    }

    pub fn at(&mut self, group: &str) -> Vec<Vec<T>> {
        self.read.insert(group.to_owned());
        self.keys.get(group).cloned().unwrap_or_default()
    }

    /// Each group that was asked for, with its keys.
    pub fn read(self) -> Vec<(String, Vec<Vec<T>>)> {
        let Offered { mut keys, read } = self;
        read
            .into_iter()
            .map(|group| {
                let at = keys.remove(&group).unwrap_or_default();
                (group, at)
            })
            .collect()
    }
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

/// Numbers and terms that the text around a quantifier names.
#[derive(Clone, Debug, Default)]
pub(super) struct Reach {
    pub numbers: BTreeSet<u64>,
    pub words: BTreeSet<T>,
    pub fixed: BTreeMap<usize, T>,
}

/// A name for the data of a lock while a process has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Guard {
    pub name: String,
    pub lock: String,
    /// The local that keeps the index of the lock, if it is one of an array.
    pub at: Option<String>,
}

pub struct Eval<'w> {
    pub(super) search: Option<&'w mut induction::Search>,
    pub world: &'w World,
    pub terms: &'w mut Terms,
    pub state: State,
    pub old: Option<State>,
    pub me: Option<usize>,
    pub guards: Vec<Guard>,
    pub path: Vec<T>,
    pub sites: Vec<Site>,
    /// When asked for (`Some`): each decision the evaluation could not settle, as where it is taken
    /// (the path to it), its condition, and its line. The paths of a function are read off them
    /// (src/formal/control/paths.rs).
    pub branches: Option<Vec<(T, T, u32)>>,
    /// Contract obligations (callee `#[requires]` or recursive `#[decreases]`) recorded at call sites.
    pub(super) call_obligations: Vec<CallObligation>,
    /// Active function contract being verified, if any.
    pub(super) active_contract: Option<ActiveContract>,
    /// Active generic type parameter trait bounds (e.g. `"T" -> "api::Tick"`).
    pub(super) type_params: BTreeMap<String, String>,
    /// Fresh handle parameter terms mapped to their declared names.
    pub(super) fresh_handles: BTreeMap<T, String>,
    /// Entry parameter scope for `old(...)` in `#[ensures]` and loop `#[invariant]`.
    pub(super) old_scope: Option<Vals>,
    /// Path-local assumptions introduced after inductive loops (`inv && !cond`).
    pub(super) assumed: T,
    /// Some value here stands for any of several, so one choice of it does not make a real run.
    pub drawn: bool,
    /// Constraints on the fresh constants an evaluation introduced.
    pub facts: Vec<T>,
    pub room: Vec<T>,
    /// Upper bounds on unsigned terms introduced during evaluation, such as bounded `choose` draws.
    bounds: BTreeMap<T, u64>,
    /// Fresh terms introduced by `choose(...)`, in evaluation order.
    pub choices: Vec<T>,
    /// What each `danger_rt::quiet()` of an `idle` process's step read: a choice that the system
    /// makes true only where no other process can step (`steps::build`).
    pub quiet: Vec<T>,
    /// Largest term-count delta recorded for a call or loop during evaluation: `(label, line, terms)`.
    pub largest_subterm: Option<(String, u32, usize)>,
    pub reading: Reading,
    /// The keys at which a hypothesis about messages or a set is instantiated.
    pub known: Offered,
    /// The arbitrary values at which a claim is judged.
    pub skolems: Vec<T>,
    /// Those of an earlier reading of the same claim, to be used again in the same order. The values
    /// under something that had to be looked for are always new.
    pub again: VecDeque<T>,
    /// Whether an `exists` over a range had to be looked for, and in how many the evaluation is.
    /// For a [`Reading::Seen`], the members at which an `exists` was read, and whether each one does.
    pub tried: Vec<(String, u64, T)>,
    /// For the same, whether one was read at the processes that have slots, of a set that may have more.
    pub unshown: bool,
    pub sought: bool,
    pub(super) seeking: usize,
    /// A claim was judged at the known messages or elements only, though others may exist.
    pub partial: bool,
    /// The message that the step receives.
    pub incoming: Option<super::mail::Incoming>,
    pub(super) scopes: Vec<Vals>,
    /// In how many searches that may end either way it is.
    pub(super) settling: usize,
    /// The words from which such a search through a set takes members to look at.
    pub(super) reached: Option<Reach>,
    /// How many `while` and `loop` it is in, whose end the limits of the params may decide.
    repeating: usize,
    pub(super) in_function: usize,
    /// Module prefix of each active function or constant evaluation, innermost last.
    pub modules: Vec<Option<String>>,
    /// The `&mut` parameters of each function being followed, the innermost last.
    borrowed: Vec<BTreeSet<String>>,
    /// Whether the expression read next stands where a mutable reference is used and not renamed.
    direct: bool,
    results: Vec<Ty>,
    pub(super) ghost: bool,
    pub(super) stop: T,
    pub(super) skip: T,
    pub(super) returned: T,
    pub(super) value: Val,
    /// Whether what it reads now makes a predicate more true, or less. Nothing says so outside a
    /// predicate: there a value must be exact.
    pub(super) positive: Option<bool>,
    /// Whether it reads a predicate, and not what a program does.
    pub(super) stated: bool,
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
    /// Whether evaluation read the `known` cell list inside `Reading::Assume(known)`.
    pub used_cells: bool,
    /// Fresh message keys created for generic quantifiers over messages during this evaluation.
    pub msg_keys: Vec<(usize, Vec<T>)>,
}

const UNROLL: usize = 512;
/// The most iterations of a `for` over a literal range, which is unrolled: enough to walk an array
/// of a few thousand words, such as a model's whole world, word by word.
const FOR_UNROLL: i128 = 4096;
const ENDLESS: &str = "a loop without an interleaving point that may take more than 512 turns: its bound has to be a literal, or a param that a `constraint` keeps below one, as in `constraint N <= 8;`";
/// How many members that its body names a search is tried at.
const NAMED: usize = 8;
/// How many values a choice may have whose integer type is not written.
const UNTYPED: i128 = 32;

/// [`read_ty`], read once: the same few types are asked for at every step.
pub fn parse_ty(text: &str) -> Ty {
    thread_local! {
        static KNOWN: std::cell::RefCell<std::collections::HashMap<String, Ty>> = std::cell::RefCell::default();
    }
    if let Some(ty) = KNOWN.with(|all| all.borrow().get(text).cloned()) {
        return ty;
    }
    let ty = read_ty(text);
    KNOWN.with(|all| all.borrow_mut().insert(text.to_owned(), ty.clone()));
    ty
}

fn read_ty(text: &str) -> Ty {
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
        "str" => return Ty::Slice(Box::new(Ty::Int(8, false))),
        "Int" | "danger_rt::Int" => return Ty::MathInt,
        "i8" => return int(8, true),
        "i16" => return int(16, true),
        "i32" => return int(32, true),
        "i64" | "isize" => return int(64, true),
        "u128" | "i128" => return Ty::Unknown(text.into()),
        _ => {}
    }
    let Ok(tokens) = crate::lexer::lex(text) else { return Ty::Unknown(text.into()) };
    if tokens.first().is_some_and(|t| t.is("&")) {
        let mut rest = &tokens[1..];
        if rest.first().is_some_and(|t| t.kind == crate::lexer::Kind::Lifetime) {
            rest = &rest[1..];
        }
        if rest.first().is_some_and(|t| t.is("mut")) {
            rest = &rest[1..];
        }
        if rest.len() == 1 && rest[0].is("str") {
            return Ty::Slice(Box::new(Ty::Int(8, false)));
        }
        if rest.first().is_some_and(|t| t.is("[")) && rest.last().is_some_and(|t| t.is("]")) {
            let parts = split_top(&rest[1..rest.len() - 1], ";");
            if let [elem, len] = parts.as_slice() {
                return Ty::Array(Box::new(parse_ty(&render(elem))), render(len));
            }
            if let [elem] = parts.as_slice() {
                return Ty::Slice(Box::new(parse_ty(&render(elem))));
            }
        }
    }
    let inside = |from: usize| render(&tokens[from..tokens.len() - 1]);
    if tokens.first().is_some_and(|t| t.is("[")) && tokens.last().is_some_and(|t| t.is("]")) {
        let parts = split_top(&tokens[1..tokens.len() - 1], ";");
        if let [elem, len] = parts.as_slice() {
            return Ty::Array(Box::new(parse_ty(&render(elem))), render(len));
        }
    }
    if tokens.first().is_some_and(|t| t.is("(")) && tokens.last().is_some_and(|t| t.is(")")) {
        let parts = split_top(&tokens[1..tokens.len() - 1], ",");
        return Ty::Tuple(parts.iter().filter(|p| !p.is_empty()).map(|p| parse_ty(&render(p))).collect());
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
        if tokens[0].is("Vec") {
            return Ty::Slice(Box::new(parse_ty(&inside(2))));
        }
        if tokens[0].is("Option") {
            return Ty::Option(Box::new(parse_ty(&inside(2))));
        }
        if tokens[0].is("Result") {
            let parts = split_top(&tokens[2..tokens.len() - 1], ",");
            if let [good, bad] = parts.as_slice() {
                return Ty::Result(Box::new(parse_ty(&render(good))), Box::new(parse_ty(&render(bad))));
            }
        }
    }
    if !tokens.is_empty()
        && tokens.len() % 2 == 1
        && tokens.iter().enumerate().all(|(i, t)| if i % 2 == 0 { t.is_ident() } else { t.is("::") })
    {
        let mut path: String = tokens.iter().map(|t| t.text.as_str()).collect();
        while let Some(rest) = path.strip_prefix("self::").or_else(|| path.strip_prefix("crate::")) {
            path = rest.to_owned();
        }
        return Ty::Struct(path);
    }
    Ty::Unknown(text.into())
}

#[derive(Clone, Debug, PartialEq)]
pub enum Step {
    Field(String),
    Index(Val),
}

impl<'w> Eval<'w> {
    pub fn new(world: &'w World, terms: &'w mut Terms, state: State) -> Self {
        let no = terms.bool(false);
        let yes = terms.bool(true);
        Eval {
            search: None,
            world,
            terms,
            state,
            old: None,
            me: None,
            guards: Vec::new(),
            path: Vec::new(),
            sites: Vec::new(),
            branches: None,
            call_obligations: Vec::new(),
            active_contract: None,
            type_params: BTreeMap::new(),
            fresh_handles: BTreeMap::new(),
            old_scope: None,
            assumed: yes,
            drawn: false,
            facts: Vec::new(),
            room: Vec::new(),
            bounds: BTreeMap::new(),
            choices: Vec::new(),
            quiet: Vec::new(),
            largest_subterm: None,
            reading: Reading::Claim(Vec::new()),
            known: Offered::default(),
            skolems: Vec::new(),
            again: VecDeque::new(),
            sought: false,
            tried: Vec::new(),
            unshown: false,
            seeking: 0,
            partial: false,
            incoming: None,
            scopes: Vec::new(),
            settling: 0,
            reached: None,
            repeating: 0,
            in_function: 0,
            modules: Vec::new(),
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
            used_cells: false,
            msg_keys: Vec::new(),
        }
    }

    pub(super) fn site(&mut self, when: T, line: u32, kind: Kind) {
        let fails = when;
        let mut all = self.path.clone();
        if self.terms.as_bool(self.assumed) != Some(true) {
            all.push(self.assumed);
        }
        all.push(when);
        let when = self.terms.and(&all);
        let kind = if self.ghost && kind == Kind::Panic { Kind::Ghost } else { kind };
        if self.stated && (self.probing || self.sure.len() < self.path.len()) {
            let mut sure = self.sure.clone();
            sure.push(fails);
            let when = self.terms.and(&sure);
            if self.terms.as_bool(when) != Some(false) {
                self.risks.push(Site { when, line, kind, reached: Reached::Maybe });
            }
        }
        if !self.probing && self.terms.as_bool(when) != Some(false) {
            let reached = match (self.stated && self.loose == 0 && self.sure.len() == self.path.len(), self.leaning) {
                (false, _) => Reached::Maybe,
                (true, 0) => Reached::Always,
                (true, _) => Reached::IfTrue,
            };
            self.sites.push(Site { when, line, kind, reached });
        }
    }

    /// Evaluates what a run gets to only if `cond` holds, which is `exact` or may be so for another
    /// reason.
    pub(super) fn under<X>(&mut self, cond: T, exact: bool, run: impl FnOnce(&mut Self) -> Result<X>) -> Result<X> {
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

    /// Runs what the program runs only where `cond` holds. Where it may write (`writes`), all that it
    /// wrote stays as it was elsewhere.
    pub(super) fn only_where(&mut self, cond: T, exact: bool, writes: bool, line: u32, run: impl FnOnce(&mut Self) -> Result<Val>) -> Result<Val> {
        if !writes {
            return self.under(cond, exact, run);
        }
        let before = (self.state.clone(), self.scopes.clone(), self.stop, self.skip, self.returned, self.assumed, self.value.clone());
        let out = self.under(cond, exact, run)?;
        let jumps = (self.stop, self.skip, self.returned, self.assumed) == (before.2, before.3, before.4, before.5);
        if jumps && self.state == before.0 && self.scopes == before.1 && self.value == before.6 {
            return Ok(out);
        }
        let after = (
            std::mem::replace(&mut self.state, before.0),
            std::mem::replace(&mut self.scopes, before.1),
            std::mem::replace(&mut self.stop, before.2),
            std::mem::replace(&mut self.skip, before.3),
            std::mem::replace(&mut self.returned, before.4),
            std::mem::replace(&mut self.assumed, before.5),
            std::mem::replace(&mut self.value, before.6),
        );
        self.rejoin(cond, after, line)?;
        Ok(out)
    }

    /// Runs `e` where its value is all that the proof follows: `e` is read more than once there, or in
    /// another order than Rust's, or for one member that stands for all. It is refused if it changes
    /// anything, which is seen by what it did and not by how it is written.
    pub(super) fn still<X>(&mut self, e: &Expr, place: &str, run: impl FnOnce(&mut Self) -> Result<X>) -> Result<X> {
        if !writes(e) {
            return run(self);
        }
        let before = (self.state.clone(), self.scopes.clone(), self.stop, self.skip, self.returned);
        let out = run(self)?;
        if self.state != before.0 || self.scopes != before.1 || (self.stop, self.skip, self.returned) != (before.2, before.3, before.4) {
            return refuse(e.line, format!("a change to a variable, or a jump, inside {place}: make it a statement of its own"));
        }
        Ok(out)
    }

    /// The same for the body of a closure that runs for some members and not for others, where a loop
    /// taken to end may be one that no run enters.
    fn still_body<X>(&mut self, e: &Expr, place: &str, run: impl FnOnce(&mut Self) -> Result<X>) -> Result<X> {
        let assumed = self.assumed;
        let out = self.still(e, place, run)?;
        if self.assumed != assumed {
            return refuse(e.line, format!("a loop inside {place} that may not end"));
        }
        Ok(out)
    }

    /// Code that may do anything when `when` holds.
    pub fn unread(&mut self, when: T, line: u32) {
        self.site(when, line, Kind::Unread);
    }

    /// Evaluates the values that a message shows when `when` holds.
    fn shown(&mut self, values: &[Vec<Token>], when: T, line: u32) {
        for value in values {
            let before = (self.state.clone(), self.scopes.clone(), self.stop, self.skip, self.returned, self.assumed);
            let named = value.len() > 2 && value[0].is_ident() && value[1].is("=");
            let _ = self.under(when, true, |s| {
                let (sites, risks) = (s.sites.len(), s.risks.len());
                let text = if named { &value[2..] } else { value };
                let read = known_expression(text, line).and_then(|e| s.still(&e, "a message", |s| s.unsigned(|s| s.tokens(text, line))));
                if read.is_err() {
                    s.sites.truncate(sites);
                    s.risks.truncate(risks);
                    let yes = s.terms.bool(true);
                    s.unread(yes, line);
                }
                Ok(())
            });
            // What a message does is no part of a run that goes on.
            (self.state, self.scopes, self.stop, self.skip, self.returned, self.assumed) = before;
        }
    }

    pub fn require(&mut self, holds: T, line: u32) {
        let fails = self.terms.not(holds);
        self.site(fails, line, Kind::Panic);
    }

    pub fn fresh(&mut self, ty: &Ty, name: &str) -> Val {
        match ty {
            Ty::Pid => Val::Pid {
                set: self.terms.fresh(&format!("{name}.set"), Sort::Scalar(Scalar::Bv(8))),
                index: self.terms.fresh(name, Sort::Scalar(Scalar::Bv(64))),
            },
            Ty::Set(key) => {
                let map = self.terms.fresh(name, Sort::Map(Scalar::Bool));
                Val::Set { name: name.to_owned(), key: (**key).clone(), map }
            }
            Ty::Struct(s) => {
                let resolved = self
                    .resolve_candidates(s)
                    .into_iter()
                    .find(|c| self.world.enums.contains_key(c) || self.world.structs.contains_key(c))
                    .unwrap_or_else(|| s.clone());
                if self.world.enums.contains_key(&resolved) {
                    let world = self.world;
                    let tag = self.terms.fresh(&format!("{name} variant"), Sort::Scalar(Scalar::Bv(8)));
                    let cases = world.enums[&resolved].iter().map(|(v, fields)| {
                        let field = |s: &mut Self, (f, ty): &(String, Ty)| s.fresh(ty, &format!("{name}.{v}.{f}"));
                        Val::Tuple(fields.iter().map(|f| field(self, f)).collect())
                    });
                    Val::Enum { name: resolved, cases: cases.collect(), tag }
                } else if let Some(fields) = self.world.structs.get(&resolved) {
                    Val::Struct(
                        resolved,
                        fields.clone().iter().map(|(f, ty)| (f.clone(), self.fresh(ty, &format!("{name}.{f}")))).collect(),
                    )
                } else {
                    Val::Opaque(format!("the type `{s}` of `{name}`"))
                }
            }
            Ty::Unit => Val::Unit,
            Ty::Bool => Val::Bool(self.terms.fresh(name, BOOL)),
            Ty::MathInt => Val::MathInt(self.terms.fresh(name, INT)),
            Ty::Int(w, signed) => Val::Int { signed: *signed, t: self.terms.fresh(name, Sort::Scalar(Scalar::Bv(*w))) },
            Ty::Slice(elem) => match scalar_of(elem) {
                Some(sort) => Val::Slice {
                    elem: (**elem).clone(),
                    len: self.terms.fresh(&format!("{name}.len()"), Sort::Scalar(Scalar::Bv(64))),
                    words: self.terms.fresh(name, Sort::Array(sort)),
                },
                None => Val::Opaque(format!("slice of compound values in {name}")),
            },
            Ty::Array(elem, len) => match self.array_len(len) {
                Ok(Err(count)) if count <= 16 => {
                    Val::Array((0..count).map(|k| self.fresh(elem, &format!("{name}[{k}]"))).collect())
                }
                Ok(len) => match scalar_of(elem) {
                    Some(sort) => {
                        let len = match len {
                            Ok(t) => t,
                            Err(count) => self.terms.bv(64, count),
                        };
                        Val::Words { elem: (**elem).clone(), len, words: self.terms.fresh(name, Sort::Array(sort)) }
                    }
                    None => Val::Opaque(format!("`{name}`, a long array of compound values")),
                },
                Err(_) => Val::Opaque(format!("the length `{len}` of `{name}`")),
            },
            Ty::Tuple(parts) => {
                Val::Tuple(parts.iter().enumerate().map(|(k, ty)| self.fresh(ty, &format!("{name}.{k}"))).collect())
            }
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
            Ty::MathInt => Val::MathInt(self.terms.int(0)),
            Ty::Int(w, signed) => Val::Int { signed: *signed, t: self.terms.bv(*w, 0) },
            Ty::Tuple(parts) => Val::Tuple(parts.iter().map(|ty| self.zero(ty, name)).collect()),
            Ty::Option(inner) => {
                Val::Option { some: self.terms.bool(false), inner: Box::new(self.fresh(inner, name)) }
            }
            Ty::Pid => Val::Pid { set: self.terms.bv(8, 0), index: self.terms.bv(64, 0) },
            Ty::Set(key) => {
                let no = self.terms.bool(false);
                Val::Set { name: name.to_owned(), key: (**key).clone(), map: self.terms.constant_map(no) }
            }
            Ty::Slice(elem) => match scalar_of(elem) {
                Some(_) => {
                    let default_word = match &**elem {
                        Ty::Int(w, _) => self.terms.bv(*w, 0),
                        Ty::Bool => self.terms.bool(false),
                        _ => unreachable!(),
                    };
                    Val::Slice { elem: (**elem).clone(), len: self.terms.bv(64, 0), words: self.terms.constant_array(default_word) }
                }
                None => self.fresh(ty, name),
            },
            Ty::Struct(s) => {
                let resolved = self
                    .resolve_candidates(s)
                    .into_iter()
                    .find(|c| self.world.enums.contains_key(c) || self.world.structs.contains_key(c))
                    .unwrap_or_else(|| s.clone());
                if self.world.enums.contains_key(&resolved) {
                    let world = self.world;
                    let case = |e: &mut Self, fields: &Vec<(String, Ty)>| Val::Tuple(fields.iter().map(|(_, ty)| e.zero(ty, name)).collect());
                    let cases = world.enums[&resolved].iter().map(|(_, fields)| case(self, fields)).collect();
                    Val::Enum { name: resolved, tag: self.terms.bv(8, 0), cases }
                } else if let Some(fields) = self.world.structs.get(&resolved) {
                    let fields = fields.clone();
                    let values = fields
                        .iter()
                        .map(|(f, fty)| (f.clone(), self.zero(fty, &format!("{name}.{f}"))))
                        .collect();
                    Val::Struct(resolved, values)
                } else {
                    self.fresh(ty, name)
                }
            }
            Ty::Array(elem, len) => match (self.array_len(len), &**elem) {
                (Ok(Err(count)), _) if count <= 16 => Val::Array((0..count).map(|_| self.zero(elem, name)).collect()),
                (Ok(len), Ty::Bool | Ty::Int(..)) => {
                    let len = len.unwrap_or_else(|count| self.terms.bv(64, count));
                    let zero = match &**elem {
                        Ty::Int(w, _) => self.terms.bv(*w, 0),
                        _ => self.terms.bool(false),
                    };
                    Val::Words { elem: (**elem).clone(), len, words: self.terms.constant_array(zero) }
                }
                _ => self.fresh(ty, name),
            },
            _ => self.fresh(ty, name),
        }
    }

    fn array_len(&mut self, text: &str) -> Result<std::result::Result<T, u64>> {
        let tokens = crate::lexer::lex(text).map_err(|_| Refusal { line: 0, what: text.into() })?;
        let e = expression(&tokens, 0)?;
        let v = self.expr(&e)?;
        let t = self.int(v, 64, 0)?;
        Ok(match self.terms.as_bv(t) {
            Some(count) => Err(count),
            None => Ok(t),
        })
    }

    /// The width of a row that a Vec of rows holds, as the written constant the type names.
    fn row_width(&mut self, width: &str, line: u32) -> Result<u64> {
        let shape = self.array_len(width)?;
        match shape {
            Err(count) if count > 0 => Ok(count),
            _ => refuse(line, "a `Vec` of rows whose width is not a written constant"),
        }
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
            Val::Lit(n, need) => self.literal(n, need, width, false, line),
            Val::Lits(all, need) => self.chosen(&all, need, width, false, line),
            Val::Int { t, .. } if self.terms.width(t) == width => Ok(t),
            Val::Never => Ok(self.terms.bv(width, 0)),
            Val::Opaque(what) => refuse(line, what),
            _ => refuse(line, format!("an expression that is not a {width}-bit integer")),
        }
    }

    pub fn coerce(&mut self, v: Val, ty: &Ty, line: u32) -> Result<Val> {
        match (v, ty) {
            (v @ Val::Seq(_), Ty::Int(..)) if !self.stated => match self.number(v, line)? {
                Val::Seq(_) => refuse(line, MISTYPED),
                v => self.coerce(v, ty, line),
            },
            (Val::Lit(n, need), Ty::Int(w, signed)) => Ok(Val::Int { signed: *signed, t: self.literal(n, need, *w, *signed, line)? }),
            (Val::Lit(n, _), Ty::MathInt) => Ok(Val::MathInt(self.terms.int(n))),
            (Val::Lits(all, _), Ty::MathInt) => Ok(Val::MathInt(self.picked_int(&all))),
            (Val::Int { signed, t }, Ty::MathInt) => Ok(Val::MathInt(self.terms.bv_to_int(t, signed))),
            (Val::MathInt(t), Ty::MathInt) => Ok(Val::MathInt(t)),
            (Val::MathInt(_), Ty::Int(..) | Ty::Bool | Ty::Array(..) | Ty::Tuple(..) | Ty::Option(..) | Ty::Result(..) | Ty::Struct(..) | Ty::Pid) => refuse(line, MISTYPED),
            (Val::Lits(all, need), Ty::Int(w, signed)) => Ok(Val::Int { signed: *signed, t: self.chosen(&all, need, *w, *signed, line)? }),
            (Val::Int { signed, t }, Ty::Int(w, declared)) if signed != *declared || self.terms.width(t) != *w => refuse(line, MISTYPED),
            (v @ Val::Slice { .. }, Ty::Slice(_)) if self.val_matches_ty(&v, ty) => Ok(v),
            (Val::Slice { elem: Ty::Unknown(s), len, .. }, Ty::Slice(elem)) if s.is_empty() && self.terms.as_bv(len) == Some(0) => {
                self.empty_slice(elem, line)
            }
            (Val::Words { elem: actual, len, words }, Ty::Slice(elem)) if actual == **elem => {
                Ok(Val::Slice { elem: actual, len, words })
            }
            (Val::Array(parts), Ty::Slice(elem)) => {
                let parts: Vec<Val> = parts.into_iter().map(|p| self.coerce(p, elem, line)).collect::<Result<_>>()?;
                let default_word = match &**elem {
                    Ty::Int(w, _) => self.terms.bv(*w, 0),
                    Ty::Bool => self.terms.bool(false),
                    _ => return refuse(line, "a slice of compound values"),
                };
                let len = self.terms.bv(64, parts.len() as u64);
                let mut words = self.terms.constant_array(default_word);
                for (k, p) in parts.into_iter().enumerate() {
                    let (k, p) = (self.terms.bv(64, k as u64), self.word(p, line)?);
                    words = self.terms.store(words, k, p);
                }
                Ok(Val::Slice { elem: (**elem).clone(), len, words })
            }
            (Val::Slice { .. }, _) | (_, Ty::Slice(_)) => refuse(line, "mismatched slice type"),
            (Val::Array(parts), Ty::Array(elem, len)) => {
                let shape = self.array_len(len)?;
                match &shape {
                    Err(count) if parts.len() as u64 != *count => {
                        return refuse(line, format!("mismatched array length (expected {count}, found {})", parts.len()));
                    }
                    Ok(t) if self.terms.as_bv(*t).is_some_and(|count| parts.len() as u64 != count) => {
                        return refuse(line, format!("mismatched array length (expected {}, found {})", self.terms.as_bv(*t).unwrap(), parts.len()));
                    }
                    _ => {}
                }
                let parts: Vec<Val> = parts.into_iter().map(|p| self.coerce(p, elem, line)).collect::<Result<_>>()?;
                match shape {
                    Err(count) if count <= 16 => Ok(Val::Array(parts)),
                    shape => {
                        let Some(sort) = scalar_of(elem) else { return refuse(line, "a long array of compound values") };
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
                        Ok(Val::Words { elem: (**elem).clone(), len, words })
                    }
                }
            }
            (Val::Words { elem: actual, len: actual_len, words }, Ty::Array(elem, len)) => {
                if actual != **elem {
                    return refuse(line, MISTYPED);
                }
                let shape = self.array_len(len)?;
                match (&shape, self.terms.as_bv(actual_len)) {
                    (Err(count), Some(found)) if *count != found => {
                        return refuse(line, format!("mismatched array length (expected {count}, found {found})"));
                    }
                    (Ok(t), Some(found)) if self.terms.as_bv(*t).is_some_and(|count| count != found) => {
                        return refuse(line, format!("mismatched array length (expected {}, found {found})", self.terms.as_bv(*t).unwrap()));
                    }
                    _ => {}
                }
                Ok(Val::Words { elem: actual, len: actual_len, words })
            }
            (Val::Option { some, inner }, Ty::Option(ty)) => {
                let inner = match *inner {
                    Val::Never => self.fresh(ty, "absent"),
                    v => self.coerce(v, ty, line)?,
                };
                Ok(Val::Option { some, inner: Box::new(inner) })
            }
            (Val::Tuple(parts), Ty::Tuple(tys)) => {
                if parts.len() != tys.len() {
                    return refuse(line, format!("mismatched tuple length (expected {}, found {})", tys.len(), parts.len()));
                }
                Ok(Val::Tuple(parts.into_iter().zip(tys).map(|(p, ty)| self.coerce(p, ty, line)).collect::<Result<_>>()?))
            }
            (Val::Ref(_), Ty::Int(..) | Ty::Bool) => refuse(line, "a mutable reference where its value belongs: write `*` before it"),
            (Val::Int { .. } | Val::Lit(..) | Val::Lits(..), Ty::Bool) | (Val::Bool(_), Ty::Int(..)) => refuse(line, MISTYPED),
            (Val::Array(..) | Val::Words { .. }, Ty::Int(..) | Ty::Bool | Ty::Tuple(..) | Ty::Option(..) | Ty::Result(..) | Ty::Struct(..) | Ty::Pid) => {
                refuse(line, "mismatched types: found an array")
            }
            (Val::Tuple(..), Ty::Int(..) | Ty::Bool | Ty::Array(..) | Ty::Option(..) | Ty::Result(..) | Ty::Struct(..) | Ty::Pid) => {
                refuse(line, "mismatched types: found a tuple")
            }
            (Val::Unit, Ty::Int(..) | Ty::Bool | Ty::Array(..) | Ty::Option(..) | Ty::Result(..) | Ty::Struct(..) | Ty::Pid) => {
                refuse(line, "mismatched types: expected a value, found `()`")
            }
            (Val::Unit, Ty::Tuple(tys)) if !tys.is_empty() => refuse(line, "mismatched types: expected a tuple, found `()`"),
            (Val::Struct(name, _), Ty::Struct(expected)) if !self.world.same_type(&name, expected) => {
                refuse(line, format!("mismatched types: expected `{expected}`, found `{name}`"))
            }
            (Val::Enum { name, .. }, Ty::Struct(expected)) if !self.world.same_type(&name, expected) => {
                refuse(line, format!("mismatched types: expected `{expected}`, found `{name}`"))
            }
            (v, _) => Ok(v),
        }
    }

    /// Whether `v` is an integer of another type than `like`, which the program cannot mean.
    pub(super) fn mistyped(&self, like: &Val, v: &Val) -> bool {
        match (like, v) {
            (Val::Int { signed, t }, Val::Int { signed: other, t: u }) => signed != other || self.terms.width(*t) != self.terms.width(*u),
            (Val::MathInt(_), Val::MathInt(_) | Val::Lit(..) | Val::Lits(..)) => false,
            (Val::MathInt(_), _) | (_, Val::MathInt(_)) => true,
            (Val::Int { signed, t }, Val::Lit(n, need)) => {
                let w = self.terms.width(*t);
                !fits(*n, w, *signed) || !need.holds(w, *signed)
            }
            (Val::Int { signed, t }, Val::Lits(all, need)) => {
                let w = self.terms.width(*t);
                all.iter().any(|(_, n)| !fits(*n, w, *signed)) || !need.holds(w, *signed)
            }
            // `shaped` gives the literals inside the same shapes the type beside them.
            (Val::Tuple(old), Val::Tuple(new)) | (Val::Enum { cases: old, .. }, Val::Enum { cases: new, .. }) => {
                old.iter().zip(new).any(|(o, n)| self.mistyped(o, n))
            }
            (Val::Option { inner: old, .. }, Val::Option { inner, .. }) => self.mistyped(old, inner),
            _ => false,
        }
    }

    /// Whether `e` reads a local whose value is a literal with no written type, as `let x = 200;`
    /// binds. A typed name, such as the `edge` of `if edge == 3 { 7 } else { 8 }`, does not count:
    /// the literals beside it take the type the context expects.
    fn literal_name(&self, e: &Expr) -> bool {
        let mut found = false;
        visit(e, &mut |e| {
            if let ExprKind::Name(name) = &*e.kind {
                let local = self.scopes.iter().rev().find_map(|s| s.get(name.as_str()))
                    .or_else(|| self.me.and_then(|me| self.state.slots[me].locals.get(name.as_str())));
                found |= matches!(local, Some(Val::Lit(..) | Val::Lits(..)));
            }
        });
        found
    }

    /// The literal `n` as a `width`-bit word, refused when it or a step that computed it does not
    /// fit, as rustc refuses it or the step overflows.
    pub fn literal(&mut self, n: i128, need: Need, width: u32, signed: bool, line: u32) -> Result<T> {
        if !literal_fits(n, need, width, signed) {
            return refuse(line, format!("a literal {n} that does not fit a {width}-bit integer"));
        }
        if !need.holds(width, signed) {
            return refuse(line, format!("a literal {n} computed by a step that does not fit a {width}-bit integer"));
        }
        Ok(self.terms.bv(width, n as u64))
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
            (Val::Int { signed, t }, Val::Lit(n, _)) => {
                let w = self.terms.width(*t);
                Val::Int { signed: *signed, t: self.terms.bv(w, n as u64) }
            }
            (Val::MathInt(_), Val::Lit(n, _)) => Val::MathInt(self.terms.int(n)),
            (Val::MathInt(_), Val::Lits(all, _)) => Val::MathInt(self.picked_int(&all)),
            (Val::MathInt(_), Val::Int { signed, t }) => Val::MathInt(self.terms.bv_to_int(t, signed)),
            (Val::Int { signed, t }, Val::Lits(all, _)) => {
                let w = self.terms.width(*t);
                Val::Int { signed: *signed, t: self.picked(&all, w) }
            }
            (Val::Enum { cases: old, .. }, Val::Enum { name, tag, cases }) => {
                let cases = old.iter().zip(cases).map(|(o, n)| if matches!(n, Val::Never) { o.clone() } else { self.shaped(o, n) }).collect();
                Val::Enum { name, tag, cases }
            }
            (Val::Set { name, key, .. }, Val::Set { map, .. }) => Val::Set { name: name.clone(), key: key.clone(), map },
            (Val::Option { inner: old, .. }, Val::Option { some, inner }) => {
                let inner = match *inner {
                    Val::Never => (**old).clone(),
                    v => self.shaped(old, v),
                };
                Val::Option { some, inner: Box::new(inner) }
            }
            (Val::Tuple(old), Val::Tuple(new)) if old.len() == new.len() => {
                Val::Tuple(old.iter().zip(new).map(|(o, n)| self.shaped(o, n)).collect())
            }
            (_, v) => v,
        }
    }

    /// The literals that `v` may be, and when.
    fn options(&mut self, v: Val) -> Vec<(T, i128)> {
        match v {
            Val::Lit(n, _) => vec![(self.terms.bool(true), n)],
            Val::Lits(all, _) => all,
            _ => Vec::new(),
        }
    }

    /// The literal whose conditions hold. Each is exact up to `u64::MAX`, and every place that
    /// gives the choice a type checks that each one fits it, as rustc does.
    fn few(&mut self, all: Vec<(Vec<T>, i128)>, need: Need, line: u32) -> Result<Val> {
        let mut by: BTreeMap<i128, Vec<T>> = BTreeMap::new();
        for (when, n) in all {
            let when = self.terms.and(&when);
            if self.terms.as_bool(when) != Some(false) {
                by.entry(n).or_default().push(when);
            }
        }
        if by.keys().any(|n| !(0..=i128::from(u64::MAX)).contains(n)) {
            return refuse(line, UNWRITTEN);
        }
        let all: Vec<(T, i128)> = by.into_iter().map(|(n, when)| (self.terms.or(&when), n)).collect();
        Ok(match all[..] {
            [(_, n)] => Val::Lit(n, need),
            _ => Val::Lits(all, need),
        })
    }

    /// The literal whose condition holds, as a `width`-bit word; refused when one, or a step that
    /// computed one, does not fit it.
    fn chosen(&mut self, all: &[(T, i128)], need: Need, width: u32, signed: bool, line: u32) -> Result<T> {
        if let Some((_, n)) = all.iter().find(|(_, n)| !literal_fits(*n, need, width, signed)) {
            return refuse(line, format!("a literal {n} that does not fit a {width}-bit integer"));
        }
        if !need.holds(width, signed) {
            return refuse(line, format!("literals computed by a step that does not fit a {width}-bit integer"));
        }
        Ok(self.picked(all, width))
    }

    /// `chosen`, for a caller that has checked with `mistyped` that every literal fits.
    fn picked(&mut self, all: &[(T, i128)], width: u32) -> T {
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
            (Val::Unit, Val::Unit) => Val::Unit,
            (Val::Unit, _) | (_, Val::Unit) => return refuse(line, "a value that is `()` on one branch and not on the other"),
            (Val::Opaque(what), _) | (_, Val::Opaque(what)) => Val::Opaque(what),
            (Val::Bool(a), Val::Bool(b)) => Val::Bool(self.terms.ite(c, a, b)),
            (Val::Lit(a, x), Val::Lit(b, y)) if a == b => Val::Lit(a, x.max(y)),
            (a @ (Val::Lit(..) | Val::Lits(..)), b @ (Val::Lit(..) | Val::Lits(..))) => {
                let other = self.terms.not(c);
                let both = need(&a).max(need(&b));
                let (a, b) = (self.options(a), self.options(b));
                let under = |c: T, all: Vec<(T, i128)>| all.into_iter().map(move |(when, n)| (vec![c, when], n));
                self.few(under(c, a).chain(under(other, b)).collect(), both, line)?
            }
            (Val::Int { signed, t }, Val::Lits(all, need)) => {
                let w = self.terms.width(t);
                let u = self.chosen(&all, need, w, signed, line)?;
                Val::Int { signed, t: self.terms.ite(c, t, u) }
            }
            (Val::Lits(all, need), Val::Int { signed, t }) => {
                let w = self.terms.width(t);
                let u = self.chosen(&all, need, w, signed, line)?;
                Val::Int { signed, t: self.terms.ite(c, u, t) }
            }
            (a, b) if self.mistyped(&a, &b) => return refuse(line, MISTYPED),
            (Val::Int { signed, t }, Val::Int { t: u, .. }) => Val::Int { signed, t: self.terms.ite(c, t, u) },
            (Val::MathInt(a), Val::MathInt(b)) => Val::MathInt(self.terms.ite(c, a, b)),
            (Val::MathInt(a), Val::Lit(n, _)) => {
                let b = self.terms.int(n);
                Val::MathInt(self.terms.ite(c, a, b))
            }
            (Val::Lit(n, _), Val::MathInt(b)) => {
                let a = self.terms.int(n);
                Val::MathInt(self.terms.ite(c, a, b))
            }
            (Val::Int { signed, t }, Val::Lit(n, need)) => {
                let w = self.terms.width(t);
                let u = self.literal(n, need, w, signed, line)?;
                Val::Int { signed, t: self.terms.ite(c, t, u) }
            }
            (Val::Lit(n, need), Val::Int { signed, t }) => {
                let w = self.terms.width(t);
                let u = self.literal(n, need, w, signed, line)?;
                Val::Int { signed, t: self.terms.ite(c, u, t) }
            }
            (Val::Struct(name, a), Val::Struct(_, b)) => Val::Struct(name, self.merge_map(c, a, b, line)?),
            (Val::Enum { name, tag, cases }, Val::Enum { tag: other, cases: beside, .. }) => Val::Enum {
                name,
                tag: self.terms.ite(c, tag, other),
                cases: cases.into_iter().zip(beside).map(|(a, b)| self.merge(c, a, b, line)).collect::<Result<_>>()?,
            },
            (Val::Pid { set, index }, Val::Pid { set: other, index: beside }) => {
                Val::Pid { set: self.terms.ite(c, set, other), index: self.terms.ite(c, index, beside) }
            }
            (Val::Map(a), Val::Map(b)) => Val::Map(self.terms.ite(c, a, b)),
            (Val::Ref(a), Val::Ref(b)) => {
                if a == b {
                    return Ok(Val::Ref(a));
                }
                let other = self.terms.not(c);
                let mut all: Vec<(T, String)> = Vec::new();
                for (when, (is, name)) in a.into_iter().map(|r| (c, r)).chain(b.into_iter().map(|r| (other, r))) {
                    let here = self.terms.and(&[when, is]);
                    match all.iter_mut().find(|(_, n)| *n == name) {
                        Some((is, _)) => *is = self.terms.or(&[*is, here]),
                        None => all.push((here, name)),
                    }
                }
                Val::Ref(all)
            }
            (Val::Set { name, key, map }, Val::Set { map: other, .. }) => Val::Set { name, key, map: self.terms.ite(c, map, other) },
            (Val::Ptr { root, steps, offset, elem }, Val::Ptr { root: its, steps: there, offset: other, elem: of })
                if root == its && steps == there && elem == of =>
            {
                Val::Ptr { root, steps, offset: self.terms.ite(c, offset, other), elem }
            }
            (Val::Array(a), Val::Array(b)) if a.len() == b.len() => {
                Val::Array(a.into_iter().zip(b).map(|(a, b)| self.merge(c, a, b, line)).collect::<Result<_>>()?)
            }
            (Val::Tuple(a), Val::Tuple(b)) if a.len() == b.len() => {
                Val::Tuple(a.into_iter().zip(b).map(|(a, b)| self.merge(c, a, b, line)).collect::<Result<_>>()?)
            }
            (Val::Slice { elem, len, words }, Val::Slice { elem: other, len: n, words: arr }) if elem == other => {
                Val::Slice { elem, len: self.terms.ite(c, len, n), words: self.terms.ite(c, words, arr) }
            }
            (Val::Words { elem, len, words }, Val::Words { words: other, .. }) => {
                Val::Words { elem, len, words: self.terms.ite(c, words, other) }
            }
            (Val::Option { some, inner }, Val::Option { some: other, inner: beside }) => Val::Option {
                some: self.terms.ite(c, some, other),
                inner: Box::new(self.merge(c, *inner, *beside, line)?),
            },
            (Val::Result { ok, good, bad }, Val::Result { ok: ok2, good: good2, bad: bad2 }) => Val::Result {
                ok: self.terms.ite(c, ok, ok2),
                good: Box::new(self.merge(c, *good, *good2, line)?),
                bad: Box::new(self.merge(c, *bad, *bad2, line)?),
            },
            (Val::Seq(a), Val::Seq(b)) if std::sync::Arc::ptr_eq(&a, &b) => Val::Seq(a),
            (Val::Seq(a), Val::Seq(b)) => Val::Seq(std::sync::Arc::new(super::sets::Seq::Choice(c, Val::Seq(a), Val::Seq(b)))),
            _ => return refuse(line, "a merge of two differently shaped values"),
        })
    }

    pub fn merge_map(&mut self, c: T, mut a: Vals, mut b: Vals, line: u32) -> Result<Vals> {
        if a.shares(&b) && a.values().all(merges_with_itself) {
            return Ok(a);
        }
        let mut changed = Vec::new();
        for (name, v) in &a {
            let Some(w) = b.get(name) else { continue };
            if v == w && merges_with_itself(v) {
                continue;
            }
            let v = self.merge(c, v.clone(), w.clone(), line)?;
            if vague(&v) {
                return refuse(line, UNWRITTEN);
            }
            changed.push((name.clone(), v));
        }
        let more = b.keys().any(|name| !a.contains_key(name));
        if !changed.is_empty() {
            a.extend(changed);
        }
        if more {
            b.retain(|name, _| !a.contains_key(name));
            a.extend(b);
        }
        Ok(a)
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
            if let Some(guard) = self.guards.iter().rev().find(|g| g.name == name).cloned() {
                return self.guarded(&guard, line);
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
                return refuse(line, format!("`{name}`, which some access reaches with an ordering weaker than seqcst"));
            }
            if let Some(v) = self.state.globals.get(name) {
                return Ok(v.clone());
            }
            if let Some(k) = self.world.procs.iter().position(|p| p.name == name) {
                return Ok(Val::Procs(k));
            }
        }
        for cand in self.resolve_candidates(name) {
            if let Some(v) = self.world.constants.get(&cand) {
                return Ok(v.clone());
            }
        }
        refuse(line, format!("the name `{name}`"))
    }

    fn is_locked(&mut self, lock: &str, at: Option<&Expr>, line: u32) -> Result<Val> {
        let Some(all) = super::steps::Locks::of(&self.state, lock) else {
            return refuse(line, format!("`locked({lock})`, which is not a mutex"));
        };
        let at = match at {
            Some(at) => {
                let at = self.expr(at)?;
                let at = self.int(at, 64, line)?;
                let inside = all.inside(self.terms, at);
                self.require(inside, line);
                Some(at)
            }
            None => None,
        };
        match all.taken(self.terms, at) {
            Some(taken) => Ok(Val::Bool(taken)),
            None => refuse(line, format!("`locked({lock})`: name one lock of an array, and index nothing else")),
        }
    }

    /// The index of the lock that `guard` names, if it is one of an array.
    pub(super) fn place_of(&mut self, guard: &Guard, line: u32) -> Result<Option<T>> {
        let Some(at) = &guard.at else { return Ok(None) };
        match self.me.and_then(|me| self.state.slots[me].locals.get(at)) {
            Some(Val::Int { t, .. }) => Ok(Some(*t)),
            _ => refuse(line, format!("the index of the lock that `{}` names", guard.name)),
        }
    }

    /// Whether some process has the lock that `guard` names.
    pub(super) fn taken(&mut self, guard: &Guard, line: u32) -> Result<T> {
        let at = self.place_of(guard, line)?;
        let taken = super::steps::Locks::of(&self.state, &guard.lock).and_then(|all| all.taken(self.terms, at));
        taken.map_or_else(|| refuse(line, format!("the lock `{}`", guard.lock)), Ok)
    }

    /// The data that `guard` names. The step that took the lock found its index in range.
    fn guarded(&mut self, guard: &Guard, line: u32) -> Result<Val> {
        let all = self.state.globals[&guard.lock].clone();
        let Some(at) = self.place_of(guard, line)? else { return Ok(all) };
        let before = self.sites.len();
        let v = self.index(all, Val::Int { signed: false, t: at }, line);
        self.sites.truncate(before);
        v
    }

    /// Whether `name` is a mutable reference: a lock's data, or a `&mut` parameter.
    fn refers(&self, name: &str) -> bool {
        match self.scopes.iter().rposition(|s| s.contains_key(name)) {
            Some(0) if self.in_function > 0 => self.borrowed.last().is_some_and(|b| b.contains(name)),
            Some(_) => false,
            None => self.in_function == 0 && self.guards.iter().any(|g| g.name == name),
        }
    }

    /// What the second name `name` stands for.
    fn alias(&self, name: &str) -> Option<Vec<(T, String)>> {
        match self.scopes.iter().rev().find_map(|s| s.get(name)) {
            Some(Val::Ref(to)) => Some(to.clone()),
            _ => None,
        }
    }

    /// Runs `run` where a parameter of this function, or a lock's data, has its name for itself.
    fn at_root<X>(&mut self, run: impl FnOnce(&mut Self) -> Result<X>) -> Result<X> {
        let inner = self.scopes.split_off(self.in_function.min(1));
        let out = run(self);
        self.scopes.extend(inner);
        out
    }

    /// The value that a reference leads to.
    fn followed(&mut self, to: &[(T, String)], line: u32) -> Result<Val> {
        let mut out = Val::Never;
        for (is, root) in to.iter().rev() {
            let v = self.at_root(|s| s.lookup(root, line))?;
            out = self.merge(*is, v, out, line)?;
        }
        Ok(out)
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
        let first = self.in_function.min(1);
        if refers(&v) && !self.scopes.iter().skip(first).any(|s| s.contains_key(name)) {
            return refuse(line, ESCAPES);
        }
        if let Some(scope) = self.scopes.iter_mut().rev().find(|s| s.contains_key(name)) {
            scope.insert(name.to_owned(), v);
            return Ok(());
        }
        if self.in_function == 0 {
            if let Some(guard) = self.guards.iter().rev().find(|g| g.name == name).cloned() {
                let v = match self.place_of(&guard, line)? {
                    Some(at) => {
                        let all = self.state.globals[&guard.lock].clone();
                        self.updated(all, &[Step::Index(Val::Int { signed: false, t: at })], v, "element", line)?
                    }
                    None => v,
                };
                self.state.globals.insert(guard.lock, v);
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
            ExprKind::Unary('*', inner) => {
                // What the deref writes through decides where the write lands: a name that names a
                // `&mut` parameter or a lock's data places at its own binding, and a pointer the
                // model made from a place keeps that place at the offset it stands on.
                let Val::Ptr { root, steps, offset, .. } = self.expr(inner)? else {
                    return match &*inner.kind {
                        ExprKind::Name(name) if !self.refers(name) && self.alias(name).is_none() => {
                            refuse(inner.line, format!("a write through `{name}`, which is neither a lock's data nor a `&mut` parameter"))
                        }
                        _ => self.place(inner),
                    };
                };
                let mut steps = steps;
                steps.push(Step::Index(Val::Int { signed: false, t: offset }));
                Ok((root, steps))
            }
            ExprKind::Unary('&' | MUTABLY, e) => self.place(e),
            ExprKind::Field(base, field) => {
                let (name, mut steps) = self.place(base)?;
                steps.push(Step::Field(field.clone()));
                Ok((name, steps))
            }
            ExprKind::Index(base, index) => {
                let (name, mut steps) = self.place(base)?;
                let index = self.still(index, "an index", |s| s.expr(index))?;
                steps.push(Step::Index(index));
                Ok((name, steps))
            }
            _ => refuse(e.line, "this assignment target"),
        }
    }

    fn path_condition(&mut self) -> T {
        let mut all = self.path.clone();
        if self.terms.as_bool(self.assumed) != Some(true) {
            all.push(self.assumed);
        }
        self.terms.and(&all)
    }

    fn fresh_handle_of(&self, val: &Val) -> Option<(T, String)> {
        match val {
            Val::Int { t, .. } => self.fresh_handles.get(t).map(|n| (*t, n.clone())),
            Val::Option { inner, .. } => self.fresh_handle_of(inner),
            _ => None,
        }
    }

    fn check_fresh_compare(&mut self, a: &Val, b: &Val, line: u32) {
        if self.stated || self.fresh_handles.is_empty() {
            return;
        }
        let hit = match (a, b) {
            (Val::Int { t: ta, .. }, Val::Int { t: tb, .. }) if ta != tb => {
                self.fresh_handles.get(ta).or_else(|| self.fresh_handles.get(tb)).cloned()
            }
            (Val::Int { t: ta, .. }, Val::Lit(..)) | (Val::Lit(..), Val::Int { t: ta, .. }) => {
                self.fresh_handles.get(ta).cloned()
            }
            _ => None,
        };
        let Some(h_name) = hit else { return };
        let when = self.path_condition();
        if self.terms.as_bool(when) == Some(false) {
            return;
        }
        self.call_obligations.push(CallObligation {
            candidate: None,
            kind: "fresh_handle",
            when,
            line,
            detail: format!("fresh handle `{h_name}` is compared for equality at line {line}"),
            extra_leaves: Vec::new(),
        });
    }

    fn check_fresh_overwrite(&mut self, prev: &Val, rhs: &Val, target_desc: &str, line: u32) {
        if self.stated || self.fresh_handles.is_empty() {
            return;
        }
        let path = self.path_condition();
        if self.terms.as_bool(path) == Some(false) {
            return;
        }
        if let (Val::Int { t: pt, .. }, Val::Int { t: rt, .. }) = (prev, rhs) {
            if let Some(h_name) = self.fresh_handles.get(pt).cloned() {
                if pt != rt {
                    self.call_obligations.push(CallObligation {
                        candidate: None,
                        kind: "fresh_handle",
                        when: path,
                        line,
                        detail: format!("fresh handle `{h_name}` is overwritten at line {line}"),
                        extra_leaves: Vec::new(),
                    });
                    return;
                }
            }
            if let Some(h_name) = self.fresh_handles.get(rt).cloned() {
                if !self.fresh_handles.contains_key(pt) {
                    let zero = self.terms.bv(self.terms.width(*pt), 0);
                    let is_zero = self.terms.eq(*pt, zero);
                    let occupied = self.terms.not(is_zero);
                    if self.terms.as_bool(occupied) != Some(false) {
                        let when = self.terms.and(&[path, occupied]);
                        self.call_obligations.push(CallObligation {
                            candidate: None,
                            kind: "fresh_handle",
                            when,
                            line,
                            detail: format!("fresh handle `{h_name}` may overwrite an already-bound handle in `{target_desc}` at line {line}"),
                            extra_leaves: Vec::new(),
                        });
                    }
                }
            }
        } else if let (Val::Option { some: psome, .. }, Val::Option { some: rsome, inner }) = (prev, rhs) {
            if let Some((_, h_name)) = self.fresh_handle_of(inner) {
                let occupied = self.terms.and(&[*rsome, *psome]);
                if self.terms.as_bool(occupied) != Some(false) {
                    let when = self.terms.and(&[path, occupied]);
                    self.call_obligations.push(CallObligation {
                        candidate: None,
                        kind: "fresh_handle",
                        when,
                        line,
                        detail: format!("fresh handle `{h_name}` may overwrite an occupied Option handle in `{target_desc}` at line {line}"),
                        extra_leaves: Vec::new(),
                    });
                }
            }
        } else if let Val::Int { t: pt, .. } = prev {
            if let Some(h_name) = self.fresh_handles.get(pt).cloned() {
                self.call_obligations.push(CallObligation {
                    candidate: None,
                    kind: "fresh_handle",
                    when: path,
                    line,
                    detail: format!("fresh handle `{h_name}` is overwritten at line {line}"),
                    extra_leaves: Vec::new(),
                });
            }
        }
    }

    fn updated(&mut self, base: Val, steps: &[Step], v: Val, target_desc: &str, line: u32) -> Result<Val> {
        let Some(step) = steps.first() else {
            if self.mistyped(&base, &v) {
                return refuse(line, MISTYPED);
            }
            let new_v = self.shaped(&base, v);
            self.check_fresh_overwrite(&base, &new_v, target_desc, line);
            return Ok(new_v);
        };
        match (step, base) {
            (_, Val::Opaque(what)) => Ok(Val::Opaque(what)),
            (Step::Field(f), Val::Struct(name, mut fields)) => {
                let Some(old) = fields.get(f).cloned() else { return refuse(line, format!("the field `{f}`")) };
                let new = self.updated(old, &steps[1..], v, target_desc, line)?;
                fields.insert(f.clone(), new);
                Ok(Val::Struct(name, fields))
            }
            (Step::Field(f), Val::Tuple(mut parts)) => {
                let k: usize = f.parse().map_err(|_| Refusal { line, what: format!("the field `{f}`") })?;
                let old = parts[k].clone();
                parts[k] = self.updated(old, &steps[1..], v, target_desc, line)?;
                Ok(Val::Tuple(parts))
            }
            (Step::Index(index), Val::Array(mut parts)) => {
                let index = self.int(index.clone(), 64, line)?;
                // A literal place writes one element: a loop that fills a long array would
                // otherwise compare each of its places with each of the others.
                if let Some(k) = self.terms.as_bv(index).and_then(|k| usize::try_from(k).ok()).filter(|k| *k < parts.len()) {
                    let old = std::mem::replace(&mut parts[k], Val::Unit);
                    parts[k] = self.updated(old, &steps[1..], v, target_desc, line)?;
                    return Ok(Val::Array(parts));
                }
                for (k, part) in parts.iter_mut().enumerate() {
                    let here = self.terms.bv(64, k as u64);
                    let here = self.terms.eq(index, here);
                    if self.terms.as_bool(here) == Some(false) {
                        continue;
                    }
                    self.path.push(here);
                    let new = self.updated(part.clone(), &steps[1..], v.clone(), target_desc, line);
                    self.path.pop();
                    let new = new?;
                    *part = self.merge(here, new, part.clone(), line)?;
                }
                Ok(Val::Array(parts))
            }
            (Step::Index(Val::Range(lo, hi, inclusive)), Val::Slice { elem, len, words }) if steps.len() == 1 => {
                // What the range covers keeps the length it had and takes the words of the value
                // written over it, which rustc holds to the length of the range.
                let (lo_t, hi_t) = self.new_span(len, (**lo).clone(), (**hi).clone(), *inclusive, line)?;
                let written = self.coerce(v, &Ty::Slice(Box::new(elem.clone())), line)?;
                let Val::Slice { len: written_len, words: written_words, .. } = written else {
                    return refuse(line, "mismatched slice type");
                };
                let take = self.terms.bin("bvsub", hi_t, lo_t);
                let same = self.terms.eq(written_len, take);
                self.require(same, line);
                let at = self.terms.bound("slice_spliced", Sort::Scalar(Scalar::Bv(64)));
                let before = self.terms.cmp("bvule", lo_t, at);
                let within = self.terms.cmp("bvult", at, hi_t);
                let inside_span = self.terms.and(&[before, within]);
                let ahead = self.terms.bin("bvsub", at, lo_t);
                let kept = self.terms.select(words, at);
                let given = self.terms.select(written_words, ahead);
                let spliced = self.terms.ite(inside_span, given, kept);
                let words = self.terms.lambda(at, spliced);
                Ok(Val::Slice { elem, len, words })
            }
            (Step::Index(index), Val::Slice { elem: Ty::Array(cell, width), len, words }) => {
                // What the range the row covers keeps: a whole row written over, or the one cell
                // `steps[1]` names, lands at the row's own places in the words the run holds.
                let row = self.int(index.clone(), 64, line)?;
                let width_n = self.row_width(&width, line)?;
                let one_row = self.terms.bv(64, width_n);
                let start = self.terms.bin("bvmul", row, one_row);
                if steps.len() == 1 {
                    let written = self.coerce(v, &Ty::Slice(cell.clone()), line)?;
                    let Val::Slice { words: row_words, .. } = written else {
                        return refuse(line, "mismatched slice type");
                    };
                    let stop = self.terms.bin("bvadd", start, one_row);
                    let at = self.terms.bound("row", Sort::Scalar(Scalar::Bv(64)));
                    let given = self.terms.bin("bvsub", at, start);
                    let on_the_row = self.terms.select(row_words, given);
                    let found = self.terms.select(words, at);
                    let first = self.terms.cmp("bvule", start, at);
                    let until = self.terms.cmp("bvult", at, stop);
                    let is_the_row = self.terms.and(&[first, until]);
                    let either = self.terms.ite(is_the_row, on_the_row, found);
                    let flat = self.terms.lambda(at, either);
                    Ok(Val::Slice { elem: Ty::Array(cell.clone(), width.clone()), len, words: flat })
                } else if let (Step::Index(cell_at), rest @ [..]) = (&steps[1], &steps[2..]) {
                    if !rest.is_empty() {
                        return refuse(line, "a write into one cell that is not the last step");
                    }
                    let cell_at = self.int(cell_at.clone(), 64, line)?;
                    let at = self.terms.bin("bvmul", row, one_row);
                    let at = self.terms.bin("bvadd", at, cell_at);
                    let at = self.terms.bin("bvadd", at, cell_at);
                    let cell_at = self.coerce(v, &cell, line)?;
                    let word = self.word(cell_at, line)?;
                    Ok(Val::Slice { elem: Ty::Array(cell.clone(), width.clone()), len, words: self.terms.store(words, at, word) })
                } else {
                    refuse(line, "this assignment target")
                }
            }
            (Step::Index(index), Val::Words { elem, len, words }) if steps.len() == 1 => {
                let index = self.int(index.clone(), 64, line)?;
                let v = self.coerce(v, &elem, line)?;
                let prev_t = self.terms.select(words, index);
                let prev = match &elem {
                    Ty::Int(_, signed) => Val::Int { signed: *signed, t: prev_t },
                    _ => Val::Bool(prev_t),
                };
                self.check_fresh_overwrite(&prev, &v, target_desc, line);
                let v = self.word(v, line)?;
                Ok(Val::Words { elem, len, words: self.terms.store(words, index, v) })
            }
            (Step::Index(index), Val::Slice { elem, len, words }) if steps.len() == 1 => {
                let index = self.int(index.clone(), 64, line)?;
                let v = self.coerce(v, &elem, line)?;
                let prev_t = self.terms.select(words, index);
                let prev = match &elem {
                    Ty::Int(_, signed) => Val::Int { signed: *signed, t: prev_t },
                    _ => Val::Bool(prev_t),
                };
                self.check_fresh_overwrite(&prev, &v, target_desc, line);
                let v = self.word(v, line)?;
                Ok(Val::Slice { elem, len, words: self.terms.store(words, index, v) })
            }
            _ => refuse(line, "this assignment target"),
        }
    }

    pub(super) fn assign(&mut self, target: &Expr, v: Val) -> Result<()> {
        let target = if let ExprKind::Unary(MUTABLY, place) = &*target.kind { place } else { target };
        let line = target.line;
        let (name, steps) = self.place(target)?;
        let desc = if steps.is_empty() {
            name.clone()
        } else {
            let mut d = name.clone();
            for s in &steps {
                match s {
                    Step::Field(f) => d.push_str(&format!(".{f}")),
                    Step::Index(_) => d.push_str("[..]"),
                }
            }
            d
        };
        if name == "_" {
            return Ok(());
        }
        if !steps.is_empty() {
            self.expr(target)?;
        }
        if let Some(to) = self.alias(&name) {
            if refers(&v) {
                return if steps.is_empty() && matches!((&*target.kind, &v), (ExprKind::Name(_), Val::Ref(_))) { self.write(&name, v, line) } else { refuse(line, ESCAPES) };
            }
            for (is, root) in to {
                self.at_root(|s| {
                    let base = s.lookup(&root, line)?;
                    let new = s.updated(base.clone(), &steps, v.clone(), &desc, line)?;
                    let new = s.merge(is, new, base, line)?;
                    s.write(&root, new, line)
                })?;
            }
            return Ok(());
        }
        if self.refers(&name) && refers(&v) {
            return refuse(line, ESCAPES);
        }
        let base = self.lookup(&name, line)?;
        let new = if steps.is_empty() && matches!(base, Val::Opaque(_)) { v } else { self.updated(base, &steps, v, &desc, line)? };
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
        self.check_fresh_overwrite(&old, &v, name, line);
        self.write(name, v, line)
    }

    /// The places that a slice index covers of a base whose length is `within`: one each way in
    /// `lo..(=)hi`, where a bound that is not written takes the top or the length, as `&data[..d]`
    /// does. Rust panics on a range whose end lies past the length or whose bounds are the wrong
    /// way around, and a reader here stays on the runs that do not.
    fn new_span(&mut self, within: T, lo: Val, hi: Val, inclusive: bool, line: u32) -> Result<(T, T)> {
        let zero = self.terms.bv(64, 0);
        let lo = match lo {
            Val::Unit => zero,
            other => self.int(other, 64, line)?,
        };
        let hi = match hi {
            Val::Unit => within,
            other => self.int(other, 64, line)?,
        };
        let hi = if inclusive {
            let (one, last) = (self.terms.bv(64, 1), self.terms.bv(64, u64::MAX));
            let ends = self.terms.eq(hi, last);
            self.site(ends, line, Kind::Panic);
            self.terms.bin("bvadd", hi, one)
        } else {
            hi
        };
        let inside = self.terms.cmp("bvule", hi, within);
        self.require(inside, line);
        let ordered = self.terms.cmp("bvule", lo, hi);
        self.require(ordered, line);
        Ok((lo, hi))
    }

    /// The slice that `lo..(=)hi` names of a base: what it reads at `i` is what the base reads at
    /// `i + lo`, where the words stand as the source laid them and nothing moves.
    fn in_range(&mut self, base: Val, lo: Val, hi: Val, inclusive: bool, line: u32) -> Result<Val> {
        let (elem, len, words) = match base {
            Val::Slice { elem, len, words } | Val::Words { elem, len, words } => (elem, len, words),
            _ => return refuse(line, "a slice index on these values"),
        };
        if matches!(elem, Ty::Array(..)) {
            return refuse(line, "a range of a `Vec` of rows");
        }
        let (lo, hi) = self.new_span(len, lo, hi, inclusive, line)?;
        let take = self.terms.bin("bvsub", hi, lo);
        let at = self.terms.bound("slice_ranged", Sort::Scalar(Scalar::Bv(64)));
        let here = self.terms.bin("bvadd", at, lo);
        let where_it_lies = self.terms.select(words, here);
        let words = self.terms.lambda(at, where_it_lies);
        Ok(Val::Slice { elem, len: take, words })
    }

    /// The words of the place a pointer was made from, where its steps took the reader: a slice the
    /// pointer reads words of at the offset it stands at, or the refusal it names outside this scope.
    fn pointer_words(&mut self, root: &str, steps: &[Step], line: u32) -> Result<(T, T, Ty)> {
        let mut base = self.lookup(root, line)?;
        for step in steps {
            let (Step::Field(f), Val::Struct(_, fields)) = (step, &base) else {
                return refuse(line, format!("the place `{root}` a pointer was made from"));
            };
            let Some(in_field) = fields.get(f).cloned() else {
                return refuse(line, format!("the field `{f}` of `{root}` a pointer was made from"));
            };
            base = in_field;
        }
        match base {
            Val::Slice { elem, len, words } | Val::Words { elem, len, words } => Ok((len, words, elem)),
            _ => refuse(line, format!("the place `{root}` a pointer was made from")),
        }
    }

    /// The word the pointer stands at: what the place's backing holds where it moved to.
    fn pointer_read(&mut self, root: &str, steps: &[Step], offset: &T, _elem: &Ty, line: u32) -> Result<Val> {
        let (_, words, elem) = self.pointer_words(root, steps, line)?;
        let t = self.terms.select(words, *offset);
        match &elem {
            Ty::Int(_, signed) => Ok(Val::Int { signed: *signed, t }),
            Ty::Bool => Ok(Val::Bool(t)),
            _ => refuse(line, "a pointer to compound values"),
        }
    }

    pub fn index(&mut self, base: Val, index: Val, line: u32) -> Result<Val> {
        if let Val::Range(lo, hi, inclusive) = index {
            return self.in_range(base, *lo, *hi, inclusive, line);
        }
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
            Val::Slice { elem: Ty::Array(cell, width), len, words } => {
                // A Vec of whole rows hands out the row at that place: what it reads at a place
                // `k` inside the row is what the words hold at the row's start and `k`.
                let index = self.int(index, 64, line)?;
                let inside = self.terms.cmp("bvult", index, len);
                self.require(inside, line);
                let width = self.row_width(&width, line)?;
                let one_row = self.terms.bv(64, width);
                let start = self.terms.bin("bvmul", index, one_row);
                let at = self.terms.bound("row", Sort::Scalar(Scalar::Bv(64)));
                let here = self.terms.bin("bvadd", at, start);
                let on_the_row = self.terms.select(words, here);
                let row = self.terms.lambda(at, on_the_row);
                Ok(Val::Slice { elem: (*cell).clone(), len: one_row, words: row })
            }
            Val::Slice { elem, len, words } | Val::Words { elem, len, words } => {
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
                refuse(line, format!("`{}` at an index that names no process by `forall` or a literal in range", shape.name))
            }
            Val::Opaque(what) => refuse(line, what),
            _ => refuse(line, "an index into a value that is not an array"),
        }
    }

    pub fn binary(&mut self, op: &str, a: Val, b: Val, line: u32) -> Result<Val> {
        let (a, b) = match (a, b) {
            (Val::Never, _) | (_, Val::Never) => return Ok(Val::Never),
            (Val::Opaque(what), _) | (_, Val::Opaque(what)) => return refuse(line, what),
            (Val::Lit(x, n), Val::Lit(y, m)) => {
                let need = self.joined(op, n, m, &[x, y], line)?;
                return self.literals(op, x, y, need, line);
            }
            (a @ (Val::Lit(..) | Val::Lits(..)), b @ (Val::Lit(..) | Val::Lits(..))) => return self.each(op, a, b, line),
            (a @ (Val::Lit(..) | Val::Lits(..)), Val::Int { t, .. }) if matches!(op, "<<" | ">>") => return self.shifted(op, a, t, line),
            (Val::Lits(all, need), Val::Int { signed, t }) if !matches!(op, "<<" | ">>") => {
                let w = self.terms.width(t);
                (Val::Int { signed, t: self.chosen(&all, need, w, signed, line)? }, Val::Int { signed, t })
            }
            (Val::Int { signed, t }, Val::Lits(all, need)) => {
                let w = self.terms.width(t);
                if matches!(op, "<<" | ">>") {
                    self.amount(need, line)?;
                }
                (Val::Int { signed, t }, Val::Int { signed, t: self.chosen(&all, need, w, signed, line)? })
            }
            (Val::Lit(n, need), Val::Int { signed, t }) if !matches!(op, "<<" | ">>") => {
                let w = self.terms.width(t);
                (Val::Int { signed, t: self.literal(n, need, w, signed, line)? }, Val::Int { signed, t })
            }
            (Val::Int { signed, t }, Val::Lit(n, need)) => {
                let w = self.terms.width(t);
                let n = if matches!(op, "<<" | ">>") {
                    self.amount(need, line)?;
                    // No amount below zero is a shift, and neither is the width.
                    self.terms.bv(w, if (0..i128::from(w)).contains(&n) { n as u64 } else { u64::from(w) })
                } else {
                    self.literal(n, need, w, signed, line)?
                };
                (Val::Int { signed, t }, Val::Int { signed, t: n })
            }
            pair => pair,
        };
        match (op, a, b) {
            (op, a @ Val::Seq(_), b) | (op, a, b @ Val::Seq(_)) => self.counted(op, a, b, line),
            (op, Val::MathInt(a), b) => {
                let b = self.math_int_of(b, line)?;
                self.math_int_bin(op, a, b, line)
            }
            (op, a, Val::MathInt(b)) => {
                let a = self.math_int_of(a, line)?;
                self.math_int_bin(op, a, b, line)
            }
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
            (_, Val::Int { signed, t: a }, Val::Int { signed: other, t: b }) => {
                self.words(op, signed, a, other, b, line)
            }
            ("<", a, b) | (">", b, a) => Ok(Val::Bool(self.below(a, b, line)?)),
            (">=", a, b) | ("<=", b, a) => {
                let below = self.below(a, b, line)?;
                Ok(Val::Bool(self.terms.not(below)))
            }
            _ => refuse(line, format!("`{op}` on these values")),
        }
    }

    /// Refuses a shift amount whose steps overflow its type, `i32` unless another use of it, which
    /// checks its own, gives it one.
    fn amount(&mut self, need: Need, line: u32) -> Result<()> {
        if !need.holds(32, true) {
            return refuse(line, "a shift amount computed by a step that does not fit a 32-bit integer");
        }
        Ok(())
    }

    /// A literal shifted by a word: one literal for each amount the word may hold, so that the
    /// result still takes the type of its use. An amount of 64 or more overflows in every type that
    /// this engine gives a literal. What a shift drops at the top depends on the type.
    fn shifted(&mut self, op: &str, a: Val, by: T, line: u32) -> Result<Val> {
        let x = need(&a);
        let options = self.options(a);
        let width = self.terms.width(by);
        let most: u64 = if width >= 7 { 64 } else { 1 << width };
        let mut numbers = Vec::new();
        let mut needs = x;
        for k in 0..most {
            let amount = self.terms.bv(width, k);
            let is = self.terms.eq(by, amount);
            for (p, n) in &options {
                let v = if op == "<<" { n.checked_shl(k as u32) } else { n.checked_shr(k as u32) };
                match v.filter(|v| *n >= 0 && (0..=i128::from(u64::MAX)).contains(v)) {
                    Some(v) => {
                        numbers.push((vec![*p, is], v));
                        needs = needs.max(Need::step(op, *n, k as i128, v));
                    }
                    None => return refuse(line, format!("`{n} {op}` by a number that only a run knows, where nothing says the integer type of `{n}`: write it, as in `{n}u64`")),
                }
            }
        }
        if most == 64 {
            let limit = self.terms.bv(width, 64);
            let small = self.terms.cmp("bvult", by, limit);
            let large = self.terms.not(small);
            self.site(large, line, Kind::Overflow);
        }
        if numbers.is_empty() {
            return refuse(line, format!("`{op}` on these values"));
        }
        self.few(numbers, needs, line)
    }

    /// `op` on every pair of the literals that the operands may be.
    fn each(&mut self, op: &str, a: Val, b: Val, line: u32) -> Result<Val> {
        let (x, y) = (need(&a), need(&b));
        let (a, b) = (self.options(a), self.options(b));
        if matches!(op, "<<" | ">>") && b.iter().any(|(_, by)| *by >= 64) {
            return refuse(line, UNWRITTEN);
        }
        let values: Vec<i128> = a.iter().chain(&b).map(|(_, n)| *n).collect();
        let both = self.joined(op, x, y, &values, line)?;
        let (mut holds, mut numbers, mut needs) = (Vec::new(), Vec::new(), both);
        for (p, x) in &a {
            for (q, y) in &b {
                match self.literals(op, *x, *y, both, line)? {
                    Val::Bool(t) => holds.push(self.terms.and(&[*p, *q, t])),
                    Val::Lit(n, need) => {
                        numbers.push((vec![*p, *q], n));
                        needs = needs.max(need);
                    }
                    _ => return refuse(line, UNWRITTEN),
                }
            }
        }
        if numbers.is_empty() { Ok(Val::Bool(self.terms.or(&holds))) } else { self.few(numbers, needs, line) }
    }

    /// What the type of `x op y` needs of the steps that computed the operands `x` and `y`, which
    /// may be `values`. A shift amount takes a type of its own.
    fn joined(&mut self, op: &str, x: Need, y: Need, values: &[i128], line: u32) -> Result<Need> {
        if matches!(op, "<<" | ">>") {
            self.amount(y, line)?;
            return Ok(x);
        }
        self.unseen(op, x.max(y), values, line)?;
        Ok(x.max(y))
    }

    /// Refuses comparing literals whose type nothing here decides, when a step that computed them
    /// needs more of that type than every integer type holds and than the values compared show:
    /// the type holds those values, and so whatever needs no more bits than they do. Where nothing
    /// else in the program decides the type either, rustc takes `i32`, so what that cannot hold is
    /// refused too.
    fn unseen(&mut self, op: &str, need: Need, values: &[i128], line: u32) -> Result<()> {
        if !matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
            return Ok(());
        }
        self.defaulted(need, values, line)?;
        let shown = values.iter().map(|&n| bits(if n < 0 { -n - 1 } else { n })).max().unwrap_or(0);
        if need.holds(8, true) || need.shift.max(need.bits) <= shown {
            return Ok(());
        }
        refuse(line, format!("`{op}` on literals whose integer type is not written, where a step that computed them needs a wider type than they show"))
    }

    /// Refuses literals that nothing here gives a type, if they do not fit the `i32` of rustc.
    fn defaulted(&mut self, need: Need, values: &[i128], line: u32) -> Result<()> {
        if need.holds(32, true) && values.iter().all(|n| fits(*n, 32, true)) {
            return Ok(());
        }
        refuse(line, "a literal whose integer type is not written, and which does not fit the `i32` that Rust then gives it: write its type, as in `1u64 << 40`")
    }

    fn picked_int(&mut self, all: &[(T, i128)]) -> T {
        let mut out = self.terms.int(0);
        for &(cond, n) in all.iter().rev() {
            let v = self.terms.int(n);
            out = self.terms.ite(cond, v, out);
        }
        out
    }

    fn math_int_of(&mut self, v: Val, line: u32) -> Result<T> {
        match v {
            Val::MathInt(t) => Ok(t),
            Val::Lit(n, _) => Ok(self.terms.int(n)),
            Val::Lits(all, _) => Ok(self.picked_int(&all)),
            Val::Int { signed, t } => Ok(self.terms.bv_to_int(t, signed)),
            Val::Opaque(what) => refuse(line, what),
            _ => refuse(line, "an expression that is not an `Int`"),
        }
    }

    fn math_int_bin(&mut self, op: &str, a: T, b: T, line: u32) -> Result<Val> {
        match op {
            "==" => Ok(Val::Bool(self.terms.int_cmp("=", a, b))),
            "!=" => {
                let same = self.terms.int_cmp("=", a, b);
                Ok(Val::Bool(self.terms.not(same)))
            }
            "<" | "<=" | ">" | ">=" => Ok(Val::Bool(self.terms.int_cmp(op, a, b))),
            "+" | "-" | "*" => Ok(Val::MathInt(self.terms.int_bin(op, a, b))),
            "/" | "%" => {
                let zero = self.terms.int(0);
                let is_zero = self.terms.int_cmp("=", b, zero);
                self.site(is_zero, line, Kind::Panic);
                let q_euclid = self.terms.int_bin("div", a, b);
                let r_euclid = self.terms.int_bin("mod", a, b);
                let r_nonzero = {
                    let rz = self.terms.int_cmp("=", r_euclid, zero);
                    self.terms.not(rz)
                };
                let a_neg = self.terms.int_cmp("<", a, zero);
                let b_pos = self.terms.int_cmp(">", b, zero);
                let adjust = self.terms.and(&[a_neg, r_nonzero]);
                let one = self.terms.int(1);
                if op == "/" {
                    let adj_q = {
                        let up = self.terms.int_bin("+", q_euclid, one);
                        let down = self.terms.int_bin("-", q_euclid, one);
                        self.terms.ite(b_pos, up, down)
                    };
                    Ok(Val::MathInt(self.terms.ite(adjust, adj_q, q_euclid)))
                } else {
                    let abs_b = {
                        let nb = self.terms.int_neg(b);
                        self.terms.ite(b_pos, b, nb)
                    };
                    let adj_r = self.terms.int_bin("-", r_euclid, abs_b);
                    Ok(Val::MathInt(self.terms.ite(adjust, adj_r, r_euclid)))
                }
            }
            _ => refuse(line, format!("`{op}` on `Int`")),
        }
    }

    /// The order that `derive(PartialOrd)` gives compound values.
    fn below(&mut self, a: Val, b: Val, line: u32) -> Result<T> {
        match (a, b) {
            (Val::MathInt(a), b) => {
                let b = self.math_int_of(b, line)?;
                Ok(self.terms.int_cmp("<", a, b))
            }
            (a, Val::MathInt(b)) => {
                let a = self.math_int_of(a, line)?;
                Ok(self.terms.int_cmp("<", a, b))
            }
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
            (Val::Option { some, inner }, Val::Option { some: other, inner: beside }) => {
                let none = self.terms.not(some);
                let first = self.terms.and(&[none, other]);
                let inside = match (*inner, *beside) {
                    (Val::Never, _) | (_, Val::Never) => self.terms.bool(false),
                    (a, b) => self.below(a, b, line)?,
                };
                let second = self.terms.and(&[some, other, inside]);
                Ok(self.terms.or(&[first, second]))
            }
            (a @ (Val::Int { .. } | Val::Lit(..)), b @ (Val::Int { .. } | Val::Lit(..))) => {
                let v = self.binary("<", a, b, line)?;
                self.truth(v, line)
            }
            (Val::Opaque(what), _) | (_, Val::Opaque(what)) => refuse(line, what),
            _ => refuse(line, "an order between these values"),
        }
    }

    fn literals(&mut self, op: &str, x: i128, y: i128, need: Need, line: u32) -> Result<Val> {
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
            "<<" if (0..64).contains(&y) => x << y,
            ">>" if (0..64).contains(&y) => x >> y,
            _ => -1,
        };
        // Exact in `i128` up to `u64::MAX`: rustc gives an untyped literal the type its context
        // expects, so `1 << 32` in a `u64` function is fine, and every place a literal meets a
        // word checks that it fits that word.
        if x < 0 || y < 0 || !(0..=i128::from(u64::MAX)).contains(&v) {
            return refuse(line, format!("`{op}` on literals whose integer type is not written"));
        }
        // rustc gives each literal the type of its use, and the operation may overflow in that type
        // before its result is checked, so the result carries what this step needs of the type,
        // and every place it meets a word checks that the word holds that.
        Ok(Val::Lit(v, need.max(Need::step(op, x, y, v))))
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
        let (lt, le) = if signed { ("bvslt", "bvsle") } else { ("bvult", "bvule") };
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
            if !signed {
                if let Some(d) = self.terms.as_bv(b).filter(|d| *d > 0) {
                    if d == 1 {
                        return wrap(if op == "/" { a } else { self.terms.bv(w, 0) });
                    }
                    if let Some(hi) = self.most(a) {
                        if d.is_power_of_two() {
                            let out = if op == "/" {
                                let shift = self.terms.bv(w, u64::from(d.trailing_zeros()));
                                self.terms.bin("bvlshr", a, shift)
                            } else {
                                let mask = self.terms.bv(w, d - 1);
                                self.terms.bin("bvand", a, mask)
                            };
                            return wrap(out);
                        }
                        let q_max = hi / d;
                        if q_max <= 256 {
                            let out = if op == "/" {
                                let mut out = self.terms.bv(w, q_max);
                                for q in (0..q_max).rev() {
                                    let bound = self.terms.bv(w, (q + 1) * d);
                                    let less = self.terms.cmp("bvult", a, bound);
                                    let val = self.terms.bv(w, q);
                                    out = self.terms.ite(less, val, out);
                                }
                                self.bounds.insert(out, q_max);
                                out
                            } else {
                                let mut out = if q_max == 0 {
                                    a
                                } else {
                                    let sub = self.terms.bv(w, q_max * d);
                                    self.terms.bin("bvsub", a, sub)
                                };
                                for q in (0..q_max).rev() {
                                    let bound = self.terms.bv(w, (q + 1) * d);
                                    let less = self.terms.cmp("bvult", a, bound);
                                    let val = if q == 0 {
                                        a
                                    } else {
                                        let sub = self.terms.bv(w, q * d);
                                        self.terms.bin("bvsub", a, sub)
                                    };
                                    out = self.terms.ite(less, val, out);
                                }
                                self.bounds.insert(out, d - 1);
                                out
                            };
                            return wrap(out);
                        }
                    }
                }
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
            if !signed {
                let u_max = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
                if let Some(k) = self.terms.as_bv(b) {
                    return match u_max.checked_div(k) {
                        None => self.terms.bool(false),
                        Some(limit) => {
                            let most = self.terms.bv(w, limit);
                            self.terms.cmp("bvult", most, a)
                        }
                    };
                }
                if let Some(k) = self.terms.as_bv(a) {
                    return match u_max.checked_div(k) {
                        None => self.terms.bool(false),
                        Some(limit) => {
                            let most = self.terms.bv(w, limit);
                            self.terms.cmp("bvult", most, b)
                        }
                    };
                }
                let zero = self.terms.bv(w, 0);
                let nothing = self.terms.eq(b, zero);
                let back = self.terms.bin("bvudiv", out, b);
                let same = self.terms.eq(back, a);
                let fine = self.terms.or(&[nothing, same]);
                return self.terms.not(fine);
            }
            if w > 32 {
                if let Some(k) = self.terms.as_bv(b) {
                    return const_signed_mul_overflow(self.terms, w, a, k);
                }
                if let Some(k) = self.terms.as_bv(a) {
                    return const_signed_mul_overflow(self.terms, w, b, k);
                }
                let zero = self.terms.bv(w, 0);
                let is_zero = self.terms.eq(b, zero);
                let nonzero = self.terms.not(is_zero);
                let min_bits = 1u64 << (w - 1);
                let min = self.terms.bv(w, min_bits);
                let neg_one = self.terms.bv(w, if w >= 64 { u64::MAX } else { (1u64 << w) - 1 });
                let a_min = self.terms.eq(a, min);
                let b_neg1 = self.terms.eq(b, neg_one);
                let min_neg1 = self.terms.and(&[a_min, b_neg1]);
                let back = self.terms.bin("bvsdiv", out, b);
                let same = self.terms.eq(back, a);
                let mismatch = self.terms.not(same);
                let bad = self.terms.or(&[min_neg1, mismatch]);
                return self.terms.and(&[nonzero, bad]);
            }
            let (x, y) = (self.terms.resize(a, 64, signed), self.terms.resize(b, 64, signed));
            let (wide, kept) = (self.terms.bin("bvmul", x, y), self.terms.resize(out, 64, signed));
            let same = self.terms.eq(wide, kept);
            return self.terms.not(same);
        }
        if !signed {
            return if op == "+" { self.terms.cmp("bvult", out, a) } else { self.terms.cmp("bvult", a, b) };
        }
        let zero = self.terms.bv(w, 0);
        let (na, nb, no) =
            (self.terms.cmp("bvslt", a, zero), self.terms.cmp("bvslt", b, zero), self.terms.cmp("bvslt", out, zero));
        let alike = self.terms.eq(na, nb);
        let alike = if op == "+" { alike } else { self.terms.not(alike) };
        let kept = self.terms.eq(na, no);
        let changed = self.terms.not(kept);
        self.terms.and(&[alike, changed])
    }

    pub fn equal(&mut self, a: Val, b: Val, line: u32) -> Result<T> {
        self.check_fresh_compare(&a, &b, line);
        Ok(match (a, b) {
            (Val::Bool(a), Val::Bool(b)) => self.terms.eq(a, b),
            (Val::Lit(a, x), Val::Lit(b, y)) => {
                self.unseen("==", x.max(y), &[a, b], line)?;
                self.terms.bool(a == b)
            }
            (Val::Lits(all, need), v) | (v, Val::Lits(all, need)) => {
                let v = match v {
                    v @ (Val::Lit(..) | Val::Lits(..)) => self.each("==", Val::Lits(all, need), v, line)?,
                    Val::Int { signed, t } => {
                        let w = self.terms.width(t);
                        let u = self.chosen(&all, need, w, signed, line)?;
                        return self.equal(Val::Int { signed, t }, Val::Int { signed, t: u }, line);
                    }
                    _ => return refuse(line, UNWRITTEN),
                };
                return self.truth(v, line);
            }
            (Val::MathInt(a), b) => {
                let b = self.math_int_of(b, line)?;
                self.terms.int_cmp("=", a, b)
            }
            (a, Val::MathInt(b)) => {
                let a = self.math_int_of(a, line)?;
                self.terms.int_cmp("=", a, b)
            }
            (Val::Int { signed, t }, Val::Lit(n, need)) | (Val::Lit(n, need), Val::Int { signed, t }) => {
                let w = self.terms.width(t);
                let n = self.literal(n, need, w, signed, line)?;
                self.terms.eq(t, n)
            }
            (Val::Int { signed, t: a }, Val::Int { signed: other, t: b }) if signed == other && self.terms.width(a) == self.terms.width(b) => self.terms.eq(a, b),
            (Val::Tuple(a), Val::Tuple(b)) | (Val::Array(a), Val::Array(b)) if a.len() == b.len() => {
                let parts = a.into_iter().zip(b).map(|(a, b)| self.equal(a, b, line)).collect::<Result<Vec<_>>>()?;
                self.terms.and(&parts)
            }
            (Val::Slice { elem, len, words }, Val::Array(parts))
            | (Val::Array(parts), Val::Slice { elem, len, words })
            | (Val::Words { elem, len, words }, Val::Array(parts))
            | (Val::Array(parts), Val::Words { elem, len, words }) => {
                let want_len = self.terms.bv(64, parts.len() as u64);
                let mut eqs = vec![self.terms.eq(len, want_len)];
                for (k, p) in parts.into_iter().enumerate() {
                    let k = self.terms.bv(64, k as u64);
                    let t = self.terms.select(words, k);
                    let item = match &elem {
                        Ty::Int(_, signed) => Val::Int { signed: *signed, t },
                        _ => Val::Bool(t),
                    };
                    eqs.push(self.equal(item, p, line)?);
                }
                self.terms.and(&eqs)
            }
            (Val::Slice { elem: ea, len: la, words: wa }, Val::Slice { elem: eb, len: lb, words: wb })
            | (Val::Slice { elem: ea, len: la, words: wa }, Val::Words { elem: eb, len: lb, words: wb })
            | (Val::Words { elem: ea, len: la, words: wa }, Val::Slice { elem: eb, len: lb, words: wb })
            | (Val::Words { elem: ea, len: la, words: wa }, Val::Words { elem: eb, len: lb, words: wb })
                if ea == eb =>
            {
                let same_len = self.terms.eq(la, lb);
                let same_words = self.terms.eq(wa, wb);
                self.terms.and(&[same_len, same_words])
            }
            (Val::Option { some, inner }, Val::Option { some: other, inner: beside }) => {
                let alike = self.terms.eq(some, other);
                let inside = match (*inner, *beside) {
                    (Val::Never, _) | (_, Val::Never) => self.terms.bool(true),
                    (a, b) => self.equal(a, b, line)?,
                };
                let inside = self.terms.implies(some, inside);
                self.terms.and(&[alike, inside])
            }
            (Val::Struct(name, a), Val::Struct(other, b)) if self.world.same_type(&name, &other) && a.len() == b.len() => {
                let parts = a.into_iter().zip(b).map(|((_, a), (_, b))| self.equal(a, b, line)).collect::<Result<Vec<_>>>()?;
                self.terms.and(&parts)
            }
            (Val::Unit, Val::Unit) => self.terms.bool(true),
            (Val::Pid { set, index }, Val::Pid { set: other, index: beside }) => self.terms.same(&[set, index], &[other, beside]),
            (Val::Enum { tag, cases, .. }, Val::Enum { tag: other, cases: beside, .. }) => {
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
        let Val::Range(mut lo, mut hi, inclusive) = range else { return refuse(line, "`choose` over something other than a range") };
        if let (Val::Lit(a, x), Val::Lit(b, y)) = (&*lo, &*hi) {
            let (a, b, need) = (*a, *b + i128::from(inclusive), x.max(*y));
            match ty {
                Some(ty @ Ty::Int(..)) => (*lo, *hi) = (self.coerce(Val::Lit(a, need), ty, line)?, self.coerce(Val::Lit(b - i128::from(inclusive), need), ty, line)?),
                _ if a < 0 || b <= a || b - a > UNTYPED => {
                    return refuse(line, "`choose` over literals whose integer type is not written: annotate its `let`");
                }
                _ => {
                    let picked = self.terms.fresh("choice", Sort::Scalar(Scalar::Bv(64)));
                    self.choices.push(picked);
                    let all: Vec<(Vec<T>, i128)> = (a..b)
                        .map(|n| {
                            let at = self.terms.bv(64, n as u64);
                            (vec![self.terms.eq(picked, at)], n)
                        })
                        .collect();
                    let any: Vec<T> = all.iter().map(|(when, _)| when[0]).collect();
                    let fact = self.terms.or(&any);
                    self.facts.push(fact);
                    return self.few(all, need, line);
                }
            }
        }
        let (ty, lo, hi) = self.range(*lo, *hi, line)?;
        let picked = self.fresh(&ty, "choice");
        let Val::Int { signed, t } = picked else { unreachable!() };
        self.choices.push(t);
        let (lt, le) = if signed { ("bvslt", "bvsle") } else { ("bvult", "bvule") };
        let above = self.terms.cmp(le, lo, t);
        let below = self.terms.cmp(if inclusive { le } else { lt }, t, hi);
        let inside = self.terms.and(&[above, below]);
        let empty = {
            let some = self.terms.cmp(if inclusive { le } else { lt }, lo, hi);
            self.terms.not(some)
        };
        let fact = self.terms.or(&[inside, empty]);
        self.facts.push(fact);
        if !signed && self.terms.as_bool(empty) == Some(false) {
            if let Some(top) = self.most(hi) {
                let limit = if inclusive { top } else { top.saturating_sub(1) };
                self.bounds.insert(t, limit);
            }
        }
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
            (Val::Int { signed, t }, _) | (_, Val::Int { signed, t }) => Ty::Int(self.terms.width(*t), *signed),
            _ => Ty::Int(64, false),
        };
        let Ty::Int(w, _) = ty else { unreachable!() };
        let ends = [lo, hi].map(|end| self.coerce(end, &ty, line).and_then(|end| self.int(end, w, line)));
        let [lo, hi] = ends;
        Ok((ty, lo?, hi?))
    }

    /// The number that a constant word of a `signed` type or another stands for.
    pub(super) fn constant(&self, t: T, signed: bool) -> Option<i128> {
        let (n, w) = (i128::from(self.terms.as_bv(t)?), self.terms.width(t));
        Some(if signed && n >> (w - 1) & 1 == 1 { n - (1 << w) } else { n })
    }

    pub(super) fn typed(&mut self, e: &Expr, ty: &Ty) -> Result<Val> {
        match (&*e.kind, ty) {
            (ExprKind::Call(name, args), Ty::Set(key)) if args.is_empty() && matches!(name.as_str(), "BTreeSet::new" | "HashSet::new") => {
                let no = self.terms.bool(false);
                Ok(Val::Set { name: String::new(), key: (**key).clone(), map: self.terms.constant_map(no) })
            }
            (ExprKind::Macro(name, body), Ty::Slice(elem)) if name == "vec" => {
                self.eval_vec_macro(body, Some(elem), e.line)
            }
            (ExprKind::Call(name, args), Ty::Slice(elem)) if is_vec_ctor(name).is_some() => {
                let (explicit, with_cap) = is_vec_ctor(name).unwrap();
                if with_cap {
                    let [cap] = args.as_slice() else {
                        return refuse(e.line, format!("the call `{name}(..)`"));
                    };
                    let cap = self.typed(cap, &Ty::Int(64, false))?;
                    let cap = self.int(cap, 64, e.line)?;
                    self.holds_many(cap, explicit.as_ref().unwrap_or(elem), e.line)?;
                } else if !args.is_empty() {
                    return refuse(e.line, format!("the call `{name}(..)`"));
                }
                let ty = explicit.as_ref().unwrap_or(elem);
                self.empty_slice(ty, e.line)
            }
            (ExprKind::Call(name, args), ty)
                if args.is_empty()
                    && matches!(name.as_str(), "Default::default" | "std::default::Default::default" | "core::default::Default::default") =>
            {
                let resolved = self.resolve_ty(ty);
                if let Ty::Struct(s) = &resolved {
                    if let Some(f) = self.lookup_method_fn(s, "default") {
                        return self.invoke(f, None, &[], &format!("the call `{name}(..)`"), e.line);
                    }
                    let world = self.world;
                    if let Some(mon) = world.monitors.get(s) {
                        return self.init_monitor(s, mon, e.line);
                    }
                }
                if self.is_known_ty(&resolved) {
                    let v = self.zero(&resolved, "");
                    if !matches!(v, Val::Opaque(_)) {
                        return Ok(v);
                    }
                }
                refuse(e.line, format!("the call `{name}(..)`"))
            }
            (ExprKind::Repeat(item, count), Ty::Array(elem, len)) => {
                let item = self.typed(item, elem)?;
                let count = self.expr(count)?;
                let count = self.int(count, 64, e.line)?;
                let shape = self.array_len(len)?;
                if let (Err(n), Some(m)) = (&shape, self.terms.as_bv(count)) {
                    if *n != m {
                        return refuse(e.line, format!("mismatched array length (expected {n}, found {m})"));
                    }
                    if m <= 16 {
                        return Ok(Val::Array(vec![item; m as usize]));
                    }
                } else if let (Ok(t), Some(m)) = (&shape, self.terms.as_bv(count)) {
                    if self.terms.as_bv(*t).is_some_and(|n| n != m) {
                        return refuse(e.line, format!("mismatched array length (expected {}, found {m})", self.terms.as_bv(*t).unwrap()));
                    }
                }
                let item = self.word(item, e.line)?;
                let len = match shape {
                    Ok(t) => t,
                    Err(n) => self.terms.bv(64, n),
                };
                Ok(Val::Words { elem: (**elem).clone(), len, words: self.terms.constant_array(item) })
            }
            (ExprKind::Binary(op, x, y), Ty::Int(..)) if slides(e) && !COMPARES.contains(&op.as_str()) => {
                let a = self.typed(x, ty)?;
                let b = if matches!(op.as_str(), "<<" | ">>") { self.amount_of(y)? } else { self.typed(y, ty)? };
                self.binary(op, a, b, e.line)
            }
            (ExprKind::Unary('!', inner), Ty::Int(..)) if slides(e) => {
                let v = self.typed(inner, ty)?;
                self.flipped(v, e.line)
            }
            (ExprKind::Tuple(parts), Ty::Tuple(types)) if parts.len() == types.len() && !parts.is_empty() => {
                Ok(Val::Tuple(parts.iter().zip(types).map(|(e, ty)| self.typed(e, ty)).collect::<Result<_>>()?))
            }
            (ExprKind::Closure(var, body), Ty::Array(elem, len)) => {
                let shape = self.array_len(len)?;
                if let Err(n) = shape {
                    if n <= 16 {
                        let parts = (0..n)
                            .map(|k| {
                                let k = Val::Int { signed: false, t: self.terms.bv(64, k) };
                                self.applied(var, k, body, Some(elem))
                            })
                            .collect::<Result<_>>()?;
                        return Ok(Val::Array(parts));
                    }
                }
                let bound = self.terms.fresh("k", Sort::Scalar(Scalar::Bv(64)));
                let sites = self.sites.len();
                let item = self.applied(var, Val::Int { signed: false, t: bound }, body, Some(elem))?;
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
                    self.under(inside, true, |s| s.applied(var, Val::Int { signed: false, t: k }, body, Some(elem)))?;
                }
                Ok(Val::Words { elem: (**elem).clone(), len, words: self.terms.lambda(bound, item) })
            }
            (ExprKind::Call(name, args), Ty::Int(..)) if name == "__dg_choose" && args.len() == 1 => {
                let range = self.expr(&args[0])?;
                self.choose(range, Some(ty), e.line)
            }
            (ExprKind::If(cond, then, otherwise), _) => self.conditional(cond, then, otherwise.as_ref(), Some(ty), e.line),
            (ExprKind::Match(on, arms), _) => {
                let wants_value = arms.iter().any(|a| !matches!(a.0, Pattern::Any | Pattern::Bind(_)));
                let on = self.unsigned(|s| if wants_value { s.used(on) } else { s.expr(on) })?;
                self.arms(&on, arms, Some(ty), e.line)
            }
            (ExprKind::Block(b), _) => self.block(b, Some(ty)),
            (ExprKind::Loop(body, spec), _) => {
                if !spec.invariants.is_empty() || !spec.decreases.is_empty() {
                    self.verify_loop(None, body, None, spec, e.line)?;
                } else {
                    self.repeat(e.line, &mut |s| s.block(body, None).map(|_| ()))?;
                }
                Ok(Val::Unit)
            }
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

    fn conditional(&mut self, cond: &Expr, then: &Block, otherwise: Option<&Expr>, ty: Option<&Ty>, line: u32) -> Result<Val> {
        let cond = self.unsigned(|s| s.expr(cond))?;
        let cond = self.truth(cond, line)?;
        self.branch(cond, line, |s| s.block(then, ty), |s| match otherwise {
            Some(e) => s.maybe_typed(e, ty),
            None => Ok(Val::Unit),
        })
    }

    pub fn typed_tokens(&mut self, tokens: &[Token], ty: &Ty, line: u32) -> Result<Val> {
        let e = known_expression(tokens, line)?;
        self.typed(&e, ty)
    }

    /// Reads a predicate, whose quantifiers may err on the safe side.
    pub fn predicate(&mut self, tokens: &[Token], line: u32) -> Result<Val> {
        (self.positive, self.stated, self.needed) = (Some(true), true, true);
        self.tokens(tokens, line)
    }

    pub fn tokens(&mut self, tokens: &[Token], line: u32) -> Result<Val> {
        let e = known_expression(tokens, line)?;
        self.expr(&e)
    }

    pub(super) fn applied(&mut self, var: &str, v: Val, body: &Expr, ty: Option<&Ty>) -> Result<Val> {
        self.scopes.push(Vals::from([(var.to_owned(), v)]));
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
    pub(super) fn through<X>(&mut self, all: bool, exact: bool, run: impl FnOnce(&mut Self) -> Result<X>) -> Result<X> {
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
            Is::Method(_, name, _) => matches!(name.as_str(), "all" | "any" | "is_empty" | "contains"),
            Is::Macro(name, _) => name == super::mail::MACRO,
            Is::Binary(op, ..) => matches!(op.as_str(), "&&" | "||" | "==" | "!=" | "<" | "<=" | ">" | ">="),
            Is::If(..) | Is::Match(..) | Is::Block(_) => true,
            Is::Int(..) | Is::Bool(_) | Is::Text(_) | Is::Name(_) | Is::Assign(..) | Is::Cast(..) | Is::Call(..) => false,
            Is::Field(..) | Is::Index(..) | Is::Array(_) | Is::Repeat(..) | Is::Tuple(_) | Is::Struct(..) | Is::Range(..) => false,
            Is::Closure(..) | Is::Lambda(..) | Is::For(..) | Is::While(..) | Is::Loop(..) | Is::Break | Is::Continue | Is::Return(_) => false,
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
        let v = if helps { self.value_of(e) } else { self.unsigned(|s| s.value_of(e)) };
        self.needed = needed;
        let v = v?;
        let (true, Some(positive), Val::Bool(holds)) = (self.lenient, self.positive, &v) else { return Ok(v) };
        let (over, rest): (Vec<Site>, Vec<Site>) = self.sites.drain(from..).partition(|s| s.kind == Kind::Overflow);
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
            ExprKind::Int(n, None) => Ok(Val::lit(*n)),
            ExprKind::Int(n, Some(ty)) => self.coerce(Val::lit(*n), &parse_ty(ty), line),
            ExprKind::Bool(b) => Ok(Val::Bool(self.terms.bool(*b))),
            ExprKind::Text(text) => self.bytes_val(text.as_bytes()),
            ExprKind::Name(name) => match name.as_str() {
                "None" => Ok(Val::Option { some: self.terms.bool(false), inner: Box::new(Val::Never) }),
                "u8::MAX" | "u16::MAX" | "u32::MAX" | "u64::MAX" | "usize::MAX" => {
                    self.coerce(Val::lit(-1), &parse_ty(name.trim_end_matches("::MAX")), line)
                }
                "u8::MIN" | "u16::MIN" | "u32::MIN" | "u64::MIN" | "usize::MIN" => {
                    self.coerce(Val::lit(0), &parse_ty(name.trim_end_matches("::MIN")), line)
                }
                "i8::MAX" | "i16::MAX" | "i32::MAX" | "i64::MAX" | "isize::MAX" => {
                    let Ty::Int(w, true) = parse_ty(name.trim_end_matches("::MAX")) else { unreachable!() };
                    let top = if w >= 64 { i64::MAX as u64 } else { (1u64 << (w - 1)) - 1 };
                    Ok(Val::Int { signed: true, t: self.terms.bv(w, top) })
                }
                "i8::MIN" | "i16::MIN" | "i32::MIN" | "i64::MIN" | "isize::MIN" => {
                    let Ty::Int(w, true) = parse_ty(name.trim_end_matches("::MIN")) else { unreachable!() };
                    let least = if w >= 64 { 1u64 << 63 } else { 1u64 << (w - 1) };
                    Ok(Val::Int { signed: true, t: self.terms.bv(w, least) })
                }
                _ => match self.variant(name) {
                    Some((ty, k)) => self.enumerated(&ty, k, Vec::new(), line),
                    None if !direct && self.refers(name) => Ok(Val::Ref(vec![(self.terms.bool(true), name.clone())])),
                    None => match self.alias(name) {
                        Some(to) if direct => self.followed(&to, line),
                        _ => self.lookup(name, line),
                    },
                },
            },
            ExprKind::Unary('&', e) => self.used(e),
            ExprKind::Unary('*', e) => match self.used(e)? {
                Val::Ptr { root, steps, offset, elem } => self.pointer_read(&root, &steps, &offset, &elem, line),
                v => Ok(v),
            },
            ExprKind::Unary(MUTABLY, _) => refuse(line, "a `&mut` that is not an argument of a function in this file"),
            ExprKind::Unary('!', inner) => {
                self.positive = self.positive.map(|p| !p);
                let v = self.expr(inner);
                self.positive = self.positive.map(|p| !p);
                let v = v?;
                self.flipped(v, line)
            }
            ExprKind::Unary(_, inner) => match self.expr(inner)? {
                Val::Lit(n, need) => Ok(Val::Lit(-n, Need { minus: true, ..need })),
                Val::MathInt(t) => Ok(Val::MathInt(self.terms.int_neg(t))),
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
                let b = self.only_where(runs, self.hazy == hazy, writes(b), line, |s| s.expr(b))?;
                let b = self.truth(b, line)?;
                Ok(Val::Bool(if op == "&&" { self.terms.and(&[a, b]) } else { self.terms.or(&[a, b]) }))
            }
            ExprKind::Binary(..) if shifted(e) && loose(e) && !compares(e) => refuse(line, "a literal moved by a number that is not one, where nothing says its integer type: write it, as in `1u64 << k`"),
            ExprKind::Binary(op, x, y) => {
                let (a, b) = self.unsigned(|s| s.operands(op, x, y))?;
                let untyped = matches!((&a, &b), (Val::Lit(..), Val::Lit(..)));
                let out = self.binary(op, a, b, line)?;
                match out {
                    Val::Lit(n, _) if untyped && n > i128::from(i8::MAX) && (self.literal_name(x) || self.literal_name(y)) => {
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
                let is_default = op.is_empty()
                    && matches!(
                        &*value.kind,
                        ExprKind::Call(name, args)
                            if args.is_empty()
                                && matches!(
                                    name.as_str(),
                                    "Default::default"
                                        | "std::default::Default::default"
                                        | "core::default::Default::default"
                                )
                    );
                let slid = (!is_default && slides(value)).then(|| self.expr(target)).transpose()?;
                let v = if is_default {
                    let cur = self.expr(target)?;
                    match self.val_ty(&cur) {
                        Some(ty) => self.typed(value, &ty)?,
                        None => self.expr(value)?,
                    }
                } else {
                    match &slid {
                        Some(old) if !matches!(op.as_str(), "<<" | ">>") => self.beside(value, Some(old), false)?,
                        None => self.expr(value)?,
                        _ => self.beside(value, None, true)?,
                    }
                };
                if let ExprKind::Name(name) = &*target.kind {
                    if self.alias(name).is_some() && !(op.is_empty() && matches!(v, Val::Ref(_))) {
                        return refuse(line, format!("a write to the reference `{name}` and not to what it refers to"));
                    }
                }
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
                let v = if slides(e) { self.beside(e, None, true)? } else { self.expr(e)? };
                let v = self.number(v, line)?;
                let to = parse_ty(ty);
                // `3000000000 as u64` is a `u64` from the start, but in `(1 << 40) as u64` the shift is on `i32`.
                if !written(e) {
                    match &v {
                        Val::Lit(n, need) => self.defaulted(*need, &[*n], line)?,
                        Val::Lits(all, need) => self.defaulted(*need, &all.iter().map(|(_, n)| *n).collect::<Vec<_>>(), line)?,
                        _ => {}
                    }
                }
                match (v, &to) {
                    (v @ (Val::Lit(..) | Val::Lits(..) | Val::Int { .. } | Val::MathInt(_)), Ty::MathInt) => {
                        Ok(Val::MathInt(self.math_int_of(v, line)?))
                    }
                    (v @ (Val::Lit(..) | Val::Lits(..)), Ty::Int(..)) => self.coerce(v, &to, line),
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
                        None => self.of_message(k, field, line),
                    },
                    Val::Procs(set) if self.world.procs[set].domain.is_some() => {
                        let name = &self.world.procs[set].name;
                        refuse(line, format!("`{name}.{field}`: `{name}` names a set of processes, even if it has one: write `{name}[0].{field}`"))
                    }
                    Val::Procs(set) => {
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
                if matches!(&*index.kind, ExprKind::Range(..)) {
                    let range = self.still(index, "an index", |s| s.expr(index))?;
                    return self.index(base, range, line);
                }
                let index = self.still(index, "an index", |s| s.unsigned(|s| s.typed(index, &Ty::Int(64, false))))?;
                self.index(base, index, line)
            }
            ExprKind::If(cond, then, otherwise) => self.conditional(cond, then, otherwise.as_ref(), None, line),
            ExprKind::Match(on, arms) => {
                let wants_value = arms.iter().any(|a| !matches!(a.0, Pattern::Any | Pattern::Bind(_)));
                let on = self.unsigned(|s| if wants_value { s.used(on) } else { s.expr(on) })?;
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
                    // A repeat whose element type the item tells, as rustc reads `[0u8; 240]`, is
                    // the same words the whole way. A plain literal leaves that type to its use,
                    // so without a written one nothing says where the element ends.
                    _ => {
                        let elem_ty = match &item {
                            Val::Int { signed, t } => Ty::Int(self.terms.width(*t), *signed),
                            Val::Bool(_) => Ty::Bool,
                            _ => return refuse(line, "a repeat array whose type is not written"),
                        };
                        let fill = self.word(item, line)?;
                        Ok(Val::Words { elem: elem_ty, len: count, words: self.terms.constant_array(fill) })
                    }
                }
            }
            ExprKind::Tuple(parts) if parts.is_empty() => Ok(Val::Unit),
            ExprKind::Tuple(parts) => Ok(Val::Tuple(parts.iter().map(|p| self.expr(p)).collect::<Result<_>>()?)),
            ExprKind::Struct(name, fields) if self.variant(name).is_some() => {
                let (ty, k) = self.variant(name).unwrap();
                let world = self.world;
                let mut values = Vec::new();
                let in_order = fields.iter().map(|(n, _)| n).eq(world.enums[&ty][k].1.iter().map(|(n, _)| n));
                for (f, ty) in &world.enums[&ty][k].1 {
                    let Some((_, e)) = fields.iter().find(|(n, _)| n == f) else { return refuse(line, format!("a `{name}` without its `{f}`")) };
                    values.push(if in_order { self.typed(e, ty)? } else { self.still(e, "fields in another order than they are declared in", |s| s.typed(e, ty))? });
                }
                self.enumerated(&ty, k, values, line)
            }
            ExprKind::Struct(name, fields) => {
                let found = self.resolve_candidates(name).into_iter().find(|cand| self.world.structs.contains_key(cand));
                let Some(struct_name) = found else { return refuse(line, format!("the type `{name}`")) };
                let types = self.world.structs[&struct_name].clone();
                let mut out = Vals::new();
                for (f, e) in fields {
                    let Some((_, ty)) = types.iter().find(|(n, _)| n == f) else { return refuse(line, format!("the field `{f}`")) };
                    out.insert(f.clone(), self.typed(e, ty)?);
                }
                if out.len() != types.len() {
                    return refuse(line, format!("a partial `{name}` literal"));
                }
                Ok(Val::Struct(struct_name, out))
            }
            ExprKind::Range(lo, hi, inclusive) => {
                Ok(Val::Range(Box::new(self.expr(lo)?), Box::new(self.expr(hi)?), *inclusive))
            }
            ExprKind::Closure(..) | ExprKind::Lambda(..) => refuse(line, "a closure here"),
            ExprKind::For(var, range, body, spec) => {
                let domain = self.expr(range)?;
                let before = self.terms.len();
                if !spec.invariants.is_empty() || !spec.decreases.is_empty() {
                    self.verify_for_loop(var, domain, body, spec, line)?;
                } else if !self.try_array_copy_loop(var, &domain, body, line)? {
                    match domain {
                        // A walk over a slice as rustc writes it: `for x in v.iter()` reads what
                        // the slice holds at each place in turn, so long as the places it may run
                        // stay within the unroll of the loop the reader reads them with.
                        Val::Slice { elem, len, words } | Val::Words { elem, len, words } => {
                            if !matches!(elem, Ty::Bool | Ty::Int(..)) {
                                return refuse(line, "a `Vec` of compound values");
                            }
                            let Some(to) = self.most(len).filter(|to| to.saturating_sub(1) < UNROLL as u64) else { return refuse(line, ENDLESS) };
                            let (stop, skip) = (self.stop, self.skip);
                            for n in 0..to {
                                let at = self.terms.bv(64, n);
                                let inside = self.terms.cmp("bvult", at, len);
                                let found = self.terms.select(words, at);
                                let v = match &elem {
                                    Ty::Int(_, signed) => Val::Int { signed: *signed, t: found },
                                    _ => Val::Bool(found),
                                };
                                self.when_active(line, &mut |s: &mut Self| {
                                    s.branch(inside, line, |s| {
                                        s.scopes.push(Vals::from([(var.to_owned(), v.clone())]));
                                        let out = s.block(body, None);
                                        s.scopes.pop();
                                        out
                                    }, |_| Ok(Val::Unit)).map(|_| ())
                                })?;
                                self.skip = skip;
                            }
                            self.stop = stop;
                        }
                        domain => self.for_loop(var, domain, line, &mut |s| s.block(body, None).map(|_| ()))?,
                    }
                }
                self.note_subterm(|| format!("`for {var}` loop"), line, before);
                Ok(Val::Unit)
            }
            ExprKind::While(cond, body, spec) => {
                let before = self.terms.len();
                let inferred = self.infer_while(cond, body, spec, line);
                let spec = inferred.as_ref().unwrap_or(spec);
                if !spec.invariants.is_empty() || !spec.decreases.is_empty() {
                    self.verify_loop(Some(cond), body, None, spec, line)?;
                } else {
                    self.repeat(line, &mut |s| {
                        let cond = s.expr(cond)?;
                        let cond = s.truth(cond, line)?;
                        s.leave_unless(cond);
                        s.when_active(line, &mut |s| s.block(body, None).map(|_| ()))
                    })?;
                }
                self.note_subterm(|| "`while` loop".to_owned(), line, before);
                Ok(Val::Unit)
            }
            ExprKind::Loop(body, spec) => {
                let before = self.terms.len();
                if !spec.invariants.is_empty() || !spec.decreases.is_empty() {
                    self.verify_loop(None, body, None, spec, line)?;
                } else {
                    self.repeat(line, &mut |s| s.block(body, None).map(|_| ()))?;
                }
                self.note_subterm(|| "`loop`".to_owned(), line, before);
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

    fn flipped(&mut self, v: Val, line: u32) -> Result<Val> {
        match v {
            Val::Bool(t) => Ok(Val::Bool(self.terms.not(t))),
            Val::Lit(n, need) => {
                let raw = if n < 0 { -n - 1 } else { n };
                let need = Need { bits: need.bits.max(bits(raw)), flipped: true, ..need };
                Ok(Val::Lit(-n - 1, need))
            }
            Val::Int { signed, t } => {
                let w = self.terms.width(t);
                let ones = self.terms.bv(w, u64::MAX);
                Ok(Val::Int { signed, t: self.terms.bin("bvxor", t, ones) })
            }
            Val::Opaque(what) => refuse(line, what),
            _ => refuse(line, "`!` on this value"),
        }
    }

    /// The operands of `op`. A literal that is moved by what only a run knows has the type of the other
    /// operand, and `i32` where that is made of such literals too.
    fn operands(&mut self, op: &str, x: &Expr, y: &Expr) -> Result<(Val, Val)> {
        if matches!(op, "<<" | ">>") {
            return Ok((self.used(x)?, self.amount_of(y)?));
        }
        let free = loose(x) && loose(y);
        if slides(y) && !loose(x) {
            let a = self.used(x)?;
            let b = self.beside(y, Some(&a), free)?;
            return Ok((a, b));
        }
        if slides(x) || slides(y) {
            // The right side says the type of the left, and is read first.
            let of = "an operand beside a literal without a type";
            let b = self.still(y, of, |s| if loose(y) { s.beside(y, None, free) } else { s.used(y) })?;
            let a = self.still(x, of, |s| s.beside(x, Some(&b), free))?;
            return Ok((a, b));
        }
        Ok((self.used(x)?, self.used(y)?))
    }

    fn amount_of(&mut self, e: &Expr) -> Result<Val> {
        self.unsigned(|s| s.beside(e, None, true))
    }

    /// The value of `e`, which has the type of `like`, or `i32` if it is `free` of anything that says
    /// another.
    pub fn beside(&mut self, e: &Expr, like: Option<&Val>, free: bool) -> Result<Val> {
        match like {
            _ if !slides(e) => self.used(e),
            Some(Val::Int { signed, t }) => {
                let ty = Ty::Int(self.terms.width(*t), *signed);
                self.typed(e, &ty)
            }
            _ if free && loose(e) => self.typed(e, &Ty::Int(32, true)),
            _ => self.used(e),
        }
    }

    fn macro_call(&mut self, name: &str, body: &[Token], line: u32) -> Result<Val> {
        let parts = split_top(body, ",");
        match name {
            super::mail::MACRO => self.messages(body, line),
            "log" | "println" | "eprintln" | "print" | "eprint" => {
                let writes = |t: &Token| t.is("mut") || t.is("{") || (t.text.ends_with('=') && !matches!(t.text.as_str(), "==" | "<=" | ">=" | "!=") && t.kind == crate::lexer::Kind::Punct);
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
                let holds = if name == "assert_ne" { self.terms.not(same) } else { same };
                let fails = self.terms.not(holds);
                self.shown(parts.get(3..).unwrap_or_default(), fails, line);
                self.require(holds, line);
                Ok(Val::Unit)
            }
            "vec" => self.eval_vec_macro(body, None, line),
            "panic" | "unreachable" | "todo" | "unimplemented" => {
                let yes = self.terms.bool(true);
                self.shown(parts.get(1..).unwrap_or_default(), yes, line);
                self.site(yes, line, Kind::Panic);
                Ok(Val::Never)
            }
            _ => refuse(line, format!("the macro `{name}!`")),
        }
    }

    fn arms(&mut self, on: &Val, arms: &[(Pattern, Option<Expr>, Expr)], ty: Option<&Ty>, line: u32) -> Result<Val> {
        let Some((pattern, guard, body)) = arms.first() else {
            let yes = self.terms.bool(true);
            self.site(yes, line, Kind::Panic);
            return Ok(Val::Never);
        };
        if let Some(apart) = apart(pattern, guard.as_ref(), line)? {
            let arms: Vec<_> = apart.into_iter().map(|p| (p, guard.clone(), body.clone())).chain(arms[1..].iter().cloned()).collect();
            return self.arms(on, &arms, ty, line);
        }
        let mut bound = Vals::new();
        let mut fits = self.fits(pattern, on, &mut bound, line)?;
        if let Some(guard) = guard {
            let g = self.only_where(fits, true, writes(guard), line, |s| {
                s.scopes.push(bound.clone());
                let g = s.unsigned(|s| s.expr(guard));
                s.scopes.pop();
                g
            })?;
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
        for cand in self.resolve_candidates(ty) {
            if let Some(k) = self.world.enums.get(&cand).and_then(|vs| vs.iter().position(|(v, _)| v == variant)) {
                return Some((cand, k));
            }
        }
        None
    }

    pub fn enumerated(&mut self, ty: &str, k: usize, values: Vec<Val>, line: u32) -> Result<Val> {
        let variants = &self.world.enums[ty];
        if variants[k].1.len() != values.len() {
            return refuse(line, format!("a partial `{ty}::{}`", variants[k].0));
        }
        let mut cases = vec![Val::Never; variants.len()];
        cases[k] = Val::Tuple(values);
        Ok(Val::Enum { name: ty.to_owned(), tag: self.terms.bv(8, k as u64), cases })
    }

    pub fn fits(&mut self, p: &Pattern, v: &Val, bound: &mut Vals, line: u32) -> Result<T> {
        Ok(match (p, v) {
            (Pattern::Path(path, fields), Val::Enum { name, tag, cases }) => {
                let Some((_, k)) = self.variant(path).filter(|(ty, _)| self.world.same_type(ty, name)) else {
                    return refuse(line, format!("the pattern `{path}`"));
                };
                let number = self.terms.bv(8, k as u64);
                let here = self.terms.eq(*tag, number);
                let world = self.world;
                let mut parts = vec![here];
                for (f, p) in fields {
                    let Some(at) = world.enums[name][k].1.iter().position(|(n, _)| n == f) else { return refuse(line, format!("the field `{f}` of `{path}`")) };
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
            (Pattern::Path(path, fields), Val::Struct(name, values))
                if self.resolve_candidates(path).iter().any(|c| self.world.same_type(c, name)) =>
            {
                let mut parts = Vec::new();
                for (f, p) in fields {
                    let Some(v) = values.get(f) else { return refuse(line, format!("the field `{f}` of `{path}`")) };
                    parts.push(self.fits(p, v, bound, line)?);
                }
                self.terms.and(&parts)
            }
            (Pattern::Any, _) => self.terms.bool(true),
            (Pattern::Bind(name), v) => {
                bound.insert(name.clone(), v.clone());
                self.terms.bool(true)
            }
            (Pattern::Int(n), v) => self.equal(v.clone(), Val::lit(*n), line)?,
            (Pattern::Bool(b), Val::Bool(t)) => if *b { *t } else { self.terms.not(*t) },
            (Pattern::Or(all), v) => {
                let (mut parts, mut binds) = (Vec::new(), Vec::new());
                for p in all {
                    let mut own = Vals::new();
                    parts.push(self.fits(p, v, &mut own, line)?);
                    binds.push(own);
                }
                // The first alternative that fits gives the names their values.
                let mut named = binds.pop().unwrap_or_default();
                for (fits, own) in parts.iter().zip(binds).rev() {
                    named = self.merge_map(*fits, own, named, line)?;
                }
                bound.extend(named);
                self.terms.or(&parts)
            }
            (Pattern::Tuple(all), Val::Tuple(vs)) if all.len() == vs.len() => {
                let parts = all.iter().zip(vs).map(|(p, v)| self.fits(p, v, bound, line)).collect::<Result<Vec<_>>>()?;
                self.terms.and(&parts)
            }
            (Pattern::Tuple(all), Val::Never) => {
                all.iter().for_each(|p| names(p, &mut |n| drop(bound.insert(n.to_owned(), Val::Never))));
                self.terms.bool(true)
            }
            (Pattern::Variant(name, inner), Val::Option { some, inner: v }) => match (name.as_str(), inner) {
                ("Some", Some(p)) => {
                    let inside = self.fits(p, v, bound, line)?;
                    self.terms.and(&[*some, inside])
                }
                ("None", None) => self.terms.not(*some),
                _ => return refuse(line, format!("the pattern `{name}`")),
            },
            (Pattern::Variant(name, Some(p)), Val::Result { ok, good, bad }) => {
                let (tag, v) = if name == "Ok" { (*ok, good) } else { (self.terms.not(*ok), bad) };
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
        let known = self.terms.as_bool(cond).or_else(|| self.terms.decided_by(&self.path, cond));
        match known.or_else(|| (self.repeating > 0).then(|| self.limited(cond)).flatten()) {
            Some(true) => return then(self),
            Some(false) => return otherwise(self),
            None => {}
        }
        if self.branches.is_some() {
            let mut all = self.path.clone();
            all.push(self.assumed);
            let when = self.terms.and(&all);
            if let Some(branches) = &mut self.branches {
                branches.push((when, cond, line));
            }
        }
        let before = (self.state.clone(), self.scopes.clone(), self.stop, self.skip, self.returned, self.assumed, self.value.clone());
        let a = self.under(cond, true, then)?;
        let after = (
            std::mem::replace(&mut self.state, before.0),
            std::mem::replace(&mut self.scopes, before.1),
            std::mem::replace(&mut self.stop, before.2),
            std::mem::replace(&mut self.skip, before.3),
            std::mem::replace(&mut self.returned, before.4),
            std::mem::replace(&mut self.assumed, before.5),
            std::mem::replace(&mut self.value, before.6),
        );
        let not = self.terms.not(cond);
        let b = self.under(not, true, otherwise)?;
        self.rejoin(cond, after, line)?;
        self.merge(cond, a, b, line)
    }

    /// Where `cond` holds, the run is at `after` instead of here.
    fn rejoin(&mut self, cond: T, after: Paused, line: u32) -> Result<()> {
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
        self.assumed = self.terms.ite(cond, after.5, self.assumed);
        let value = std::mem::replace(&mut self.value, Val::Never);
        self.value = self.merge(cond, after.6, value, line)?;
        Ok(())
    }

    fn when_active(&mut self, line: u32, run: &mut dyn FnMut(&mut Self) -> Result<()>) -> Result<()> {
        let left = self.terms.or(&[self.stop, self.skip, self.returned]);
        let active = self.terms.not(left);
        self.branch(active, line, |s| run(s).map(|()| Val::Unit), |_| Ok(Val::Unit)).map(|_| ())
    }

    fn leave_unless(&mut self, cond: T) {
        let cond = self.limited(cond).map_or(cond, |b| self.terms.bool(b));
        let not = self.terms.not(cond);
        self.stop = self.terms.or(&[self.stop, not]);
    }

    fn repeat(&mut self, line: u32, body: &mut dyn FnMut(&mut Self) -> Result<()>) -> Result<()> {
        if !self.world.limits.is_empty() {
            let (path, sure) = (self.path.len(), self.sure.len());
            self.repeating += 1;
            let out = self.repeat_apart(line, body);
            self.repeating -= 1;
            self.path.truncate(path);
            self.sure.truncate(sure);
            return out;
        }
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
        refuse(line, ENDLESS)
    }

    fn try_array_copy_loop(&mut self, var: &str, range: &Val, body: &Block, line: u32) -> Result<bool> {
        if body.value.is_some() || body.stmts.len() != 1 {
            return Ok(false);
        }
        let Item::Expr(stmt) = &body.stmts[0] else { return Ok(false) };
        let ExprKind::Assign(op, target, rhs) = &*stmt.kind else { return Ok(false) };
        if !op.is_empty() {
            return Ok(false);
        }
        let ExprKind::Index(dst_expr, dst_idx) = &*target.kind else { return Ok(false) };
        let ExprKind::Index(src_expr, src_idx) = &*rhs.kind else { return Ok(false) };
        let is_var_index = |e: &Expr| match &*e.kind {
            ExprKind::Name(n) => n == var,
            ExprKind::Cast(inner, ty) if ty == "usize" => matches!(&*inner.kind, ExprKind::Name(n) if n == var),
            _ => false,
        };
        if !is_var_index(dst_idx) || !is_var_index(src_idx) {
            return Ok(false);
        }
        fn is_pure_place(e: &Expr, var: &str) -> bool {
            match &*e.kind {
                ExprKind::Name(n) => n != var,
                ExprKind::Field(base, _) => is_pure_place(base, var),
                _ => false,
            }
        }
        if !is_pure_place(dst_expr, var) || !is_pure_place(src_expr, var) {
            return Ok(false);
        }
        let Val::Range(lo, hi, inclusive) = range else { return Ok(false) };
        let (lo_val, hi_val) = match (&**lo, &**hi) {
            (Val::Lit(a, _), Val::Lit(b, _)) => (*a, *b),
            (a, b) => {
                let (ty, a, b) = self.range(a.clone(), b.clone(), line)?;
                let Ty::Int(_, signed) = ty else { return Ok(false) };
                let (Some(a), Some(b)) = (self.constant(a, signed), self.constant(b, signed)) else {
                    return Ok(false);
                };
                (a, b)
            }
        };
        let hi_excl = hi_val + i128::from(*inclusive);
        if lo_val != 0 || hi_excl <= 0 || hi_excl > FOR_UNROLL {
            return Ok(false);
        }
        let (saved_state, saved_sites) = (self.state.clone(), self.sites.len());
        let (Ok(dst_val), Ok(src_val)) = (self.used(dst_expr), self.used(src_expr)) else {
            self.state = saved_state;
            self.sites.truncate(saved_sites);
            return Ok(false);
        };
        let (
            Val::Words { elem: dst_elem, len: dst_len, .. },
            Val::Words { elem: src_elem, len: src_len, .. },
        ) = (&dst_val, &src_val)
        else {
            self.state = saved_state;
            self.sites.truncate(saved_sites);
            return Ok(false);
        };
        let want_len = hi_excl as u64;
        if dst_elem != src_elem || self.terms.as_bv(*dst_len) != Some(want_len) || self.terms.as_bv(*src_len) != Some(want_len) {
            self.state = saved_state;
            self.sites.truncate(saved_sites);
            return Ok(false);
        }
        self.when_active(line, &mut |s| s.assign(dst_expr, src_val.clone()))?;
        Ok(true)
    }

    fn for_loop(&mut self, var: &str, range: Val, line: u32, body: &mut dyn FnMut(&mut Self) -> Result<()>) -> Result<()> {
        let Val::Range(lo, hi, inclusive) = range else { return refuse(line, "a `for` over something other than a range") };
        let (ty, lo, hi, need) = match (*lo, *hi) {
            (Val::Lit(a, x), Val::Lit(b, y)) => (None, a, b, x.max(y).reaching(b)),
            (a, b) => {
                let (ty, a, b) = self.range(a, b, line)?;
                let Ty::Int(_, signed) = ty else { unreachable!() };
                let (Some(a), Some(b)) = (self.constant(a, signed), self.constant(b, signed)) else {
                    return if signed { refuse(line, ENDLESS) } else { self.for_up_to(var, (ty, a, b, inclusive), line, body) };
                };
                (Some(ty), a, b, Need::default())
            }
        };
        let hi = hi + i128::from(inclusive);
        if hi - lo > FOR_UNROLL {
            return refuse(line, format!("a `for` of {} iterations without an interleaving point", hi - lo));
        }
        let (stop, skip) = (self.stop, self.skip);
        for n in lo..hi {
            let v = match &ty {
                Some(ty) => self.coerce(Val::lit(n), ty, line)?,
                None => Val::Lit(n, need),
            };
            self.when_active(line, &mut |s| {
                s.scopes.push(Vals::from([(var.to_owned(), v.clone())]));
                let out = body(s);
                s.scopes.pop();
                out
            })?;
            self.skip = skip;
        }
        self.stop = stop;
        Ok(())
    }

    /// A loop that goes on from the states that do not leave it alone, so that what it counts stays a
    /// literal, which the limits of the params can be compared with.
    fn repeat_apart(&mut self, line: u32, body: &mut dyn FnMut(&mut Self) -> Result<()>) -> Result<()> {
        let (stop, skip) = (self.stop, self.skip);
        let mut left: Vec<(T, Paused)> = Vec::new();
        for _ in 0..UNROLL {
            self.when_active(line, body)?;
            self.skip = skip;
            let leaves = self.terms.or(&[self.stop, self.returned]);
            match self.terms.as_bool(leaves) {
                Some(false) => continue,
                Some(true) => {
                    for (cond, after) in left.into_iter().rev() {
                        self.rejoin(cond, after, line)?;
                    }
                    self.stop = stop;
                    return Ok(());
                }
                None => {}
            }
            left.push((leaves, (self.state.clone(), self.scopes.clone(), self.stop, self.skip, self.returned, self.assumed, self.value.clone())));
            let no = self.terms.bool(false);
            (self.stop, self.returned) = (no, no);
            let on = self.terms.not(leaves);
            let locals = self.me.and_then(|me| self.state.slots.get_mut(me)).map(|slot| &mut slot.locals);
            for v in self.scopes.iter_mut().chain(locals).flat_map(|m| m.values_mut()) {
                if let Val::Int { t, .. } = v {
                    while let Some(("ite", [cond, then, otherwise])) = self.terms.applied(*t) {
                        *t = match *cond {
                            c if c == on => *then,
                            c if c == leaves => *otherwise,
                            _ => break,
                        };
                    }
                }
            }
            self.path.push(on);
            self.sure.push(on);
        }
        refuse(line, ENDLESS)
    }

    /// The turns of a `for` that the limits of the params allow, each only if the range has it.
    fn for_up_to(&mut self, var: &str, (ty, lo, hi, inclusive): (Ty, T, T, bool), line: u32, body: &mut dyn FnMut(&mut Self) -> Result<()>) -> Result<()> {
        let from = self.terms.as_bv(lo).unwrap_or(0);
        let to = self.most(hi).filter(|to| to.saturating_sub(from) < UNROLL as u64);
        let Some(to) = to else { return refuse(line, ENDLESS) };
        let width = self.terms.width(hi);
        let (stop, skip) = (self.stop, self.skip);
        for n in from..=to {
            let n = self.terms.bv(width, n);
            let after = self.terms.cmp("bvule", lo, n);
            let before = self.terms.cmp(if inclusive { "bvule" } else { "bvult" }, n, hi);
            let inside = self.terms.and(&[after, before]);
            let v = self.coerce(Val::Int { signed: false, t: n }, &ty, line)?;
            self.when_active(line, &mut |s| {
                s.branch(inside, line, |s| {
                    s.scopes.push(Vals::from([(var.to_owned(), v.clone())]));
                    let out = body(s);
                    s.scopes.pop();
                    out.map(|()| Val::Unit)
                }, |_| Ok(Val::Unit)).map(|_| ())
            })?;
            self.skip = skip;
        }
        self.stop = stop;
        Ok(())
    }

    /// The most that an unsigned word can be, from the limits of the params in it.
    fn most(&self, t: T) -> Option<u64> {
        if let Some(n) = self.terms.as_bv(t).or_else(|| self.world.limits.get(&t).copied()).or_else(|| self.bounds.get(&t).copied()) {
            return Some(n);
        }
        let (op, args) = self.terms.applied(t)?;
        let ones = |w: u32| if w >= 64 { u64::MAX } else { (1 << w) - 1 };
        match (op, args) {
            ("ite", [_, a, b]) => Some(self.most(*a)?.max(self.most(*b)?)),
            ("bvand", [a, b]) => match (self.most(*a), self.most(*b)) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
            ("bvlshr", [a, b]) if self.terms.as_bv(*b).is_some() => {
                let shift = self.terms.as_bv(*b)?;
                Some(if shift >= 64 { 0 } else { self.most(*a)? >> shift })
            }
            ("bvudiv", [a, b]) if self.terms.as_bv(*b).is_some_and(|b| b > 0) => Some(self.most(*a)? / self.terms.as_bv(*b)?),
            ("bvurem", [_, b]) if self.terms.as_bv(*b).is_some_and(|b| b > 0) => Some(self.terms.as_bv(*b)? - 1),
            ("bvadd", [a, b]) => self.most(*a)?.checked_add(self.most(*b)?).filter(|n| *n <= ones(self.terms.width(t))),
            ("bvmul", [a, b]) => self.most(*a)?.checked_mul(self.most(*b)?).filter(|n| *n <= ones(self.terms.width(t))),
            (op, [a]) if op.starts_with("(_ zero_extend") => self.most(*a),
            (op, [a]) if op.starts_with("(_ extract") && op.ends_with(" 0)") => self.most(*a).filter(|n| *n <= ones(self.terms.width(t))),
            _ => None,
        }
    }

    /// Whether the limits of the params decide `cond`, a comparison of a number with a word.
    fn limited(&self, cond: T) -> Option<bool> {
        match self.terms.applied(cond)? {
            ("not", [c]) => self.limited(*c).map(|b| !b),
            (op @ ("bvult" | "bvule"), [a, b]) => {
                let or_equal = op == "bvule";
                let under = |x: u64, y: u64| x < y || or_equal && x == y;
                match (self.terms.as_bv(*a), self.terms.as_bv(*b)) {
                    (Some(n), _) => (!under(n, self.most(*b)?)).then_some(false),
                    (_, Some(n)) => under(self.most(*a)?, n).then_some(true),
                    _ => None,
                }
            }
            ("=", [a, b]) => {
                let (n, word) = if let Some(n) = self.terms.as_bv(*a) { (n, *b) } else { (self.terms.as_bv(*b)?, *a) };
                (n > self.most(word)?).then_some(false)
            }
            _ => None,
        }
    }

    pub(super) fn block(&mut self, b: &Block, ty: Option<&Ty>) -> Result<Val> {
        self.scopes.push(Vals::new());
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
            let profiled = profile::on().then(|| {
                profile::enter();
                self.terms.len()
            });
            let done = self.when_active(line, &mut |s| s.unsigned(|s| match item {
                Item::Let { name, ty, value, .. } => {
                    let ty = ty.as_ref().map(|t| s.resolve_ty(&parse_ty(&render(t))));
                    let v = match (value, &ty) {
                        (Some(e), Some(ty)) => s.typed(e, ty)?,
                        (Some(e), None) => s.expr(e)?,
                        (None, Some(ty)) => s.fresh(ty, name),
                        // A value the model names now and fills where its branches say: nothing
                        // reads it before the first assignment, and what an assignment gives is
                        // what the branches of the model then hold.
                        (None, None) => Val::Opaque(format!("the value `{name}` takes before its first assignment")),
                    };
                    s.scopes.last_mut().unwrap().insert(name.clone(), v);
                    Ok(())
                }
                Item::Unpack { pattern, ty, value, line } => s.unpack(pattern, ty.as_deref(), value, *line),
                Item::Expr(e) => s.expr(e).map(|_| ()),
            }));
            if let Some(before) = profiled {
                profile::leave(line, self.terms.len() - before);
            }
            done?;
        }
        let Some(value) = &b.value else {
            let left = self.terms.or(&[self.stop, self.skip, self.returned]);
            return Ok(if self.terms.as_bool(left) == Some(true) { Val::Never } else { Val::Unit });
        };
        let left = self.terms.or(&[self.stop, self.skip, self.returned]);
        let active = self.terms.not(left);
        self.branch(active, value.line, |s| s.maybe_typed(value, ty), |_| Ok(Val::Never))
    }

    /// `let PATTERN: TYPE = VALUE;` in the innermost scope.
    fn unpack(&mut self, pattern: &Pattern, ty: Option<&[Token]>, value: &Expr, line: u32) -> Result<()> {
        let v = match ty {
            Some(ty) => self.typed(value, &self.resolve_ty(&parse_ty(&render(ty))))?,
            None => self.expr(value)?,
        };
        let mut bound = Vals::new();
        self.fits(pattern, &v, &mut bound, line)?;
        match self.scopes.last_mut() {
            Some(scope) => scope.extend(bound),
            None => return refuse(line, "a `let` with a pattern here"),
        }
        Ok(())
    }

    fn current_module(&self) -> Option<&str> {
        self.modules.last().and_then(|m| m.as_deref())
    }

    fn resolve_candidates(&self, name: &str) -> Vec<String> {
        let mut out = Vec::new();
        if let Some(rest) = name.strip_prefix("crate::") {
            out.push(rest.to_owned());
            return out;
        }
        if let Some(rest) = name.strip_prefix("self::") {
            if let Some(m) = self.current_module() {
                out.push(format!("{m}::{rest}"));
            }
            out.push(rest.to_owned());
            return out;
        }
        if name.starts_with("super::") {
            let mut rest = name;
            let mut cur: Option<&str> = self.current_module();
            while let Some(next) = rest.strip_prefix("super::") {
                rest = next;
                cur = cur.and_then(|m| m.rsplit_once("::").map(|(parent, _)| parent));
            }
            if let Some(m) = cur {
                out.push(format!("{m}::{rest}"));
            }
            out.push(rest.to_owned());
            return out;
        }
        if let Some(m) = self.current_module() {
            out.push(format!("{m}::{name}"));
        }
        out.push(name.to_owned());
        out
    }

    fn resolve_ty(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Struct(s) => {
                for cand in self.resolve_candidates(s) {
                    if self.world.structs.contains_key(&cand) || self.world.enums.contains_key(&cand) {
                        return Ty::Struct(cand);
                    }
                }
                Ty::Struct(s.clone())
            }
            Ty::Array(elem, len) => Ty::Array(Box::new(self.resolve_ty(elem)), len.clone()),
            Ty::Option(inner) => Ty::Option(Box::new(self.resolve_ty(inner))),
            Ty::Result(good, bad) => Ty::Result(Box::new(self.resolve_ty(good)), Box::new(self.resolve_ty(bad))),
            Ty::Tuple(parts) => Ty::Tuple(parts.iter().map(|t| self.resolve_ty(t)).collect()),
            Ty::Set(key) => Ty::Set(Box::new(self.resolve_ty(key))),
            _ => ty.clone(),
        }
    }

    fn is_known_ty(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Unit | Ty::Bool | Ty::Int(..) | Ty::MathInt | Ty::Pid => true,
            Ty::Struct(s) => self.world.structs.contains_key(s) || self.world.enums.contains_key(s),
            Ty::Array(elem, _) | Ty::Slice(elem) => self.is_known_ty(elem),
            Ty::Option(inner) => self.is_known_ty(inner),
            Ty::Result(good, bad) => self.is_known_ty(good) && self.is_known_ty(bad),
            Ty::Tuple(parts) => parts.iter().all(|t| self.is_known_ty(t)),
            Ty::Set(key) => self.is_known_ty(key),
            Ty::Unknown(_) => false,
        }
    }

    fn lookup_function(&self, name: &str) -> Option<&'w Function> {
        let world = self.world;
        for cand in self.resolve_candidates(name) {
            if let Some(f) = world.functions.get(&cand) {
                crate::slice::record_call(&cand);
                return Some(f);
            }
            if let Some((ty, method)) = cand.rsplit_once("::") {
                let canon = world.canonical(ty);
                if canon != ty {
                    let key = format!("{canon}::{method}");
                    if let Some(f) = world.functions.get(&key) {
                        crate::slice::record_call(&key);
                        return Some(f);
                    }
                }
            }
        }
        None
    }

    fn lookup_method_fn(&self, ty_name: &str, method: &str) -> Option<&'w Function> {
        let world = self.world;
        if let Some(f) = world.functions.get(&format!("{ty_name}::{method}")) {
            return Some(f);
        }
        let canon = world.canonical(ty_name);
        if canon != ty_name {
            if let Some(f) = world.functions.get(&format!("{canon}::{method}")) {
                return Some(f);
            }
        }
        None
    }

    pub fn init_monitor(&mut self, struct_name: &str, mon: &MonitorDef, line: u32) -> Result<Val> {
        let mut fields = Vals::new();
        let state = self.enumerated(&mon.state_enum, mon.start, Vec::new(), line)?;
        fields.insert("state".to_owned(), state);
        for (name, ty, init) in &mon.vars {
            let mut v = self.typed_tokens(init, ty, line)?;
            if let Val::Set { name: set_name, .. } = &mut v {
                set_name.clone_from(name);
            }
            fields.insert(name.clone(), v);
        }
        Ok(Val::Struct(struct_name.to_owned(), fields))
    }

    fn val_ty(&self, val: &Val) -> Option<Ty> {
        match val {
            Val::Unit => Some(Ty::Unit),
            Val::Bool(_) => Some(Ty::Bool),
            Val::MathInt(_) => Some(Ty::MathInt),
            Val::Int { signed, t } => Some(Ty::Int(self.terms.width(*t), *signed)),
            Val::Struct(name, _) | Val::Enum { name, .. } => Some(Ty::Struct(name.clone())),
            Val::Pid { .. } => Some(Ty::Pid),
            Val::Option { inner, .. } => Some(Ty::Option(Box::new(self.val_ty(inner)?))),
            Val::Tuple(parts) => Some(Ty::Tuple(parts.iter().map(|v| self.val_ty(v)).collect::<Option<Vec<_>>>()?)),
            Val::Array(parts) => Some(Ty::Array(Box::new(self.val_ty(parts.first()?)?), parts.len().to_string())),
            Val::Slice { elem, .. } => Some(Ty::Slice(Box::new(elem.clone()))),
            Val::Words { elem, len, .. } => Some(Ty::Array(Box::new(elem.clone()), self.terms.as_bv(*len)?.to_string())),
            Val::Set { key, .. } => Some(Ty::Set(Box::new(key.clone()))),
            _ => None,
        }
    }

    fn val_matches_ty(&self, val: &Val, ty: &Ty) -> bool {
        match (val, ty) {
            (Val::Unit, Ty::Unit) => true,
            (Val::Bool(_), Ty::Bool) => true,
            (Val::MathInt(_), Ty::MathInt) => true,
            (Val::Int { signed, t }, Ty::Int(w, s)) => *signed == *s && self.terms.width(*t) == *w,
            (Val::Lit(n, need), Ty::Int(w, s)) => literal_fits(*n, *need, *w, *s) && need.holds(*w, *s),
            (Val::Lits(all, need), Ty::Int(w, s)) => all.iter().all(|(_, n)| literal_fits(*n, *need, *w, *s)) && need.holds(*w, *s),
            (Val::Struct(name, _), Ty::Struct(expected)) | (Val::Enum { name, .. }, Ty::Struct(expected)) => {
                self.world.same_type(name, expected)
            }
            (Val::Pid { .. }, Ty::Pid) => true,
            (Val::Option { inner, .. }, Ty::Option(ety)) => matches!(&**inner, Val::Never) || self.val_matches_ty(inner, ety),
            (Val::Tuple(parts), Ty::Tuple(tys)) => {
                parts.len() == tys.len() && parts.iter().zip(tys).all(|(v, t)| self.val_matches_ty(v, t))
            }
            (Val::Array(parts), Ty::Array(elem, _)) => parts.first().is_none_or(|p| self.val_matches_ty(p, elem)),
            (Val::Slice { elem, .. }, Ty::Slice(expected)) | (Val::Words { elem, .. }, Ty::Array(expected, _)) => elem == &**expected,
            (Val::Set { key, .. }, Ty::Set(expected)) => key == &**expected,
            _ => false,
        }
    }

    fn dispatch_monitor(
        &mut self,
        tag: T,
        states: &[crate::ast::MonitorState],
        k: usize,
        event_val: &Val,
        line: u32,
    ) -> Result<Val> {
        if k >= states.len() {
            return Ok(Val::Unit);
        }
        let state = &states[k];
        let num = self.terms.bv(8, k as u64);
        let here = self.terms.eq(tag, num);
        self.branch(
            here,
            line,
            |s| {
                let mut arms = Vec::with_capacity(state.handlers.len() + 1);
                for h in &state.handlers {
                    let hline = h.pattern.first().map_or(line, |t| t.line);
                    let mut parser = super::syntax::Parser::new(&h.pattern, hline);
                    let pattern = parser.message_pattern()?;
                    let guard = h.guard.as_ref().map(|g| expression(g, hline)).transpose()?;
                    let body = super::syntax::statements(&h.body, hline)?;
                    arms.push((pattern, guard, Expr { line: hline, kind: Box::new(ExprKind::Block(body)) }));
                }
                arms.push((
                    Pattern::Any,
                    None,
                    Expr { line, kind: Box::new(ExprKind::Block(Block { stmts: Vec::new(), value: None })) },
                ));
                s.arms(event_val, &arms, Some(&Ty::Unit), line)
            },
            |s| s.dispatch_monitor(tag, states, k + 1, event_val, line),
        )
    }

    fn observe_monitor(
        &mut self,
        base: &Expr,
        struct_name: String,
        mut fields: Vals,
        mon: &'w MonitorDef,
        arg: &Expr,
        line: u32,
    ) -> Result<Val> {
        let event_val = self.unsigned(|s| s.used(arg))?;
        if matches!(event_val, Val::Never) {
            return Ok(Val::Unit);
        }
        if let Val::Opaque(what) = event_val {
            return refuse(line, what);
        }
        if !self.val_matches_ty(&event_val, &mon.observes) {
            return Ok(Val::Unit);
        }
        let event_val = self.coerce(event_val, &mon.observes, line)?;
        let Some(Val::Enum { tag, .. }) = fields.get("state").cloned() else {
            return refuse(line, "the monitor's state");
        };
        let mut scope = Vals::new();
        for (var_name, _, _) in &mon.vars {
            if let Some(v) = fields.get(var_name) {
                scope.insert(var_name.clone(), v.clone());
            }
        }
        let no = self.terms.bool(false);
        scope.insert("__goto".to_owned(), Val::Option { some: no, inner: Box::new(Val::Never) });
        let scopes = std::mem::replace(&mut self.scopes, vec![scope]);
        let flags = (
            std::mem::replace(&mut self.stop, no),
            std::mem::replace(&mut self.skip, no),
            std::mem::replace(&mut self.returned, no),
            std::mem::replace(&mut self.value, Val::Never),
            self.positive.take(),
        );
        self.in_function += 1;
        self.modules.push(None);
        self.results.push(Ty::Unit);
        self.borrowed.push(BTreeSet::new());
        let ran = self.dispatch_monitor(tag, &mon.states, 0, &event_val, line);
        self.borrowed.pop();
        self.results.pop();
        self.modules.pop();
        self.in_function -= 1;
        let inner = std::mem::replace(&mut self.scopes, scopes);
        let _ = std::mem::replace(&mut self.value, flags.3);
        (self.stop, self.skip, self.returned, self.positive) = (flags.0, flags.1, flags.2, flags.4);
        ran?;
        for (var_name, _, _) in &mon.vars {
            if let Some(v) = inner[0].get(var_name) {
                fields.insert(var_name.clone(), v.clone());
            }
        }
        if let Some(Val::Option { some, inner: next_state }) = inner[0].get("__goto").cloned() {
            let old_state = fields["state"].clone();
            let merged_state = self.merge(some, *next_state, old_state, line)?;
            fields.insert("state".to_owned(), merged_state);
        }
        self.assign(base, Val::Struct(struct_name, fields))?;
        Ok(Val::Unit)
    }

    fn invoke(
        &mut self,
        f: &'w Function,
        receiver: Option<(&Expr, Val)>,
        args: &[Expr],
        call_desc: &str,
        line: u32,
    ) -> Result<Val> {
        let expected_args = f.params.len().checked_sub(usize::from(receiver.is_some()));
        if self.in_function >= 16 || expected_args != Some(args.len()) {
            return refuse(line, call_desc.to_owned());
        }
        let places = receiver.iter().map(|(base, _)| *base).chain(args);
        for (k, place) in places.enumerate().filter(|(k, _)| f.params[*k].1) {
            let first = usize::from(receiver.is_some());
            let others: Vec<&Expr> = args.iter().enumerate().filter(|(n, _)| n + first != k).map(|(_, a)| a).collect();
            self.steady(place, &others, line)?;
        }
        let mut scope = Vals::new();
        let (recv_base, rest_params) = if let Some((base, recv_val)) = receiver {
            let (param, _, ty) = &f.params[0];
            if refers(&recv_val) {
                return refuse(line, ESCAPES);
            }
            let recv_val = self.coerce(recv_val, ty, line)?;
            scope.insert(param.clone(), recv_val);
            (Some(base), &f.params[1..])
        } else {
            (None, &f.params[..])
        };
        for ((param, _, ty), arg) in rest_params.iter().zip(args) {
            let read = if let ExprKind::Unary(MUTABLY, place) = &*arg.kind { place } else { arg };
            let v = self.unsigned(|s| {
                s.direct = matches!(&*read.kind, ExprKind::Name(_));
                s.typed(read, ty)
            })?;
            if refers(&v) {
                return refuse(line, ESCAPES);
            }
            scope.insert(param.clone(), v);
        }
        let callee_name = call_desc
            .strip_prefix("the call `")
            .and_then(|s| s.strip_suffix("(..)`"))
            .unwrap_or(call_desc);
        // Check callee preconditions (`#[requires]`) at every executable call site.
        if !f.contract.requires.is_empty() && !self.stated {
            for req in &f.contract.requires {
                let holds = self.eval_clause_bool(&req.expr, scope.clone(), req.line)?;
                let fails = self.terms.not(holds);
                let mut all = self.path.clone();
                if self.terms.as_bool(self.assumed) != Some(true) {
                    all.push(self.assumed);
                }
                all.push(fails);
                let when = self.terms.and(&all);
                self.call_obligations.push(CallObligation {
                    candidate: None,
                    kind: "precondition",
                    when,
                    line,
                    detail: format!("violates `#[requires]` of `{callee_name}` (line {}) at call site line {line}", req.line),
                    extra_leaves: Vec::new(),
                });
                self.site(fails, line, Kind::Panic);
            }
        }
        // Self-recursive call while verifying a function's own contract: check `#[decreases]` and
        // apply the function's own `#[ensures]` inductively (including `&mut` parameters).
        if let Some(active) = self.active_contract.clone().filter(|ac| ac.name == callee_name) {
            if f.contract.decreases.is_empty() {
                return refuse(line, format!("recursive call to `{callee_name}` without `#[decreases(...)]`"));
            }
            for (clause, (entry_val, _)) in f.contract.decreases.iter().zip(&active.entry_measures) {
                let call_val = self.eval_clause_val(&clause.expr, scope.clone(), clause.line)?;
                let dec_ok = self.decreases_ok(&call_val, entry_val, line)?;
                let fails = self.terms.not(dec_ok);
                let mut all = self.path.clone();
                if self.terms.as_bool(self.assumed) != Some(true) {
                    all.push(self.assumed);
                }
                all.push(fails);
                let when = self.terms.and(&all);
                self.call_obligations.push(CallObligation {
                    candidate: None,
                    kind: "decreases",
                    when,
                    line,
                    detail: format!("recursive call to `{callee_name}` at line {line} does not strictly decrease `#[decreases]` measure (line {})", clause.line),
                    extra_leaves: Vec::new(),
                });
                self.site(fails, line, Kind::Panic);
            }
            let entry_scope = scope.clone();
            let mut exit_scope = scope;
            for (param, by_ref, ty) in &f.params {
                if *by_ref {
                    let fresh_v = self.fresh(ty, &format!("__rec_{callee_name}_{param}"));
                    exit_scope.insert(param.clone(), fresh_v);
                }
            }
            let ret = self.fresh(&f.result, &format!("__rec_{callee_name}"));
            let mut here_parts = self.path.clone();
            if self.terms.as_bool(self.assumed) != Some(true) {
                here_parts.push(self.assumed);
            }
            let here = self.terms.and(&here_parts);
            let prev_old = self.old_scope.replace(entry_scope);
            for ens in &f.contract.ensures {
                let mut ens_scope = exit_scope.clone();
                ens_scope.insert(ens.ret.clone(), ret.clone());
                let holds = self.eval_clause_bool(&ens.expr, ens_scope, ens.line)?;
                let assumed = self.terms.implies(here, holds);
                self.facts.push(assumed);
            }
            self.old_scope = prev_old;
            if let Some(base) = recv_base {
                let (param, by_ref, _) = &f.params[0];
                if *by_ref {
                    let v = exit_scope[param].clone();
                    self.assign(base, v)?;
                }
            }
            for ((param, by_ref, _), arg) in rest_params.iter().zip(args) {
                if *by_ref {
                    let v = exit_scope[param].clone();
                    self.assign(arg, v)?;
                }
            }
            return Ok(ret);
        }
        // Sound modular summary: if `callee`'s contract was proved and has `#[ensures]` clauses,
        // havoc any `&mut` parameters to fresh symbolic values, assume the proved postconditions
        // relating `old(param)` to post-call `param` and return value, and assign back to caller places.
        if f.proved_summary && !f.contract.ensures.is_empty() && !self.stated {
            let entry_scope = scope.clone();
            let mut exit_scope = scope;
            for (param, by_ref, ty) in &f.params {
                if *by_ref {
                    let fresh_v = self.fresh(ty, &format!("__contract_{callee_name}_{param}"));
                    exit_scope.insert(param.clone(), fresh_v);
                }
            }
            let ret = self.fresh(&f.result, &format!("__contract_{callee_name}"));
            let mut here_parts = self.path.clone();
            if self.terms.as_bool(self.assumed) != Some(true) {
                here_parts.push(self.assumed);
            }
            let here = self.terms.and(&here_parts);
            let prev_old = self.old_scope.replace(entry_scope);
            for ens in &f.contract.ensures {
                let mut ens_scope = exit_scope.clone();
                ens_scope.insert(ens.ret.clone(), ret.clone());
                let holds = self.eval_clause_bool(&ens.expr, ens_scope, ens.line)?;
                let assumed = self.terms.implies(here, holds);
                self.facts.push(assumed);
            }
            self.old_scope = prev_old;
            if let Some(base) = recv_base {
                let (param, by_ref, _) = &f.params[0];
                if *by_ref {
                    let v = exit_scope[param].clone();
                    self.assign(base, v)?;
                }
            }
            for ((param, by_ref, _), arg) in rest_params.iter().zip(args) {
                if *by_ref {
                    let v = exit_scope[param].clone();
                    self.assign(arg, v)?;
                }
            }
            return Ok(ret);
        }
        let body = known_statements(&f.body, line)?;
        let no = self.terms.bool(false);
        let yes = self.terms.bool(true);
        let scopes = std::mem::replace(&mut self.scopes, vec![scope]);
        let flags = (
            std::mem::replace(&mut self.stop, no),
            std::mem::replace(&mut self.skip, no),
            std::mem::replace(&mut self.returned, no),
            std::mem::replace(&mut self.assumed, yes),
            std::mem::replace(&mut self.value, Val::Never),
            self.positive.take(),
        );
        self.in_function += 1;
        self.modules.push(f.module.clone());
        self.results.push(f.result.clone());
        self.borrowed.push(f.params.iter().filter(|(_, by_ref, _)| *by_ref).map(|(param, ..)| param.clone()).collect());
        let before_call = self.terms.len();
        let tail = self.block(&body, Some(&f.result));
        self.borrowed.pop();
        self.results.pop();
        self.modules.pop();
        self.in_function -= 1;
        let inner = std::mem::replace(&mut self.scopes, scopes);
        let inner_assumed = self.assumed;
        let (returned, value) = (self.returned, std::mem::replace(&mut self.value, flags.4));
        (self.stop, self.skip, self.returned, self.positive) = (flags.0, flags.1, flags.2, flags.5);
        self.assumed = self.terms.and(&[flags.3, inner_assumed]);
        let tail = tail?;
        // A body whose type is not `()` cannot fall off its end: Rust requires that its last
        // statement diverges, so a unit tail is unreachable. Merging it with the returned value
        // used to collapse the call to `()`, and `() == ()` then proved any equality of two calls.
        let tail = if matches!(tail, Val::Unit) && !matches!(f.result, Ty::Unit) { Val::Never } else { tail };
        if let Some(base) = recv_base {
            let (param, by_ref, _) = &f.params[0];
            if *by_ref {
                let v = inner[0][param].clone();
                self.assign(base, v)?;
            }
        }
        for ((param, by_ref, _), arg) in rest_params.iter().zip(args) {
            if *by_ref {
                let v = inner[0][param].clone();
                self.assign(arg, v)?;
            }
        }
        let out = self.merge(returned, value, tail, line)?;
        if refers(&out) {
            return refuse(line, ESCAPES);
        }
        let coerced = self.coerce(out, &f.result, line)?;
        if !callee_name.starts_with("spec_") {
            self.note_subterm(|| format!("call `{callee_name}`"), line, before_call);
        }
        Ok(coerced)
    }

    fn note_subterm(&mut self, label: impl FnOnce() -> String, line: u32, before: usize) {
        let delta = self.terms.len().saturating_sub(before);
        if delta > self.largest_subterm.as_ref().map_or(0, |x| x.2) {
            self.largest_subterm = Some((label(), line, delta));
        }
    }

    /// Returns `(base, count)` in `pid` numbering for process group `set`.
    pub(crate) fn proc_base_and_count(&mut self, set: usize) -> (T, T) {
        let mut base = self.terms.bv(64, 0);
        for (idx, p) in self.world.procs.iter().enumerate() {
            let count = self.terms.bin("bvsub", p.hi, p.lo);
            if idx == set {
                return (base, count);
            }
            base = self.terms.bin("bvadd", base, count);
        }
        (base, self.terms.bv(64, 0))
    }

    /// Returns the `pid` of the currently executing slot, if any.
    pub(crate) fn current_actor_pid(&mut self) -> Option<T> {
        let me = self.me?;
        let slot = self.state.slots.get(me)?;
        let set = slot.set;
        let idx = slot.index;
        let lo = self.world.procs.get(set)?.lo;
        let (base, _) = self.proc_base_and_count(set);
        let off = self.terms.bin("bvsub", idx, lo);
        Some(self.terms.bin("bvadd", base, off))
    }

    fn call(&mut self, name: &str, args: &[Expr], line: u32) -> Result<Val> {
        if name == "__dg_holder" {
            return self.holder(args, line);
        }
        if args.len() == 1 && (name.ends_with("::from_le_bytes") || name.ends_with("::from_be_bytes")) {
            let be = name.ends_with("::from_be_bytes");
            let ty_name = if be {
                name.trim_end_matches("::from_be_bytes")
            } else {
                name.trim_end_matches("::from_le_bytes")
            };
            if let Ty::Int(w, signed) = parse_ty(ty_name) {
                if matches!(w, 16 | 32 | 64) {
                    let nbytes = (w / 8) as usize;
                    let got = self.expr(&args[0])?;
                    if let Val::Array(elems) = got {
                        if elems.len() == nbytes {
                            let mut acc = self.terms.bv(w, 0);
                            for (k, elem) in elems.into_iter().enumerate() {
                                let byte = match elem {
                                    Val::Int { t, .. } => self.terms.resize(t, w, false),
                                    Val::Lit(n, _) => self.terms.bv(w, (n as u64) & 0xff),
                                    _ => return refuse(line, format!("the call `{name}(..)`")),
                                };
                                let shift = if be { w - 8 - 8 * (k as u32) } else { 8 * (k as u32) };
                                let shifted = if shift == 0 {
                                    byte
                                } else {
                                    let s = self.terms.bv(w, u64::from(shift));
                                    self.terms.bin("bvshl", byte, s)
                                };
                                acc = self.terms.bin("bvor", acc, shifted);
                            }
                            return Ok(Val::Int { signed, t: acc });
                        }
                    }
                }
            }
        }
        if args.len() == 1 && name.ends_with("::from") {
            // `u64::from(u8)` and its width-widening family, which rustc reads as the cast that
            // keeps every value: the same number, told in the type that asked.
            let to = parse_ty(name.trim_end_matches("::from"));
            match to {
                Ty::MathInt => {
                    let v = self.expr(&args[0])?;
                    return Ok(Val::MathInt(self.math_int_of(v, line)?));
                }
                Ty::Int(..) => {
                    let got = self.expr(&args[0])?;
                    let v = self.number(got, line)?;
                    match (v, &to) {
                        (v @ (Val::Lit(..) | Val::Lits(..)), Ty::Int(..)) => return self.coerce(v, &to, line),
                        (Val::Int { signed, t }, Ty::Int(w, s)) => {
                            return Ok(Val::Int { signed: *s, t: self.terms.resize(t, *w, signed) });
                        }
                        _ => return refuse(line, format!("the call `{name}(..)`")),
                    }
                }
                _ => {}
            }
        }
        if let Some((ty, k)) = self.variant(name) {
            let world = self.world;
            let fields = &world.enums[&ty][k].1;
            if fields.len() != args.len() {
                return refuse(line, format!("the call `{name}(..)`"));
            }
            let values = args.iter().zip(fields).map(|(e, (_, ty))| self.typed(e, ty)).collect::<Result<_>>()?;
            return self.enumerated(&ty, k, values, line);
        }
        match (name, args) {
            ("old", [e]) if self.stated => {
                let Some(old_scope) = self.old_scope.clone() else {
                    return refuse(line, "`old(..)` is only allowed inside `#[ensures(..)]` or a loop `#[invariant(..)]`");
                };
                let prev_scopes = std::mem::replace(&mut self.scopes, vec![old_scope]);
                let prev_old = self.old_scope.take();
                self.borrowed.push(BTreeSet::new());
                let res = self.used(e);
                self.borrowed.pop();
                self.old_scope = prev_old;
                self.scopes = prev_scopes;
                return res;
            }
            ("Some", [e]) => {
                let inner = Box::new(self.expr(e)?);
                return Ok(Val::Option { some: self.terms.bool(true), inner });
            }
            ("Int::zero" | "danger_rt::Int::zero", []) => {
                return Ok(Val::MathInt(self.terms.int(0)));
            }
            ("Int::new" | "danger_rt::Int::new" | "Int::from" | "danger_rt::Int::from", [e]) => {
                let v = self.expr(e)?;
                return Ok(Val::MathInt(self.math_int_of(v, line)?));
            }
            ("danger_rt::quiet", []) => {
                let t = self.terms.fresh("quiet", super::term::BOOL);
                self.choices.push(t);
                self.quiet.push(t);
                return Ok(Val::Bool(t));
            }
            (call, _) if call.starts_with("pid::") => {
                let rest = &call["pid::".len()..];
                if let Some(pname) = rest.strip_prefix("base_") {
                    if args.is_empty() {
                        if let Some(set) = self.world.procs.iter().position(|p| p.name == pname) {
                            let (base, _) = self.proc_base_and_count(set);
                            return Ok(Val::Int { signed: false, t: base });
                        }
                    }
                } else if let Some(pname) = rest.strip_prefix("count_") {
                    if args.is_empty() {
                        if let Some(set) = self.world.procs.iter().position(|p| p.name == pname) {
                            let (_, count) = self.proc_base_and_count(set);
                            return Ok(Val::Int { signed: false, t: count });
                        }
                    }
                } else if let Some(set) = self.world.procs.iter().position(|p| p.name == rest) {
                    let (base, _) = self.proc_base_and_count(set);
                    match args {
                        [] => return Ok(Val::Int { signed: false, t: base }),
                        [idx_expr] => {
                            let idx = self.typed(idx_expr, &Ty::Int(64, false))?;
                            let idx = self.int(idx, 64, line)?;
                            let lo = self.world.procs[set].lo;
                            let off = self.terms.bin("bvsub", idx, lo);
                            return Ok(Val::Int { signed: false, t: self.terms.bin("bvadd", base, off) });
                        }
                        _ => {}
                    }
                }
            }
            ("__dg_choose", [e]) => {
                let range = self.expr(e)?;
                return self.choose(range, None, line);
            }
            _ => {}
        }
        if let Some(f) = self.lookup_function(name) {
            return self.invoke(f, None, args, &format!("the call `{name}(..)`"), line);
        }
        if let Some((ty_param, method)) = name.rsplit_once("::") {
            if let Some(trait_name) = self.type_params.get(ty_param).cloned() {
                let world = self.world;
                if let Some(f) = world.trait_methods.get(&(trait_name.clone(), method.to_owned())) {
                    return self.invoke(f, None, args, &format!("the call `{trait_name}::{method}(..)`"), line);
                }
                return refuse(line, format!("trait `{trait_name}` has no verified contract summary for `{method}`"));
            }
            let clean_ty = ty_param
                .strip_prefix("crate::")
                .or_else(|| ty_param.strip_prefix("self::"))
                .unwrap_or(ty_param);
            let world = self.world;
            if let Some(f) = world.impl_methods.get(&(clean_ty.to_owned(), method.to_owned())) {
                if f.params.first().is_none_or(|(p, ..)| p != "self") {
                    return self.invoke(f, None, args, &format!("the call `{name}(..)`"), line);
                }
            }
        }
        if args.is_empty() {
            if let Some(ty_name) = name.strip_suffix("::default") {
                let ty = self.resolve_ty(&parse_ty(ty_name));
                if let Ty::Struct(s) = &ty {
                    if let Some(f) = self.lookup_method_fn(s, "default") {
                        return self.invoke(f, None, &[], &format!("the call `{name}(..)`"), line);
                    }
                    let world = self.world;
                    if let Some(mon) = world.monitors.get(s) {
                        return self.init_monitor(s, mon, line);
                    }
                }
                if self.is_known_ty(&ty) {
                    let v = self.zero(&ty, "");
                    if !matches!(v, Val::Opaque(_)) {
                        return Ok(v);
                    }
                }
            }
        }
        if let Some((explicit, with_cap)) = is_vec_ctor(name) {
            if with_cap {
                let [cap] = args else {
                    return refuse(line, format!("the call `{name}(..)`"));
                };
                let cap = self.typed(cap, &Ty::Int(64, false))?;
                let cap = self.int(cap, 64, line)?;
                self.holds_many(cap, explicit.as_ref().unwrap_or(&Ty::Unknown(String::new())), line)?;
            } else if !args.is_empty() {
                return refuse(line, format!("the call `{name}(..)`"));
            }
            let elem = explicit.unwrap_or_else(|| Ty::Unknown(String::new()));
            return self.empty_slice(&elem, line);
        }
        match (name, args.iter().map(|a| &*a.kind).collect::<Vec<_>>().as_slice()) {
            ("locked", [ExprKind::Name(lock)]) => self.is_locked(lock, None, line),
            ("locked", [ExprKind::Index(array, at)]) => match &*array.kind {
                ExprKind::Name(lock) => self.is_locked(lock, Some(at), line),
                _ => refuse(line, "`locked(..)` of something other than a lock"),
            },
            ("total", [ExprKind::Name(word)]) => self.total(word, line),
            _ => refuse(line, format!("the call `{name}(..)`")),
        }
    }

    /// Evaluates a function body in `scope` and returns `(return_val, exit_param_scope, assumed)`.
    /// Used by `formal::control::contracts` to verify per-function contracts.
    pub(super) fn eval_fn_body(
        &mut self,
        f: &Function,
        scope: Vals,
        line: u32,
    ) -> Result<(Val, Vals, T)> {
        let body = known_statements(&f.body, line)?;
        let no = self.terms.bool(false);
        let yes = self.terms.bool(true);
        let entry_scope = scope.clone();
        let scopes = std::mem::replace(&mut self.scopes, vec![scope]);
        let prev_old = self.old_scope.replace(entry_scope);
        let flags = (
            std::mem::replace(&mut self.stop, no),
            std::mem::replace(&mut self.skip, no),
            std::mem::replace(&mut self.returned, no),
            std::mem::replace(&mut self.assumed, yes),
            std::mem::replace(&mut self.value, Val::Never),
            self.positive.take(),
        );
        self.in_function += 1;
        self.results.push(f.result.clone());
        self.borrowed.push(f.params.iter().filter(|(_, by_ref, _)| *by_ref).map(|(param, ..)| param.clone()).collect());
        let tail = self.block(&body, Some(&f.result));
        self.borrowed.pop();
        self.results.pop();
        self.in_function -= 1;
        self.old_scope = prev_old;
        let inner = std::mem::replace(&mut self.scopes, scopes);
        let final_assumed = std::mem::replace(&mut self.assumed, flags.3);
        let (returned, value) = (self.returned, std::mem::replace(&mut self.value, flags.4));
        (self.stop, self.skip, self.returned, self.positive) = (flags.0, flags.1, flags.2, flags.5);
        let tail = tail?;
        let tail = if matches!(tail, Val::Unit) && !matches!(f.result, Ty::Unit) { Val::Never } else { tail };
        let out = self.merge(returned, value, tail, line)?;
        if refers(&out) {
            return refuse(line, ESCAPES);
        }
        let coerced = self.coerce(out, &f.result, line)?;
        let exit_scope = inner.into_iter().next().unwrap_or_default();
        Ok((coerced, exit_scope, final_assumed))
    }

    /// Evaluates a contract clause expression as a value in `scope`.
    pub(super) fn eval_clause_val(&mut self, tokens: &[Token], scope: Vals, line: u32) -> Result<Val> {
        let scopes = std::mem::replace(&mut self.scopes, vec![scope]);
        let stated = std::mem::replace(&mut self.stated, true);
        self.borrowed.push(BTreeSet::new());
        let res = self.tokens(tokens, line);
        self.borrowed.pop();
        self.stated = stated;
        self.scopes = scopes;
        res
    }

    /// Evaluates a contract predicate (`#[requires]` / `#[ensures]`) as a boolean term in `scope`.
    pub(super) fn eval_clause_bool(&mut self, tokens: &[Token], scope: Vals, line: u32) -> Result<T> {
        let v = self.eval_clause_val(tokens, scope, line)?;
        self.truth(v, line)
    }

    /// Returns a boolean term asserting that `call_val` strictly decreases relative to `entry_val`
    /// and remains non-negative (for well-founded termination).
    fn decreases_ok(&mut self, call_val: &Val, entry_val: &Val, line: u32) -> Result<T> {
        match (call_val, entry_val) {
            (Val::Int { signed: s1, t: t1 }, Val::Int { signed: s2, t: t2 }) if s1 == s2 && self.terms.width(*t1) == self.terms.width(*t2) => {
                let w = self.terms.width(*t1);
                if *s1 {
                    let zero = self.terms.bv(w, 0);
                    let non_neg = self.terms.cmp("bvsge", *t1, zero);
                    let lt = self.terms.cmp("bvslt", *t1, *t2);
                    Ok(self.terms.and(&[non_neg, lt]))
                } else {
                    Ok(self.terms.cmp("bvult", *t1, *t2))
                }
            }
            _ => refuse(line, "`#[decreases(...)]` expects an integer expression"),
        }
    }

    /// Evaluates a loop `#[invariant]` or `#[decreases]` expression in the current scopes.
    fn eval_loop_expr(&mut self, expr: &Expr) -> Result<Val> {
        let stated = std::mem::replace(&mut self.stated, true);
        self.borrowed.push(BTreeSet::new());
        let res = self.used(expr);
        self.borrowed.pop();
        self.stated = stated;
        res
    }

    /// Havocs a value to a fresh symbolic value of the same shape/type.
    fn havoc_val(&mut self, v: &Val, name: &str, line: u32) -> Result<Val> {
        match v {
            Val::Unit => Ok(Val::Unit),
            Val::Bool(_) => Ok(Val::Bool(self.terms.fresh(name, BOOL))),
            Val::Int { signed, t } => {
                let w = self.terms.width(*t);
                Ok(Val::Int { signed: *signed, t: self.terms.fresh(name, Sort::Scalar(Scalar::Bv(w))) })
            }
            Val::Array(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for (i, p) in parts.iter().enumerate() {
                    out.push(self.havoc_val(p, &format!("{name}[{i}]"), line)?);
                }
                Ok(Val::Array(out))
            }
            Val::Slice { elem, len, .. } => match scalar_of(elem) {
                Some(sort) => Ok(Val::Slice {
                    elem: elem.clone(),
                    len: *len,
                    words: self.terms.fresh(name, Sort::Array(sort)),
                }),
                None => refuse(line, format!("cannot havoc slice `{name}`")),
            },
            Val::Words { elem, len, .. } => match scalar_of(elem) {
                Some(sort) => Ok(Val::Words {
                    elem: elem.clone(),
                    len: *len,
                    words: self.terms.fresh(name, Sort::Array(sort)),
                }),
                None => refuse(line, format!("cannot havoc array `{name}`")),
            },
            Val::Tuple(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for (i, p) in parts.iter().enumerate() {
                    out.push(self.havoc_val(p, &format!("{name}.{i}"), line)?);
                }
                Ok(Val::Tuple(out))
            }
            Val::Struct(s, fields) => {
                let mut out = Vals::new();
                for (k, fv) in fields {
                    out.insert(k.clone(), self.havoc_val(fv, &format!("{name}.{k}"), line)?);
                }
                Ok(Val::Struct(s.clone(), out))
            }
            Val::Option { inner, .. } => Ok(Val::Option {
                some: self.terms.fresh(&format!("{name}.is_some"), BOOL),
                inner: Box::new(self.havoc_val(inner, &format!("{name}.Some"), line)?),
            }),
            Val::Result { good, bad, .. } => Ok(Val::Result {
                ok: self.terms.fresh(&format!("{name}.is_ok"), BOOL),
                good: Box::new(self.havoc_val(good, &format!("{name}.Ok"), line)?),
                bad: Box::new(self.havoc_val(bad, &format!("{name}.Err"), line)?),
            }),
            Val::Lit(..) | Val::Lits(..) => refuse(line, UNWRITTEN),
            _ => refuse(line, format!("cannot havoc loop-modified variable `{name}`")),
        }
    }

    /// Inductively verifies a `while` or `loop` annotated with `#[invariant(...)]` (and optional
    /// `#[decreases(...)]`):
    /// 1. Entry: `active => inv(state_before_loop)`
    /// 2. Preservation & body safety: havoc modified locals, assume `inv && cond`, run body once,
    ///    assert `!overflow && !panic && inv(state_after_body)` (and `0 <= dec_after < dec_before`)
    /// 3. Exit: havoc modified locals, assume `inv && !cond` (or break state for `loop`), and
    ///    continue checking the rest of the function.
    fn verify_loop(&mut self, cond: Option<&Expr>, body: &Block, next: Option<&Expr>, spec: &LoopSpec, line: u32) -> Result<()> {
        let mut modified = BTreeSet::new();
        if let Some(c) = cond {
            modified_vars_expr(c, &mut modified);
        }
        modified_vars_block(body, &mut modified);
        if let Some(next) = next {
            modified_vars_expr(next, &mut modified);
        }

        let left = self.terms.or(&[self.stop, self.skip, self.returned]);
        let not_left = self.terms.not(left);
        let mut active_parts = self.path.clone();
        if self.terms.as_bool(self.assumed) != Some(true) {
            active_parts.push(self.assumed);
        }
        active_parts.push(not_left);
        let entry_active = self.terms.and(&active_parts);

        // 1. Entry: check each `#[invariant]` on entry to the loop.
        let mut entry_leaves = Vec::new();
        for scope in self.scopes.iter().skip(1) {
            for (k, v) in scope {
                entry_leaves.push((k.clone(), v.clone()));
            }
        }
        for inv in &spec.invariants {
            let v = self.eval_loop_expr(&inv.expr)?;
            let holds = self.truth(v, inv.line)?;
            let fails = self.terms.not(holds);
            let when = self.terms.and(&[entry_active, fails]);
            self.call_obligations.push(CallObligation {
                candidate: spec.inferred.then(|| (line, inv.text.clone())),
                kind: "invariant",
                when,
                line: inv.line,
                detail: format!("loop invariant `{}` fails on loop entry (line {})", inv.text, inv.line),
                extra_leaves: entry_leaves.clone(),
            });
            self.site(fails, inv.line, Kind::Panic);
        }

        // 2. Preservation & Body Safety: save outer state, havoc modified locals, assume `inv && cond`,
        //    execute body once, and check `inv` preservation + `#[decreases]`.
        let saved_scopes = self.scopes.clone();
        let saved_stop = self.stop;
        let saved_skip = self.skip;
        let saved_returned = self.returned;
        let saved_assumed = self.assumed;
        let saved_value = self.value.clone();
        let saved_path_len = self.path.len();
        let saved_sure_len = self.sure.len();

        let mut havoc_leaves = Vec::new();
        for scope_idx in 0..self.scopes.len() {
            let names: Vec<String> = self.scopes[scope_idx].keys().filter(|k| modified.contains(*k)).cloned().collect();
            for name in names {
                let cur = self.scopes[scope_idx][&name].clone();
                let fresh = self.havoc_val(&cur, &format!("__loop_{name}"), line)?;
                let label = if scope_idx == 0 { format!("loop({name})") } else { name.clone() };
                havoc_leaves.push((label, fresh.clone()));
                self.scopes[scope_idx].insert(name, fresh);
            }
        }
        // Include unmodified locals from inner scopes in counterexample leaves for clarity.
        for scope in self.scopes.iter().skip(1) {
            for (name, val) in scope {
                if !modified.contains(name) {
                    havoc_leaves.push((name.clone(), val.clone()));
                }
            }
        }

        let mut inv_before_terms = Vec::with_capacity(spec.invariants.len());
        for inv in &spec.invariants {
            let v = self.eval_loop_expr(&inv.expr)?;
            inv_before_terms.push(self.truth(v, inv.line)?);
        }
        let inv_before = self.terms.and(&inv_before_terms);

        self.path.push(inv_before);
        self.sure.push(inv_before);
        let cond_t = match cond {
            Some(c) => {
                let v = self.expr(c)?;
                self.truth(v, c.line)?
            }
            None => self.terms.bool(true),
        };
        self.path.push(cond_t);
        self.sure.push(cond_t);

        let mut dec_befores = Vec::with_capacity(spec.decreases.len());
        for dec in &spec.decreases {
            let v = self.eval_loop_expr(&dec.expr)?;
            dec_befores.push(v);
        }

        let no = self.terms.bool(false);
        let yes = self.terms.bool(true);
        self.stop = no;
        self.skip = no;
        self.returned = no;
        self.assumed = yes;

        self.block(body, None)?;
        // A `continue` ends the turn, and what follows a turn comes after it all the same.
        self.skip = no;
        if let Some(next) = next {
            self.when_active(line, &mut |s| s.expr(next).map(|_| ()))?;
        }
        // Return and break leave the loop. Only a back edge (including continue)
        // owes preservation and progress. Keep the value paired with this iteration's
        // scopes so a mutable output and its return value cannot come from different exits.
        let body_returned = self.returned;
        let body_value = self.value.clone();
        let body_exit = self.terms.or(&[self.stop, body_returned]);
        let body_assumed = self.assumed;
        let continues = self.terms.not(body_exit);
        self.path.push(continues);
        self.sure.push(continues);

        for inv in &spec.invariants {
            let v = self.eval_loop_expr(&inv.expr)?;
            let holds = self.truth(v, inv.line)?;
            let fails = self.terms.not(holds);
            let when = self.terms.and(&[entry_active, inv_before, cond_t, body_assumed, continues, fails]);
            self.call_obligations.push(CallObligation {
                candidate: spec.inferred.then(|| (line, inv.text.clone())),
                kind: "invariant",
                when,
                line: inv.line,
                detail: format!("loop invariant `{}` is not preserved by loop body (line {})", inv.text, inv.line),
                extra_leaves: havoc_leaves.clone(),
            });
            let step_fails = self.terms.and(&[continues, fails]);
            self.site(step_fails, inv.line, Kind::Panic);
        }

        for (dec, dec_before) in spec.decreases.iter().zip(&dec_befores) {
            let dec_after = self.eval_loop_expr(&dec.expr)?;
            let ok = self.decreases_ok(&dec_after, dec_before, dec.line)?;
            let fails = self.terms.not(ok);
            let when = self.terms.and(&[entry_active, inv_before, cond_t, body_assumed, continues, fails]);
            self.call_obligations.push(CallObligation {
                candidate: None,
                kind: "decreases",
                when,
                line: dec.line,
                detail: format!("loop `#[decreases({})]` measure does not strictly decrease (line {})", dec.text, dec.line),
                extra_leaves: havoc_leaves.clone(),
            });
            let step_fails = self.terms.and(&[continues, fails]);
            self.site(step_fails, dec.line, Kind::Panic);
        }

        let body_scopes = std::mem::replace(&mut self.scopes, saved_scopes);
        self.stop = saved_stop;
        self.skip = saved_skip;
        self.returned = saved_returned;
        self.assumed = saved_assumed;
        self.value = saved_value;
        self.path.truncate(saved_path_len);
        self.sure.truncate(saved_sure_len);

        // A while guard can fail at an arbitrary invariant state, including on
        // entry. This must stay possible even if every body execution returns.
        let from_body = if let Some(c) = cond {
            for scope_idx in 0..self.scopes.len() {
                let names: Vec<String> = self.scopes[scope_idx].keys().filter(|k| modified.contains(*k)).cloned().collect();
                for name in names {
                    let cur = self.scopes[scope_idx][&name].clone();
                    let fresh = self.havoc_val(&cur, &format!("__exit_{name}"), line)?;
                    self.scopes[scope_idx].insert(name, fresh);
                }
            }
            let mut inv_exit_terms = Vec::with_capacity(spec.invariants.len());
            for inv in &spec.invariants {
                let v = self.eval_loop_expr(&inv.expr)?;
                inv_exit_terms.push(self.truth(v, inv.line)?);
            }
            let inv_exit = self.terms.and(&inv_exit_terms);
            let sites_before = self.sites.len();
            let cond_exit_v = self.expr(c)?;
            let cond_exit = self.truth(cond_exit_v, c.line)?;
            self.sites.truncate(sites_before);
            let not_cond_exit = self.terms.not(cond_exit);
            let normal = self.terms.and(&[inv_exit, not_cond_exit]);
            self.assumed = self.terms.and(&[saved_assumed, normal]);
            if self.terms.as_bool(body_exit) == Some(false) {
                return Ok(());
            }
            self.terms.fresh("__loop_body_exit", BOOL)
        } else {
            yes
        };

        // A body exit must have entered the loop and reached the break or return.
        // Consume the break here. Propagate the return to the function boundary.
        let exited = self.terms.and(&[saved_assumed, inv_before, cond_t, body_exit, body_assumed]);
        let paused = (self.state.clone(), body_scopes, saved_stop, saved_skip, body_returned, exited, body_value);
        self.rejoin(from_body, paused, line)?;
        Ok(())
    }

    fn verify_for_loop(&mut self, var: &str, range: Val, body: &Block, spec: &LoopSpec, line: u32) -> Result<()> {
        let Val::Range(lo, hi, inclusive) = range else {
            return refuse(line, "a `for` over something other than a range");
        };
        let (ty, lo_t, hi_t) = self.range(*lo, *hi, line)?;
        let Ty::Int(_, signed) = ty else { unreachable!() };
        let hi_name = "__for_hi".to_owned();
        let lo_val = Val::Int { signed, t: lo_t };
        let hi_val = Val::Int { signed, t: hi_t };
        let mk = |k: ExprKind| Expr { line, kind: Box::new(k) };
        let cond_op = if inclusive { "<=" } else { "<" };
        let cond_expr = mk(ExprKind::Binary(
            cond_op.to_owned(),
            mk(ExprKind::Name(var.to_owned())),
            mk(ExprKind::Name(hi_name.clone())),
        ));
        let next = mk(ExprKind::Assign("+".to_owned(), mk(ExprKind::Name(var.to_owned())), mk(ExprKind::Int(1, None))));
        self.scopes.push(Vals::from([(var.to_owned(), lo_val), (hi_name, hi_val)]));
        let res = self.verify_loop(Some(&cond_expr), body, Some(&next), spec, line);
        self.scopes.pop();
        res
    }

    fn eval_vec_macro(&mut self, body: &[Token], expected_elem: Option<&Ty>, line: u32) -> Result<Val> {
        if body.is_empty() {
            return self.empty_slice(expected_elem.unwrap_or(&Ty::Unknown(String::new())), line);
        }
        let infer_scalar_ty = |s: &Self, v: &Val| match v {
            Val::Int { signed, t } => Some(Ty::Int(s.terms.width(*t), *signed)),
            Val::Bool(_) => Some(Ty::Bool),
            Val::Lit(..) => Some(Ty::Int(32, true)),
            _ => None,
        };
        let semi = split_top(body, ";");
        if semi.len() == 2 && !semi[0].is_empty() && !semi[1].is_empty() {
            let item_expr = expression(&semi[0], line)?;
            let count_expr = expression(&semi[1], line)?;
            let item = match expected_elem {
                Some(elem) => self.typed(&item_expr, elem)?,
                None => self.expr(&item_expr)?,
            };
            let elem_ty = match expected_elem {
                Some(elem) => self.resolve_ty(elem),
                None => match infer_scalar_ty(self, &item) {
                    Some(ty) => ty,
                    None => return refuse(line, "a `Vec` of compound values"),
                },
            };
            if !matches!(elem_ty, Ty::Int(..) | Ty::Bool) {
                return refuse(line, "a `Vec` of compound values");
            }
            let item = self.coerce(item, &elem_ty, line)?;
            let w = self.word(item, line)?;
            let count = self.typed(&count_expr, &Ty::Int(64, false))?;
            let len = self.int(count, 64, line)?;
            self.holds_many(len, &elem_ty, line)?;
            return Ok(Val::Slice { elem: elem_ty, len, words: self.terms.constant_array(w) });
        }
        if semi.len() > 2 {
            return refuse(line, "the macro `vec!`");
        }
        let mut parts = split_top(body, ",");
        if parts.last().is_some_and(Vec::is_empty) {
            parts.pop();
        }
        if parts.iter().any(Vec::is_empty) {
            return refuse(line, "the macro `vec!`");
        }
        let mut vals = Vec::with_capacity(parts.len());
        for part in &parts {
            let expr = expression(part, line)?;
            let val = match expected_elem {
                Some(elem) => self.typed(&expr, elem)?,
                None => self.expr(&expr)?,
            };
            vals.push(val);
        }
        let elem_ty = match expected_elem {
            Some(elem) => self.resolve_ty(elem),
            None => {
                let first_typed = vals.iter().find(|v| !matches!(v, Val::Lit(..)));
                match first_typed.or(vals.first()) {
                    Some(v) => match infer_scalar_ty(self, v) {
                        Some(ty) => ty,
                        None => return refuse(line, "a `Vec` of compound values"),
                    },
                    None => Ty::Unknown(String::new()),
                }
            }
        };
        let default_word = match &elem_ty {
            Ty::Int(w, _) => self.terms.bv(*w, 0),
            Ty::Bool => self.terms.bool(false),
            _ => return refuse(line, "a `Vec` of compound values"),
        };
        let mut words = self.terms.constant_array(default_word);
        for (k, v) in vals.into_iter().enumerate() {
            let coerced = self.coerce(v, &elem_ty, line)?;
            let w = self.word(coerced, line)?;
            let at = self.terms.bv(64, k as u64);
            words = self.terms.store(words, at, w);
        }
        let len = self.terms.bv(64, parts.len() as u64);
        Ok(Val::Slice { elem: elem_ty, len, words })
    }

    /// Asks that `Vec`s of `count` such values may exist: Rust panics past `isize::MAX` bytes.
    fn holds_many(&mut self, count: T, elem: &Ty, line: u32) -> Result<()> {
        let most = match self.resolve_ty(elem) {
            Ty::Bool => i64::MAX as u64,
            Ty::Int(w, _) => i64::MAX as u64 / u64::from(w / 8).max(1),
            Ty::Array(cell, width) => {
                let cell = scalar_of(&cell).map_or(16, |s| if let Scalar::Bv(w) = s { u64::from(w / 8).max(1) } else { 1 });
                i64::MAX as u64 / self.row_width(&width, line)?.saturating_mul(cell).max(1)
            }
            // What it holds is told by a later line: no value is as long as 2 GiB.
            _ => u64::from(u32::MAX),
        };
        let most = self.terms.bv(64, most);
        let more = self.terms.cmp("bvult", most, count);
        self.site(more, line, Kind::Panic);
        Ok(())
    }

    /// Refuses a place that is borrowed before `others` are evaluated or changed and written after, when
    /// they may change a variable of one of its indexes: Rust reads an index once, where it stands.
    fn steady(&mut self, place: &Expr, others: &[&Expr], line: u32) -> Result<()> {
        let mut names = BTreeSet::new();
        visit(place, &mut |e| {
            if let ExprKind::Index(_, at) = &*e.kind {
                visit(at, &mut |e| {
                    if let ExprKind::Name(name) = &*e.kind {
                        names.insert(name.clone());
                    }
                });
            }
        });
        if names.is_empty() {
            return Ok(());
        }
        let plain: BTreeSet<String> = names.iter().filter(|n| matches!(self.lookup(n, line), Ok(Val::Int { .. } | Val::Lit(..) | Val::Bool(_)))).cloned().collect();
        let holds = |e: &Expr, among: &dyn Fn(&String) -> bool| {
            let mut found = false;
            visit(e, &mut |e| found |= matches!(&*e.kind, ExprKind::Name(n) if among(n)));
            found
        };
        let mut changed = false;
        for other in others {
            visit(other, &mut |e| {
                changed |= match &*e.kind {
                    ExprKind::Assign(_, to, _) => holds(to, &|n| names.contains(n)),
                    ExprKind::Unary(MUTABLY, to) => holds(to, &|n| names.contains(n)),
                    ExprKind::Method(on, ..) => holds(on, &|n| names.contains(n) && !plain.contains(n)),
                    ExprKind::Macro(..) => true,
                    _ => false,
                };
            });
        }
        if changed {
            return refuse(line, "a change to the index of a borrowed place: give the index a name of its own first");
        }
        Ok(())
    }

    fn empty_slice(&mut self, elem: &Ty, line: u32) -> Result<Val> {
        let resolved = self.resolve_ty(elem);
        let default_word = match &resolved {
            Ty::Int(w, _) => self.terms.bv(*w, 0),
            Ty::Bool => self.terms.bool(false),
            Ty::Unknown(s) if s.is_empty() => self.terms.bv(64, 0),
            Ty::Array(cell, _) => match scalar_of(cell) {
                Some(Scalar::Bv(w)) => self.terms.bv(w, 0),
                _ => return refuse(line, "a `Vec` of rows of compound values"),
            },
            _ => return refuse(line, "a `Vec` of compound values"),
        };
        Ok(Val::Slice {
            elem: resolved,
            len: self.terms.bv(64, 0),
            words: self.terms.constant_array(default_word),
        })
    }

    fn bytes_val(&mut self, bytes: &[u8]) -> Result<Val> {
        if bytes.len() <= 16 {
            Ok(Val::Array(
                bytes
                    .iter()
                    .map(|&b| Val::Int { signed: false, t: self.terms.bv(8, u64::from(b)) })
                    .collect(),
            ))
        } else {
            let zero = self.terms.bv(8, 0);
            let mut words = self.terms.constant_array(zero);
            for (k, &b) in bytes.iter().enumerate() {
                let idx = self.terms.bv(64, k as u64);
                let byte = self.terms.bv(8, u64::from(b));
                words = self.terms.store(words, idx, byte);
            }
            Ok(Val::Words {
                elem: Ty::Int(8, false),
                len: self.terms.bv(64, bytes.len() as u64),
                words,
            })
        }
    }

    /// The value pushed into a `Vec` whose element type no `let` named, with the words that value
    /// gives the empty one; a typed element takes the value as it is.
    fn pushed(&mut self, item: &Expr, elem: &mut Ty, words: T, line: u32) -> Result<(Val, T)> {
        if !matches!(elem, Ty::Unknown(s) if s.is_empty()) {
            let v = self.typed(item, elem)?;
            return Ok((v, words));
        }
        let v = self.expr(item)?;
        match v {
            Val::Int { signed, t } => {
                let w = self.terms.width(t);
                *elem = Ty::Int(w, signed);
                let zero = self.terms.bv(w, 0);
                Ok((Val::Int { signed, t }, self.terms.constant_array(zero)))
            }
            v @ Val::Bool(_) => {
                *elem = Ty::Bool;
                let no = self.terms.bool(false);
                Ok((v, self.terms.constant_array(no)))
            }
            _ => refuse(line, "a `Vec` of compound values"),
        }
    }

    /// The `src` of a slice method, as the slice of `elem` that rustc's coercion gives it: its
    /// length and its words, each at the position the source names. A `Vec` that no `let` gave an
    /// element type takes the one its first source holds, as the first `push` to it does, and its
    /// empty words are retold in that element so a read past what it holds stays in the same sort.
    fn slice_of(&mut self, src: &Expr, elem: &mut Ty, words: T, line: u32) -> Result<(T, T, T)> {
        let val = self.expr(src)?;
        let words = if matches!(elem, Ty::Unknown(s) if s.is_empty()) {
            let of = match &val {
                Val::Slice { elem, .. } | Val::Words { elem, .. } => elem.clone(),
                Val::Array(parts) => match parts.first() {
                    Some(Val::Int { signed, t }) => Ty::Int(self.terms.width(*t), *signed),
                    Some(Val::Bool(_)) => Ty::Bool,
                    _ => return refuse(line, "a `Vec` of compound values"),
                },
                _ => return refuse(line, "mismatched slice type"),
            };
            *elem = of;
            let zero = match &*elem {
                Ty::Int(w, _) => self.terms.bv(*w, 0),
                Ty::Bool => self.terms.bool(false),
                _ => return refuse(line, "a `Vec` of compound values"),
            };
            self.terms.constant_array(zero)
        } else {
            words
        };
        let src_ty = Ty::Slice(Box::new(elem.clone()));
        let src = self.coerce(val, &src_ty, line)?;
        let Val::Slice { len, words: src_words, .. } = src else {
            return refuse(line, "mismatched slice type");
        };
        Ok((len, src_words, words))
    }

    /// The slice methods that change what the `Vec` holds. Each reads and writes the slice value
    /// as it is: a length of its own beside the words it reads from, so `words[i]` says what the
    /// element `i` is as long as `i` stays below `len`, without a constant anywhere.
    fn mutate_slice(&mut self, base: &Expr, name: &str, args: &[Expr], line: u32) -> Result<Val> {
        let Val::Slice { mut elem, len, words } = self.used(base)? else {
            return refuse(line, format!("the method `{name}`"));
        };
        if matches!(elem, Ty::Array(..)) && name != "push" {
            return refuse(line, format!("the method `{name}` of a `Vec` of rows"));
        }
        match (name, args) {
            ("push", [item]) => {
                if let Ty::Array(_, width) = &elem {
                    // A row append: the row's own words stand where the Vec's length said, and
                    // what the Vec reads past that length is what the row carries from its first.
                    let row = self.typed(item, &elem)?;
                    let Val::Words { words: row_words, .. } = row else {
                        return refuse(line, "a row that is not a whole row");
                    };
                    // The length counts rows, and the words of row `k` start at `k` times the width.
                    let count = self.row_width(width, line)?;
                    let (one, one_row, most) = (self.terms.bv(64, 1), self.terms.bv(64, count), self.terms.bv(64, u64::MAX / count - 1));
                    let added = self.terms.bin("bvadd", len, one);
                    let overflow = self.terms.cmp("bvult", most, len);
                    self.site(overflow, line, Kind::Overflow);
                    let start = self.terms.bin("bvmul", len, one_row);
                    let at = self.terms.bound("row", Sort::Scalar(Scalar::Bv(64)));
                    let kept = self.terms.cmp("bvult", at, start);
                    let behind = self.terms.bin("bvsub", at, start);
                    let stayed = self.terms.select(words, at);
                    let given = self.terms.select(row_words, behind);
                    let both = self.terms.ite(kept, stayed, given);
                    let next_words = self.terms.lambda(at, both);
                    self.assign(base, Val::Slice { elem, len: added, words: next_words })?;
                    return Ok(Val::Unit);
                }
                let (v, words) = self.pushed(item, &mut elem, words, line)?;
                let word = self.word(v, line)?;
                let one = self.terms.bv(64, 1);
                let next_words = self.terms.store(words, len, word);
                let next_len = self.terms.bin("bvadd", len, one);
                let overflow = self.terms.cmp("bvule", next_len, len);
                self.site(overflow, line, Kind::Overflow);
                self.assign(base, Val::Slice { elem, len: next_len, words: next_words })?;
                Ok(Val::Unit)
            }
            ("extend", [src]) if zipped_pair(src).is_some() => {
                // One pair of same-place elements from each of the two slices per place, so the
                // chain that `extend` takes reads what both sources lay at the place the pair
                // names, and the closure decides what the Vec keeps there. The chains this reads
                // are the ones whose pairs are scalar values and whose closure writes nothing.
                let Some((first, second, closure)) = zipped_pair(src) else { unreachable!() };
                let a = self.unsigned(|s| s.used(first))?;
                let b = self.unsigned(|s| s.used(second))?;
                let (a_elem, a_len, a_words) = slice_words(a, line)?;
                let (b_elem, b_len, b_words) = slice_words(b, line)?;
                let fewer_side = self.terms.cmp("bvule", a_len, b_len);
                let added = self.terms.ite(fewer_side, a_len, b_len);
                let next_len = self.terms.bin("bvadd", len, added);
                let overflow = self.terms.cmp("bvule", next_len, len);
                self.site(overflow, line, Kind::Overflow);
                let (pattern, body) = match &*closure.kind {
                    // `closure` is the argument the `.map(..)` took, and the reader takes both
                    // a single-name closure and one whose pattern borrows its pair.
                    ExprKind::Closure(name, body) => (Pattern::Bind(name.clone()), body),
                    ExprKind::Lambda(pattern, body) => (pattern.clone(), body),
                    _ => return refuse(line, "a `.map(..)` without a closure"),
                };
                {
                    let mut changed = BTreeSet::new();
                    what_a_pair_writes(body, &mut changed);
                    if !changed.is_empty() {
                        return refuse(line, "a chain whose closure writes places takes one pair at a time");
                    }
                }
                let at = self.terms.bound("pairs", Sort::Scalar(Scalar::Bv(64)));
                let behind = self.terms.bin("bvsub", at, len);
                let left = self.terms.select(a_words, behind);
                let right = self.terms.select(b_words, behind);
                let pair = match (&a_elem, &b_elem) {
                    (Ty::Int(_, signed_a), Ty::Int(_, signed_b)) => Val::Tuple(vec![
                        Val::Int { signed: *signed_a, t: left },
                        Val::Int { signed: *signed_b, t: right },
                    ]),
                    (Ty::Bool, Ty::Bool) => Val::Tuple(vec![Val::Bool(left), Val::Bool(right)]),
                    _ => return refuse(line, "a chain whose pairs are compound values"),
                };
                let mut scope = Vals::new();
                self.fits(&pattern, &pair, &mut scope, line)?;
                self.scopes.push(scope);
                let made = self.expr(body);
                self.scopes.pop();
                let made = made?;
                let fresh_elem = matches!(&elem, Ty::Unknown(s) if s.is_empty());
                if fresh_elem {
                    elem = match &made {
                        Val::Int { signed, t } => Ty::Int(self.terms.width(*t), *signed),
                        Val::Bool(_) => Ty::Bool,
                        _ => return refuse(line, "a `Vec` of compound values"),
                    };
                }
                let made = self.coerce(made, &elem, line)?;
                let word = self.word(made, line)?;
                let stays = self.terms.cmp("bvult", at, len);
                let ahead = self.terms.select(words, at);
                let joined = self.terms.ite(stays, ahead, word);
                let next_words = self.terms.lambda(at, joined);
                self.assign(base, Val::Slice { elem, len: next_len, words: next_words })?;
                Ok(Val::Unit)
            }
            ("pop", []) => {
                let zero = self.terms.bv(64, 0);
                let one = self.terms.bv(64, 1);
                let nonempty = self.terms.cmp("bvugt", len, zero);
                let prev = self.terms.bin("bvsub", len, one);
                let next_len = self.terms.ite(nonempty, prev, len);
                let t = self.terms.select(words, prev);
                let inner = match &elem {
                    Ty::Int(_, signed) => Val::Int { signed: *signed, t },
                    Ty::Bool => Val::Bool(t),
                    _ => return refuse(line, "a `Vec` of compound values"),
                };
                self.assign(base, Val::Slice { elem, len: next_len, words })?;
                Ok(Val::Option { some: nonempty, inner: Box::new(inner) })
            }
            ("clear", []) => {
                let zero = self.terms.bv(64, 0);
                self.assign(base, Val::Slice { elem, len: zero, words })?;
                Ok(Val::Unit)
            }
            ("resize", [count, fill]) => {
                let count = self.typed(count, &Ty::Int(64, false))?;
                let count = self.int(count, 64, line)?;
                // The fill tells a `Vec` with no element type what it holds, as a push does; such
                // a `Vec` was empty, so its words are the fill.
                let below = matches!(&elem, Ty::Unknown(s) if s.is_empty());
                let (fill, words) = self.pushed(fill, &mut elem, words, line)?;
                let fill = self.word(fill, line)?;
                let words = if below {
                    words
                } else {
                    // What the words keep is what a read below either length saw before; what the
                    // new length reaches past it is the fill, invisible past `len`.
                    let at = self.terms.bound("slice_resized", Sort::Scalar(Scalar::Bv(64)));
                    let keeps = self.terms.cmp("bvult", at, len);
                    let stayed = self.terms.select(words, at);
                    let made = self.terms.ite(keeps, stayed, fill);
                    self.terms.lambda(at, made)
                };
                self.holds_many(count, &elem, line)?;
                self.assign(base, Val::Slice { elem, len: count, words })?;
                Ok(Val::Unit)
            }
            ("truncate", [count]) => {
                let count = self.typed(count, &Ty::Int(64, false))?;
                let count = self.int(count, 64, line)?;
                let less = self.terms.cmp("bvult", count, len);
                let next_len = self.terms.ite(less, count, len);
                self.assign(base, Val::Slice { elem, len: next_len, words })?;
                Ok(Val::Unit)
            }
            ("extend_from_slice", [src]) => {
                let (added_len, added_words, words) = self.slice_of(src, &mut elem, words, line)?;
                let next_len = self.terms.bin("bvadd", len, added_len);
                let overflow = self.terms.cmp("bvule", next_len, len);
                self.site(overflow, line, Kind::Overflow);
                // The added words stand where the source laid them from its own first: what the
                // slice reads at `i` from the length that held on is the source at `i - len`.
                let at = self.terms.bound("slice_extended", Sort::Scalar(Scalar::Bv(64)));
                let keeps = self.terms.cmp("bvult", at, len);
                let behind = self.terms.bin("bvsub", at, len);
                let stayed = self.terms.select(words, at);
                let added = self.terms.select(added_words, behind);
                let grown = self.terms.ite(keeps, stayed, added);
                let next_words = self.terms.lambda(at, grown);
                self.assign(base, Val::Slice { elem, len: next_len, words: next_words })?;
                Ok(Val::Unit)
            }
            ("reserve" | "reserve_exact", [count]) => {
                let count = self.typed(count, &Ty::Int(64, false))?;
                let count = self.int(count, 64, line)?;
                let all = self.terms.bin("bvadd", len, count);
                let wraps = self.terms.cmp("bvult", all, len);
                self.site(wraps, line, Kind::Panic);
                self.holds_many(all, &elem, line)?;
                Ok(Val::Unit)
            }
            ("copy_within", [range, at]) => {
                // A move the Vec does inside its own words: the span the range names lands at the
                // place the count says, reading its source once, so places the span covers keep or
                // take where the words stood when the call began.
                let range_val = self.expr(range)?;
                let Val::Range(lo, hi, inclusive) = range_val else {
                    return refuse(line, "a range that ends a copy within");
                };
                let (lo_t, hi_t) = self.new_span(len, *lo, *hi, inclusive, line)?;
                let at = self.typed(at, &Ty::Int(64, false))?;
                let at = self.int(at, 64, line)?;
                let span = self.terms.bin("bvsub", hi_t, lo_t);
                let at_end = self.terms.bin("bvadd", at, span);
                let inside = self.terms.cmp("bvule", at_end, len);
                let onward = self.terms.cmp("bvule", at, at_end);
                let inside = self.terms.and(&[onward, inside]);
                self.require(inside, line);
                let placed = self.terms.bound("placed", Sort::Scalar(Scalar::Bv(64)));
                let here = self.terms.bin("bvsub", placed, at);
                let source = self.terms.bin("bvadd", here, lo_t);
                let moved = self.terms.select(words, source);
                let kept = self.terms.select(words, placed);
                let from = self.terms.cmp("bvule", at, placed);
                let until = self.terms.cmp("bvult", placed, at_end);
                let in_the_span = self.terms.and(&[from, until]);
                let both = self.terms.ite(in_the_span, moved, kept);
                let next_words = self.terms.lambda(placed, both);
                self.assign(base, Val::Slice { elem, len, words: next_words })?;
                Ok(Val::Unit)
            }
            ("set_len", [count]) => {
                // The length the model says its Vec holds; where rustc reads it as an unsafe
                // unchecked set, the reader takes the count for the length it reads from now on.
                let count = self.typed(count, &Ty::Int(64, false))?;
                let count = self.int(count, 64, line)?;
                self.assign(base, Val::Slice { elem, len: count, words })?;
                Ok(Val::Unit)
            }
            ("copy_from_slice", [src]) => {
                let (src_len, src_words, _) = self.slice_of(src, &mut elem, words, line)?;
                let same = self.terms.eq(len, src_len);
                self.require(same, line);
                self.assign(base, Val::Slice { elem, len, words: src_words })?;
                Ok(Val::Unit)
            }
            _ => refuse(line, format!("the method `{name}`")),
        }
    }

    fn method(&mut self, base: &Expr, name: &str, args: &[Expr], line: u32) -> Result<Val> {
        if let (ExprKind::Name(of), "into_iter") = (&*base.kind, name) {
            if self.refers(of) || self.alias(of).is_some() {
                return refuse(line, format!("`{of}.into_iter()`, which hands out references into `{of}`"));
            }
        }
        let mut on = self.unsigned(|s| s.used(base))?;
        if matches!((&on, name, args), (Val::Option { .. }, "take", []) | (Val::Set { .. } | Val::Seq(_), "insert", [_])) {
            self.steady(base, &args.iter().collect::<Vec<_>>(), line)?;
            return self.mutate(base, name, args, line);
        }
        if matches!((&on, name, args), (Val::Slice { .. }, "push", [_]))
            || matches!(
                (&on, name),
                (Val::Slice { .. }, "pop" | "clear" | "resize" | "truncate" | "extend_from_slice" | "extend" | "reserve" | "reserve_exact" | "copy_from_slice" | "copy_within" | "set_len")
            ) {
            self.steady(base, &args.iter().collect::<Vec<_>>(), line)?;
            return self.mutate_slice(base, name, args, line);
        }
        if let (Val::Ptr { .. }, "add" | "offset", [by]) = (&on, name, args) {
            // The pointer stands `by` places further on, where one place is as long as one element.
            let got = self.typed(by, &Ty::Int(64, false))?;
            let by = self.int(got, 64, line)?;
            let Val::Ptr { root, steps, offset, elem } = on else { unreachable!() };
            return Ok(Val::Ptr { root, steps, offset: self.terms.bin("bvadd", offset, by), elem });
        }
        if let (Val::Slice { elem, .. }, "as_ptr" | "as_mut_ptr", []) = (&on, name, args) {
            // A pointer the model makes to what it owns stands where the words start, and reads
            // there until it moves. What `.add(..)` and `*..` say is where and what it reads.
            let (root, steps) = self.place(base)?;
            let zero = self.terms.bv(64, 0);
            return Ok(Val::Ptr { root, steps, offset: zero, elem: elem.clone() });
        }
        if let (Val::Procs(set), Some(label)) = (&on, name.strip_prefix("at_").or_else(|| name.strip_prefix("after_")).or(matches!(name, "started" | "done").then_some(name))) {
            let _ = label;
            let set = *set;
            let mine: Vec<usize> = (0..self.state.slots.len()).filter(|k| self.state.slots[*k].set == set).collect();
            return match mine.as_slice() {
                [one] if self.world.procs[set].domain.is_none() => self.located(*one, name, line),
                _ => refuse(line, format!("`.{name}()` on the whole set `{}`", self.world.procs[set].name)),
            };
        }
        if let "at" | "added" = name {
            return self.stands(&on, name, args, line);
        }
        if let Val::Struct(struct_name, fields) = on {
            let world = self.world;
            if let Some(mon) = world.monitors.get(&struct_name) {
                if name == "hot" && args.is_empty() {
                    let Some(Val::Enum { tag, .. }) = fields.get("state") else {
                        return refuse(line, "the monitor's state");
                    };
                    let parts: Vec<T> = mon
                        .states
                        .iter()
                        .enumerate()
                        .filter(|(_, s)| s.hot)
                        .map(|(k, _)| {
                            let k = self.terms.bv(8, k as u64);
                            self.terms.eq(*tag, k)
                        })
                        .collect();
                    return Ok(Val::Bool(self.terms.or(&parts)));
                }
                if name == "observe" {
                    if let [arg] = args {
                        return self.observe_monitor(base, struct_name, fields, mon, arg, line);
                    }
                }
            }
            if let Some(trait_name) = struct_name.strip_prefix("__trait::") {
                if let Some(f) = world.trait_methods.get(&(trait_name.to_owned(), name.to_owned())) {
                    return self.invoke(
                        f,
                        Some((base, Val::Struct(struct_name.clone(), fields))),
                        args,
                        &format!("the call `{trait_name}::{name}(..)`"),
                        line,
                    );
                }
                return refuse(line, format!("trait `{trait_name}` has no verified contract summary for `{name}`"));
            }
            if let Some(f) = world.impl_methods.get(&(struct_name.clone(), name.to_owned())) {
                if f.params.first().is_some_and(|(p, ..)| p == "self") {
                    return self.invoke(f, Some((base, Val::Struct(struct_name, fields))), args, &format!("the method `{name}`"), line);
                }
            }
            if let Some(f) = self.lookup_method_fn(&struct_name, name) {
                if f.params.first().is_some_and(|(p, ..)| p == "self") {
                    return self.invoke(f, Some((base, Val::Struct(struct_name, fields))), args, &format!("the method `{name}`"), line);
                }
            }
            on = Val::Struct(struct_name, fields);
        } else if let Val::Enum { name: ty_name, tag, cases } = on {
            if let Some(f) = self.lookup_method_fn(&ty_name, name) {
                if f.params.first().is_some_and(|(p, ..)| p == "self") {
                    return self.invoke(f, Some((base, Val::Enum { name: ty_name, tag, cases })), args, &format!("the method `{name}`"), line);
                }
            }
            on = Val::Enum { name: ty_name, tag, cases };
        }
        match (on, name, args) {
            (Val::Opaque(what), ..) => refuse(line, what),
            (Val::Proc(k), ..) => self.located(k, name, line),
            (v, "into_iter" | "iter" | "clone" | "copied" | "to_owned" | "to_vec" | "as_slice" | "as_bytes", []) => Ok(v),
            (Val::Words { len, .. } | Val::Slice { len, .. }, "len", []) => Ok(Val::Int { signed: false, t: len }),
            (Val::Array(parts), "len", []) => Ok(Val::Int { signed: false, t: self.terms.bv(64, parts.len() as u64) }),
            (Val::Words { len, .. } | Val::Slice { len, .. }, "is_empty", []) => {
                let zero = self.terms.bv(64, 0);
                Ok(Val::Bool(self.terms.eq(len, zero)))
            }
            (Val::Array(parts), "is_empty", []) => Ok(Val::Bool(self.terms.bool(parts.is_empty()))),
            (Val::Range(..) | Val::Slice { .. } | Val::Words { .. } | Val::Array(_), "all" | "any", _)
                if matches!(&*base.kind, ExprKind::Name(_) | ExprKind::Field(..) | ExprKind::Index(..)) =>
            {
                refuse(line, format!("`.{name}(..)` of an iterator that has a name, which it moves on: write the iterator there"))
            }
            (domain, "all" | "any", [f]) => self.still_body(f, "the closure of `all` or `any`", |s| match &*f.kind {
                ExprKind::Closure(var, body) if !matches!(domain, Val::Set { .. } | Val::Seq(_) | Val::Array(_)) => {
                    s.quantified(domain, name == "all", var, body, line)
                }
                ExprKind::Closure(var, body) => s.over(domain, name == "all", &Pattern::Bind(var.clone()), body, line),
                ExprKind::Lambda(pattern, body) => s.over(domain, name == "all", pattern, body, line),
                _ => refuse(line, format!("`.{name}(..)` without a closure")),
            }),
            (Val::Result { ok, .. }, "is_ok", []) => Ok(Val::Bool(ok)),
            (Val::Result { ok, .. }, "is_err", []) => Ok(Val::Bool(self.terms.not(ok))),
            (Val::Option { some, .. }, "is_some", []) => Ok(Val::Bool(some)),
            (Val::Option { some, .. }, "is_none", []) => Ok(Val::Bool(self.terms.not(some))),
            (Val::Option { some, inner }, "unwrap_or", [default]) => {
                let fallback = self.expr(default)?;
                self.merge(some, *inner, fallback, line)
            }
            (v @ Val::Int { .. }, "index", []) => Ok(v),
            (Val::Int { t, .. }, "trailing_zeros", []) => {
                let w = self.terms.width(t);
                // The place of the least set bit, as rustc's `trailing_zeros` gives it (`0..=w`,
                // and the width for zero).
                if let Some(v) = self.terms.as_bv(t) {
                    let at = if v == 0 { w } else { v.trailing_zeros() };
                    return Ok(Val::Int { signed: false, t: self.terms.bv(32, at as u64) });
                }
                // The first bit that is set, tried from the lowest, and the width where none is.
                let mut out = self.terms.bv(32, u64::from(w));
                for k in (0..w).rev() {
                    let shift = self.terms.bv(w, u64::from(k));
                    let moved = self.terms.bin("bvlshr", t, shift);
                    let one = self.terms.bv(w, 1);
                    let low = self.terms.bin("bvand", moved, one);
                    let is_set = self.terms.eq(low, one);
                    let here = self.terms.bv(32, u64::from(k));
                    out = self.terms.ite(is_set, here, out);
                }
                Ok(Val::Int { signed: false, t: out })
            }
            (Val::Int { t, .. }, "to_be_bytes" | "to_le_bytes", []) => {
                // The value as its width's worth of bytes, least significant first or most, the
                // way rustc lays them for a u8, u16, u32 or u64 value.
                let w = self.terms.width(t);
                let bytes = w / 8;
                let be = name == "to_be_bytes";
                let mut parts = Vec::new();
                for k in 0..bytes {
                    let at = if be { w - 8 - 8 * k } else { 8 * k };
                    let at = self.terms.bv(w, at as u64);
                    let shifted = self.terms.bin("bvlshr", t, at);
                    let byte = self.terms.resize(shifted, 8, false);
                    parts.push(Val::Int { signed: false, t: byte });
                }
                Ok(Val::Array(parts))
            }
            (Val::Int { signed, t }, "rotate_left" | "rotate_right", [amount]) => {
                // A turn by `r` sets every bit from the side the turn says the other side left.
                // rustc's own shift-by-width says nothing, so the turn goes by `r` mod the width.
                let w = self.terms.width(t);
                let got = self.typed(amount, &Ty::Int(w, false))?;
                let b = self.int(got, w, line)?;
                let wide = self.terms.bv(w, u64::from(w));
                let r = self.terms.bin("bvurem", b, wide);
                let left = name == "rotate_left";
                let far = self.terms.bin("bvsub", wide, r);
                let (front, back) = if left { (r, far) } else { (far, r) };
                let turn = self.terms.bin("bvshl", t, front);
                let rest = self.terms.bin("bvlshr", t, back);
                Ok(Val::Int { signed, t: self.terms.bin("bvor", turn, rest) })
            }
            (Val::Int { signed, t }, "clamp", [lo, hi]) => {
                let w = self.terms.width(t);
                let lo = self.typed(lo, &Ty::Int(w, signed))?;
                let lo = self.int(lo, w, line)?;
                let hi = self.typed(hi, &Ty::Int(w, signed))?;
                let hi = self.int(hi, w, line)?;
                let less = if signed { "bvslt" } else { "bvult" };
                // The order of the edges is checked where rustc panics on it.
                let swapped = self.terms.cmp(less, hi, lo);
                self.site(swapped, line, Kind::Panic);
                let under = self.terms.cmp(less, t, lo);
                let over = self.terms.cmp(less, hi, t);
                let below_hi = self.terms.ite(over, hi, t);
                Ok(Val::Int { signed, t: self.terms.ite(under, lo, below_hi) })
            }
            (Val::Option { .. } | Val::Result { .. }, "expect", [text]) if !matches!(&*text.kind, ExprKind::Text(_) | ExprKind::Name(_)) => {
                refuse(line, "an `expect` whose message is more than a text")
            }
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
                let arg = self.typed(arg, &Ty::Int(w, signed))?;
                if let Some(op) = name.strip_prefix("wrapping_") {
                    let op = match op {
                        "add" => "bvadd",
                        "sub" => "bvsub",
                        "mul" => "bvmul",
                        _ => return refuse(line, format!("the method `{name}`")),
                    };
                    let b = self.int(arg, w, line)?;
                    return Ok(Val::Int { signed, t: self.terms.bin(op, t, b) });
                }
                if let Some(op) = name.strip_prefix("overflowing_") {
                    let (smt_op, arith_op) = match op {
                        "add" => ("bvadd", "+"),
                        "sub" => ("bvsub", "-"),
                        "mul" => ("bvmul", "*"),
                        _ => return refuse(line, format!("the method `{name}`")),
                    };
                    let b = self.int(arg, w, line)?;
                    let low = self.terms.bin(smt_op, t, b);
                    let over = self.overflows(arith_op, signed, t, b, low);
                    return Ok(Val::Tuple(vec![Val::Int { signed, t: low }, Val::Bool(over)]));
                }
                if let Some(op) = name.strip_prefix("checked_") {
                    let (smt_op, arith_op) = match op {
                        "add" => ("bvadd", "+"),
                        "sub" => ("bvsub", "-"),
                        "mul" => ("bvmul", "*"),
                        _ => return refuse(line, format!("the method `{name}`")),
                    };
                    let b = self.int(arg, w, line)?;
                    let low = self.terms.bin(smt_op, t, b);
                    let over = self.overflows(arith_op, signed, t, b, low);
                    let some = self.terms.not(over);
                    return Ok(Val::Option { some, inner: Box::new(Val::Int { signed, t: low }) });
                }
                let b = self.int(arg, w, line)?;
                let lt = if signed { "bvslt" } else { "bvult" };
                let less = self.terms.cmp(lt, t, b);
                match name {
                    "min" => Ok(Val::Int { signed, t: self.terms.ite(less, t, b) }),
                    "max" => Ok(Val::Int { signed, t: self.terms.ite(less, b, t) }),
                    "saturating_mul" if w <= 64 => {
                        let low = self.terms.bin("bvmul", t, b);
                        let over = self.overflows("*", signed, t, b, low);
                        let clamped = if !signed {
                            self.terms.bv(w, if w >= 64 { u64::MAX } else { (1u64 << w) - 1 })
                        } else {
                            let zero = self.terms.bv(w, 0);
                            let a_neg = self.terms.cmp("bvslt", t, zero);
                            let b_neg = self.terms.cmp("bvslt", b, zero);
                            let same_sign = self.terms.eq(a_neg, b_neg);
                            let top = if w >= 64 { i64::MAX as u64 } else { (1u64 << (w - 1)) - 1 };
                            let most = self.terms.bv(w, top);
                            let least = self.terms.bv(w, if w >= 64 { 1u64 << 63 } else { 1u64 << (w - 1) });
                            self.terms.ite(same_sign, most, least)
                        };
                        Ok(Val::Int { signed, t: self.terms.ite(over, clamped, low) })
                    }
                    "saturating_sub" if !signed => {
                        let (zero, gap) = (self.terms.bv(w, 0), self.terms.bin("bvsub", t, b));
                        Ok(Val::Int { signed, t: self.terms.ite(less, zero, gap) })
                    }
                    "saturating_add" if !signed && w <= 64 => {
                        let sum = self.terms.bin("bvadd", t, b);
                        let wrapped = self.terms.cmp("bvult", sum, t);
                        let most = self.terms.bv(w, if w >= 64 { u64::MAX } else { (1u64 << w) - 1 });
                        Ok(Val::Int { signed, t: self.terms.ite(wrapped, most, sum) })
                    }
                    "saturating_add" | "saturating_sub" if w <= 64 => {
                        // Signed: past the top where both signs say up and the result is negative,
                        // past the bottom where both say down and it is not.
                        let adds = name == "saturating_add";
                        let out = self.terms.bin(if adds { "bvadd" } else { "bvsub" }, t, b);
                        let zero = self.terms.bv(w, 0);
                        let negative = |s: &mut Self, x: T| s.terms.cmp("bvslt", x, zero);
                        let (a_neg, b_neg, out_neg) = (negative(self, t), negative(self, b), negative(self, out));
                        let (a_pos, out_pos) = (self.terms.not(a_neg), self.terms.not(out_neg));
                        // For a sum the signs of both must agree; for a difference they must differ.
                        let b_up = if adds { self.terms.not(b_neg) } else { b_neg };
                        let b_down = self.terms.not(b_up);
                        let over = self.terms.and(&[a_pos, b_up, out_neg]);
                        let under = self.terms.and(&[a_neg, b_down, out_pos]);
                        let top = if w >= 64 { i64::MAX as u64 } else { (1u64 << (w - 1)) - 1 };
                        let (most, least) = (self.terms.bv(w, top), self.terms.bv(w, if w >= 64 { 1u64 << 63 } else { 1u64 << (w - 1) }));
                        let low = self.terms.ite(under, least, out);
                        Ok(Val::Int { signed, t: self.terms.ite(over, most, low) })
                    }
                    _ => refuse(line, format!("the method `{name}`")),
                }
            }
            (v @ (Val::Set { .. } | Val::Seq(_) | Val::Range(..)), ..) => self.chained(v, name, args, line),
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
        Ok(Val::Int { signed: of_sign, t: sum })
    }

    /// `p.at("STATEMENT")`, `p.at("STATEMENT", NTH)`, and `p.added(WORD)`, which only facts use.
    fn stands(&mut self, on: &Val, name: &str, args: &[Expr], line: u32) -> Result<Val> {
        let k = match on {
            Val::Proc(k) => *k,
            Val::Procs(set) => {
                let mut mine = (0..self.state.slots.len()).filter(|k| self.state.slots[*k].set == *set);
                match (mine.next(), mine.next()) {
                    (Some(one), None) if !self.world.procs[*set].symbolic => one,
                    _ => return refuse(line, format!("`.{name}(..)` on the whole set `{}`", self.world.procs[*set].name)),
                }
            }
            _ => return refuse(line, format!("`.{name}(..)` on something other than a process")),
        };
        let slot = &self.state.slots[k];
        let shape = &self.world.procs[slot.set];
        let (statement, nth) = match (name, args.iter().map(|a| &*a.kind).collect::<Vec<_>>().as_slice()) {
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
        let (names, numbers): (Vec<&str>, Vec<Option<usize>>) = shape.places.iter().map(|p| (p.statement.as_str(), p.nth)).unzip();
        let at: Vec<u64> = crate::positions::meant(&names, &numbers, statement, nth).into_iter().map(|k| shape.places[k].at).collect();
        if at.is_empty() {
            let known: Vec<String> = shape.places.iter().map(|p| format!("`{}`", p.statement)).collect();
            return refuse(line, format!("the position \"{statement}\", which `{}` does not have. It stops at {}", shape.name, known.join(", ")));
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

    /// `__dg_holder(KIND, "LOCK", AT, "PROC", MEMBER, "EFFECT", EXPLORED)`, which src/parser/holders.rs
    /// writes for `m.held()` (KIND 0), `m.held_by(p)` (1) and `p.in_effect(E)` (2): the processes
    /// that stand where they hold the lock, or where they wait out the effect's ticks. `AT` and
    /// `MEMBER` are `u64::MAX` when no index is named. `EXPLORED` is the explorer's reading of the
    /// same, from its own state, which a proof has no word for.
    fn holder(&mut self, args: &[Expr], line: u32) -> Result<Val> {
        let text = |e: &Expr| match &*e.kind {
            ExprKind::Text(t) => Some(t.clone()),
            _ => None,
        };
        let kind = match args.first().map(|e| &*e.kind) {
            Some(ExprKind::Int(n, _)) => *n,
            _ => return refuse(line, "`__dg_holder` is the compiler's"),
        };
        let (Some(lock), Some(who), Some(effect)) = (args.get(1).and_then(text), args.get(3).and_then(text), args.get(5).and_then(text)) else {
            return refuse(line, "`__dg_holder` is the compiler's");
        };
        let none = |e: &Expr| matches!(&*e.kind, ExprKind::Name(n) if n == "u64::MAX");
        let at = match args.get(2) {
            Some(e) if !none(e) => Some(self.expr(e)?),
            _ => None,
        };
        let member = match args.get(4) {
            Some(e) if !none(e) => Some(self.expr(e)?),
            _ => None,
        };
        let int = |v: &Val| match v {
            Val::Int { t, .. } => Some(*t),
            _ => None,
        };
        let at = match &at {
            Some(v) => match int(v) {
                Some(t) => Some(t),
                None => return refuse(line, "a lock's index that is not an integer"),
            },
            None => None,
        };
        let member = match &member {
            Some(v) => match int(v) {
                Some(t) => Some(t),
                None => return refuse(line, "a process's index that is not an integer"),
            },
            None => None,
        };
        let mut parts = Vec::new();
        for k in 0..self.state.slots.len() {
            let set = self.state.slots[k].set;
            let shape = &self.world.procs[set];
            if kind != 0 && shape.name != who {
                continue;
            }
            if shape.symbolic {
                return refuse(line, format!("who holds a lock or is inside an effect, asked of the set `{}` of symbolic size", shape.name));
            }
            let places: Vec<(u64, Option<String>)> = if kind == 2 {
                shape.inside.get(&effect).map(|at| at.iter().map(|n| (*n, None)).collect()).unwrap_or_default()
            } else {
                shape.holding.get(&lock).cloned().unwrap_or_default()
            };
            let (pc, exists, index) = (self.state.slots[k].pc, self.state.slots[k].exists, self.state.slots[k].index);
            for (n, local) in places {
                let n = self.terms.bv(16, n);
                let mut all = vec![exists, self.terms.eq(pc, n)];
                if let (Some(at), Some(local)) = (at, &local) {
                    let Some(Val::Int { t, .. }) = self.state.slots[k].locals.get(local).cloned() else {
                        return refuse(line, format!("the index of `{lock}` that `{}` holds", shape.name));
                    };
                    let (t, a) = (self.terms.resize(t, 64, false), self.terms.resize(at, 64, false));
                    all.push(self.terms.eq(t, a));
                }
                if let Some(m) = member {
                    let (i, m) = (self.terms.resize(index, 64, false), self.terms.resize(m, 64, false));
                    all.push(self.terms.eq(i, m));
                }
                parts.push(self.terms.and(&all));
            }
        }
        Ok(Val::Bool(self.terms.or(&parts)))
    }

    pub fn located(&mut self, k: usize, name: &str, line: u32) -> Result<Val> {
        let slot = &self.state.slots[k];
        let shape = &self.world.procs[slot.set];
        let pc = slot.pc;
        let after = name.strip_prefix("after_");
        let at: Vec<u64> = match name.strip_prefix("at_").or(after) {
            Some(label) => match (after.is_some(), shape.labels.get(label), shape.after.get(label)) {
                (false, Some(at), _) => at.clone(),
                (true, Some(_), Some(at)) => at.clone(),
                _ => return refuse(line, format!("the label `{label}`, which `{}` never reaches", shape.name)),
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
        let Val::Range(lo, hi, inclusive) = domain else { return Ok(None) };
        let (ty, lo, hi) = self.range((**lo).clone(), (**hi).clone(), line)?;
        Ok(Some((ty, lo, hi, *inclusive)))
    }

    /// `forall` and `exists`. Over a symbolic set or range the result must err on the safe side: a
    /// claim may only get stronger and a hypothesis weaker.
    fn quantified(&mut self, domain: Val, all: bool, var: &str, body: &Expr, line: u32) -> Result<Val> {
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
                if !self.stated {
                    return refuse(line, INEXACT);
                }
                self.drawn = true;
                let Some(positive) = self.positive else { return self.settled_by_some(set, as_process, all, var, body, line) };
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
                let v = if as_process { Val::Proc(k) } else { Val::Int { signed: false, t: index } };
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
                parts.push(if all { self.terms.implies(exists, v) } else { self.terms.and(&[exists, v]) });
            }
            self.path.truncate(path);
            self.sure.truncate(sure);
            if symbolic && matches!(self.reading, Reading::Seen) && self.positive.is_some_and(|positive| all != positive) {
                self.unshown = true;
                let every = self.every_shown(set);
                parts.push(if all { every } else { self.terms.not(every) });
            }
            self.hazy += usize::from(symbolic);
            self.depth = before + inner + usize::from(symbolic);
            if self.depth > 2 && !matches!(self.reading, Reading::Assume(_)) {
                return refuse(line, "a claim that relates more than two processes of sets with a symbolic size");
            }
            return Ok(Val::Bool(if all { self.terms.and(&parts) } else { self.terms.or(&parts) }));
        }
        let (ty, mut lo, mut hi, inclusive) = self.bounds(&domain, line)?.unwrap();
        let Ty::Int(mut w, mut signed) = ty else { unreachable!() };
        if let (Some(a), Some(b)) = (self.constant(lo, signed), self.constant(hi, signed)) {
            let b = b + i128::from(inclusive);
            if b - a <= 256 {
                let (path, sure) = (self.path.len(), self.sure.len());
                let untyped = unwritten(&domain);
                let need = span(&domain);
                // Members that must all hold are judged one by one, so none adds to what another relates.
                let (before, apart) = (self.depth, self.positive == Some(all));
                let mut deepest = before;
                for n in a..b {
                    if apart {
                        self.depth = before;
                    }
                    let v = if untyped { Val::Lit(n, need) } else { Val::Int { signed, t: self.terms.bv(w, n as u64) } };
                    let hazy = self.hazy;
                    let v = self.through(all, true, |s| s.applied(var, v, body, None)).and_then(|v| self.truth(v, line));
                    let Ok(v) = v else {
                        self.path.truncate(path);
                        self.sure.truncate(sure);
                        return v.map(Val::Bool);
                    };
                    self.goes_on(all, v, self.hazy == hazy);
                    parts.push(v);
                    deepest = deepest.max(self.depth);
                }
                self.depth = deepest;
                self.path.truncate(path);
                self.sure.truncate(sure);
                return Ok(Val::Bool(if all { self.terms.and(&parts) } else { self.terms.or(&parts) }));
            }
        }
        if unwritten(&domain) && !self.sized(&domain, var, body) {
            let Val::Range(first, last, _) = domain else { unreachable!() };
            let int = Ty::Int(32, true);
            (lo, hi, w, signed) = (self.end(*first, &int, line)?, self.end(*last, &int, line)?, 32, true);
        }
        let Some(positive) = self.positive else { return self.settled((lo, hi, inclusive, signed), all, var, body, line) };
        let skolem = match self.reading {
            Reading::Claim(_) | Reading::Seen => all == positive,
            Reading::Assume(_) => all != positive,
        };
        if !skolem && !self.stated {
            return self.unsigned(|s| s.settled((lo, hi, inclusive, signed), all, var, body, line));
        }
        self.hazy += 1;
        self.drawn = true;
        let at: Vec<T> = if skolem {
            vec![self.skolem(var, Scalar::Bv(w))]
        } else {
            let known = match self.reading.clone() {
                Reading::Assume(known) => {
                    self.used_cells = true;
                    known
                }
                Reading::Claim(known) => {
                    self.sought = true;
                    known
                }
                Reading::Seen => (0..SEEN).map(|n| self.terms.bv(w, n)).collect(),
            };
            let mut at: Vec<T> = known.into_iter().map(|t| self.terms.resize(t, w, false)).collect();
            if matches!(self.reading, Reading::Claim(_)) {
                at.extend(self.likely((lo, hi, inclusive, signed), all, var, body, line)?);
                let mut seen = BTreeSet::new();
                at.retain(|t| seen.insert(*t));
            }
            at
        };
        self.seeking += usize::from(!skolem);
        let (lt, le) = if signed { ("bvslt", "bvsle") } else { ("bvult", "bvule") };
        if !skolem && matches!(self.reading, Reading::Seen) {
            let most = self.terms.bv(w, SEEN);
            let zero = self.terms.bv(w, 0);
            let (low, high) = (self.terms.cmp(le, zero, lo), self.terms.cmp(lt, hi, most));
            let all_tried = self.terms.and(&[low, high]);
            parts.push(if all { all_tried } else { self.terms.not(all_tried) });
        }
        for t in at {
            let above = self.terms.cmp(le, lo, t);
            let below = self.terms.cmp(if inclusive { le } else { lt }, t, hi);
            let inside = self.terms.and(&[above, below]);
            let v = self.through(all, false, |s| s.under(inside, true, |s| s.applied(var, Val::Int { signed, t }, body, None)));
            if v.is_err() {
                self.seeking -= usize::from(!skolem);
            }
            let v = v?;
            let v = self.truth(v, line)?;
            if let (false, Reading::Seen, Some(n)) = (skolem, &self.reading, self.terms.as_bv(t)) {
                let ends = if all { self.terms.not(v) } else { v };
                let here = self.terms.and(&[inside, ends]);
                self.tried.push((var.to_owned(), n, here));
            }
            parts.push(if all { self.terms.implies(inside, v) } else { self.terms.and(&[inside, v]) });
        }
        self.seeking -= usize::from(!skolem);
        Ok(Val::Bool(if all { self.terms.and(&parts) } else { self.terms.or(&parts) }))
    }

    /// Whether each process of `set` has a slot.
    fn every_shown(&mut self, set: usize) -> T {
        let (lo, hi) = (self.world.procs[set].lo, self.world.procs[set].hi);
        let (zero, one) = (self.terms.bv(64, 0), self.terms.bv(64, 1));
        let mut count = zero;
        for exists in self.state.slots.iter().filter(|s| s.set == set).map(|s| s.exists).collect::<Vec<_>>() {
            let more = self.terms.ite(exists, one, zero);
            count = self.terms.bin("bvadd", count, more);
        }
        let size = self.terms.bin("bvsub", hi, lo);
        let (none, all) = (self.terms.cmp("bvule", hi, lo), self.terms.eq(count, size));
        self.terms.or(&[none, all])
    }

    /// The members of a range that may be what a claim asks for: its ends, and those that a comparison
    /// in `body` names. What the body does at any member at all is evaluated on the way.
    fn likely(&mut self, (lo, hi, inclusive, signed): (T, T, bool, bool), all: bool, var: &str, body: &Expr, line: u32) -> Result<Vec<T>> {
        let w = self.terms.width(lo);
        let (lt, le) = if signed { ("bvslt", "bvsle") } else { ("bvult", "bvule") };
        let t = self.terms.fresh(var, Sort::Scalar(Scalar::Bv(w)));
        let (above, below) = (self.terms.cmp(le, lo, t), self.terms.cmp(if inclusive { le } else { lt }, t, hi));
        let inside = self.terms.and(&[above, below]);
        let around = std::mem::replace(&mut self.probing, true);
        self.seeking += 1;
        let v = self.through(all, false, |s| s.under(inside, true, |s| s.applied(var, Val::Int { signed, t }, body, None))).and_then(|v| self.truth(v, line));
        self.seeking -= 1;
        self.probing = around;
        let v = v?;
        let one = self.terms.bv(w, 1);
        let last = if inclusive { hi } else { self.terms.bin("bvsub", hi, one) };
        // Which cell fits is up to the steps. The cells at the ends would only draw guesses to them.
        let cells = self.terms.indexes(&[v]).into_iter().any(|at| self.terms.reads(at, t));
        let mut out = if cells { Vec::new() } else { vec![lo, last] };
        out.extend(self.terms.solutions(v, t));
        out.truncate(NAMED);
        Ok(out)
    }

    /// The outcome of a search through a range that is not literal, where nothing may err. It is either:
    /// if the search ends early, at some member that ends it, and if not, none of the members that the
    /// code around it names does. Both are true of a real run, whichever it is.
    fn settled(&mut self, (lo, hi, inclusive, signed): (T, T, bool, bool), all: bool, var: &str, body: &Expr, line: u32) -> Result<Val> {
        if !self.stated && self.me.is_none() || self.settling >= 2 {
            return refuse(line, INEXACT);
        }
        self.drawn = true;
        let sort = Sort::Scalar(Scalar::Bv(self.terms.width(lo)));
        let mut named = vec![lo, hi];
        let one = self.terms.bv(self.terms.width(hi), 1);
        named.push(self.terms.bin("bvsub", hi, one));
        named.extend(self.named(body, signed, self.terms.width(lo)));
        if let (true, Reading::Claim(known) | Reading::Assume(known)) = (self.stated, self.reading.clone()) {
            if matches!(self.reading, Reading::Assume(_)) {
                self.used_cells = true;
            }
            named.extend(known.into_iter().map(|t| self.terms.resize(t, self.terms.width(lo), false)));
        }
        let mut seen = BTreeSet::new();
        named.retain(|t| seen.insert(*t));
        let at = match self.reading {
            Reading::Claim(_) if self.stated => self.skolem(var, Scalar::Bv(self.terms.width(lo))),
            _ => self.terms.fresh(var, sort),
        };
        let found = self.terms.fresh("found", BOOL);
        let mut ends = |s: &mut Self, t: T| -> Result<(T, T)> {
            let (lt, le) = if signed { ("bvslt", "bvsle") } else { ("bvult", "bvule") };
            let above = s.terms.cmp(le, lo, t);
            let below = s.terms.cmp(if inclusive { le } else { lt }, t, hi);
            let inside = s.terms.and(&[above, below]);
            let v = s.through(all, false, |s| s.under(inside, true, |s| s.applied(var, Val::Int { signed, t }, body, None)))?;
            let v = s.truth(v, line)?;
            Ok((inside, if all { s.terms.not(v) } else { v }))
        };
        self.settle(found, at, &named, sort, &mut ends)?;
        self.hazy += 1;
        Ok(Val::Bool(if all { self.terms.not(found) } else { found }))
    }

    /// Says of `found` that the member `at` ends the search if it is true, and none of `named` if not.
    /// What a run evaluates before the search ends is any member at all, and its sites are kept.
    pub(super) fn settle(&mut self, found: T, at: T, named: &[T], sort: Sort, ends: &mut Ends<'_, 'w>) -> Result<()> {
        let any = self.terms.fresh("member", sort);
        let around = std::mem::replace(&mut self.probing, self.stated);
        self.settling += 1;
        let fails = ends(self, any);
        self.probing = around;
        let kept = (self.sites.len(), self.risks.len(), self.spared.len());
        let out = fails.and_then(|_| {
            let (inside, ends_it) = ends(self, at)?;
            let some = self.terms.and(&[inside, ends_it]);
            let fact = self.terms.implies(found, some);
            self.facts.push(fact);
            let none = self.terms.not(found);
            for t in named {
                let (inside, ends_it) = ends(self, *t)?;
                let passed = self.terms.not(ends_it);
                let fact = self.terms.implies(inside, passed);
                let fact = self.terms.implies(none, fact);
                self.facts.push(fact);
            }
            Ok(())
        });
        self.settling -= 1;
        self.sites.truncate(kept.0);
        self.risks.truncate(kept.1);
        self.spared.truncate(kept.2);
        out
    }

    /// The numbers of `width` bits that `body` names, as members that a search may end at.
    fn named(&mut self, body: &Expr, signed: bool, width: u32) -> Vec<T> {
        let (mut names, mut numbers) = (BTreeSet::new(), BTreeSet::new());
        visit(body, &mut |e| match &*e.kind {
            ExprKind::Name(name) => drop(names.insert(name.clone())),
            ExprKind::Int(n, _) if fits(*n, width, signed) => drop(numbers.insert(*n)),
            _ => {}
        });
        let mut out: Vec<T> = numbers.into_iter().take(NAMED).map(|n| self.terms.bv(width, n as u64)).collect();
        for name in names {
            if let Ok(Val::Int { t, .. }) = self.lookup(&name, 0) {
                if self.terms.width(t) == width {
                    out.push(t);
                }
            }
        }
        out.truncate(NAMED);
        out
    }

    /// The same for the processes of a set whose size is not known. One that no name stands for may
    /// have ended the search.
    fn settled_by_some(&mut self, set: usize, as_process: bool, all: bool, var: &str, body: &Expr, line: u32) -> Result<Val> {
        if self.settling >= 2 {
            return refuse(line, INEXACT);
        }
        let found = self.terms.fresh("found", BOOL);
        let none = self.terms.not(found);
        let before = std::mem::take(&mut self.depth);
        let mut inner = 0;
        self.settling += 1;
        for k in 0..self.state.slots.len() {
            let slot = &self.state.slots[k];
            if slot.set != set {
                continue;
            }
            let (exists, index) = (slot.exists, slot.index);
            let v = if as_process { Val::Proc(k) } else { Val::Int { signed: false, t: index } };
            self.depth = 0;
            let around = std::mem::replace(&mut self.probing, true);
            let v = self.through(all, false, |s| s.under(exists, true, |s| s.applied(var, v, body, None))).and_then(|v| self.truth(v, line));
            self.probing = around;
            inner = inner.max(self.depth);
            let v = match v {
                Ok(v) => v,
                Err(refusal) => {
                    self.settling -= 1;
                    return Err(refusal);
                }
            };
            let passed = if all { v } else { self.terms.not(v) };
            let fact = self.terms.implies(exists, passed);
            let fact = self.terms.implies(none, fact);
            self.facts.push(fact);
        }
        self.settling -= 1;
        self.hazy += 1;
        self.depth = before + inner + 1;
        if self.depth > 2 && !matches!(self.reading, Reading::Assume(_)) {
            return refuse(line, "a claim that relates more than two processes of sets with a symbolic size");
        }
        Ok(Val::Bool(if all { none } else { found }))
    }

    fn end(&mut self, v: Val, ty: &Ty, line: u32) -> Result<T> {
        let Ty::Int(w, _) = *ty else { unreachable!() };
        let v = self.coerce(v, ty, line)?;
        self.int(v, w, line)
    }

    /// Whether what `body` does with `var` gives a range of untyped literals a type of 64 bits: rustc
    /// takes `i32` for one that nothing does, and there a sum overflows sooner.
    fn sized(&mut self, domain: &Val, var: &str, body: &Expr) -> bool {
        let Val::Range(lo, hi, _) = domain else { return true };
        if [lo, hi].iter().any(|end| self.coerce((***end).clone(), &Ty::Int(32, true), 0).is_err()) {
            return true;
        }
        let (state, scopes, positive) = (self.state.clone(), self.scopes.clone(), self.positive);
        let kept = (self.sites.len(), self.risks.len(), self.spared.len(), self.facts.len(), self.skolems.len());
        let (again, flags) = (self.again.clone(), (self.drawn, self.sought, self.seeking, self.partial, self.hazy, self.depth));
        self.positive = positive.or(Some(true));
        let n = Val::Int { signed: true, t: self.terms.fresh(var, Sort::Scalar(Scalar::Bv(32))) };
        let fits = self.applied(var, n, body, None).is_ok();
        (self.state, self.scopes, self.positive, self.again) = (state, scopes, positive, again);
        (self.drawn, self.sought, self.seeking, self.partial, self.hazy, self.depth) = flags;
        self.sites.truncate(kept.0);
        self.risks.truncate(kept.1);
        self.spared.truncate(kept.2);
        self.facts.truncate(kept.3);
        self.skolems.truncate(kept.4);
        !fits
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
    pub fn ghost(&mut self, tokens: &[Token], target: Option<(&str, &Ty)>, line: u32) -> Result<()> {
        let (state, scopes, sites) = (self.state.clone(), self.scopes.clone(), self.sites.len());
        let flags = (self.stop, self.skip, self.returned, self.value.clone(), self.positive, self.depth);
        self.ghost = true;
        let ran = match target {
            Some((_, ty)) => self.typed_tokens(tokens, ty, line).map(Some),
            None => known_statements(tokens, line).and_then(|b| self.block(&b, None)).map(|_| None),
        };
        self.ghost = false;
        match (ran, target) {
            (Ok(Some(v)), Some((name, _))) => self.put_local(name, v),
            (Ok(_), _) => {}
            (Err(refusal), _) => {
                self.state = state;
                self.scopes = scopes;
                (self.stop, self.skip, self.returned, self.value, self.positive, self.depth) = flags;
                self.sites.truncate(sites);
                let yes = self.terms.bool(true);
                self.ghost = true;
                self.site(yes, line, Kind::Panic);
                self.unread(yes, line);
                self.ghost = false;
                let why = format!("aux state that line {} computes with {}", refusal.line, refusal.what);
                let named: Vec<String> = tokens.iter().filter(|t| t.is_ident()).map(|t| t.text.clone()).collect();
                for name in named.iter().map(String::as_str).chain(target.map(|(n, _)| n)) {
                    if self.world.auxes.iter().any(|a| a == name) {
                        self.state.globals.insert(name.to_owned(), Val::Opaque(why.clone()));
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
        let v = if vague(&v) { Val::Opaque(UNWRITTEN.into()) } else { v };
        if let Some(scope) = self.scopes.iter_mut().rev().find(|s| s.contains_key(name)) {
            scope.insert(name.to_owned(), v);
        } else if let Some(me) = self.me {
            self.state.slots[me].locals.insert(name.to_owned(), v);
        }
    }

    /// A statement with no interleaving point. At the outer level a `let` writes a process local.
    /// What it writes may be read in any way later, so a quantifier in it must be exact.
    pub fn structured(&mut self, s: &Stmt, outer: bool, types: &BTreeMap<String, Ty>) -> Result<()> {
        if !profile::on() {
            return self.unsigned(|e| e.statement(s, outer, types));
        }
        let before = self.terms.len();
        profile::enter();
        let out = self.unsigned(|e| e.statement(s, outer, types));
        profile::leave(s.line, self.terms.len() - before);
        out
    }

    fn statement(&mut self, s: &Stmt, outer: bool, types: &BTreeMap<String, Ty>) -> Result<()> {
        let line = s.line;
        match &s.kind {
            StmtKind::Let { name, aux: true, rhs: Rhs::Expr(e), .. } => {
                let ty = types.get(name).cloned().unwrap_or(Ty::Unknown("?".into()));
                self.ghost(e, Some((name, &ty)), line)
            }
            StmtKind::Let { name, ty, rhs, .. } => {
                let ty = ty.as_ref().map(|t| parse_ty(&render(t))).or_else(|| if outer { types.get(name).cloned() } else { None });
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
            StmtKind::Assign { name, op: Op::Choose(range) } => {
                let range = self.tokens(range, line)?;
                let ty = match self.lookup(name, line)? {
                    Val::Int { signed, t } => Some(Ty::Int(self.terms.width(t), signed)),
                    _ => None,
                };
                let v = self.choose(range, ty.as_ref(), line)?;
                self.set_local(name, v, line)
            }
            StmtKind::Aux(tokens) => {
                let (before, recomputed) = self.world.sets.stripped(tokens);
                self.ghost(before, None, line)?;
                for expr in recomputed {
                    self.check_derived(&expr, line);
                }
                Ok(())
            }
            StmtKind::If { cond, then, otherwise } => {
                let cond = self.tokens(cond, line)?;
                let cond = self.truth(cond, line)?;
                self.branch(
                    cond,
                    line,
                    |s| s.sequence(then, types).map(|()| Val::Unit),
                    |s| s.sequence(otherwise.as_deref().unwrap_or(&[]), types).map(|()| Val::Unit),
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
            StmtKind::Match { scrutinee, arms, .. } => {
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
                if let Some((name, ty)) = tokens.first().filter(|t| t.text.starts_with(crate::unpack::WHOLE)).and_then(|t| types.get_key_value(&t.text)) {
                    let empty = self.zero(ty, name);
                    return self.set_local(name, empty, line);
                }
                let b = known_statements(tokens, line)?;
                if let ([Item::Unpack { pattern, ty, value, .. }], None) = (b.stmts.as_slice(), &b.value) {
                    return self.unpack(pattern, ty.as_deref(), value, line);
                }
                if let ([Item::Let { name, ty, value: Some(value), .. }], None) = (b.stmts.as_slice(), &b.value) {
                    let v = match ty {
                        Some(ty) => self.typed(value, &self.resolve_ty(&parse_ty(&render(ty))))?,
                        None => self.expr(value)?,
                    };
                    if let Some(scope) = self.scopes.last_mut() {
                        scope.insert(name.clone(), v);
                        return Ok(());
                    }
                    return self.set_local(name, v, line);
                }
                self.block(&b, None).map(|_| ())
            }
            StmtKind::Send { target, message, .. } => self.send(target, message, line),
            StmtKind::Start { .. } => refuse(line, "`start`"),
            _ => refuse(line, format!("the statement `{}`", s.source)),
        }
    }

    fn match_arms(&mut self, on: &Val, arms: &[(Tokens, Vec<Stmt>)], line: u32, types: &BTreeMap<String, Ty>) -> Result<()> {
        let Some((pattern, body)) = arms.first() else {
            let yes = self.terms.bool(true);
            self.site(yes, line, Kind::Panic);
            return Ok(());
        };
        let text = crate::sugar::toks(&format!("match __v {{ {} => {{}} }}", render(pattern)), line);
        let parsed = expression(&text, line)?;
        let ExprKind::Match(_, parsed) = *parsed.kind else { unreachable!() };
        let (pattern, guard, _) = &parsed[0];
        if apart(pattern, guard.as_ref(), line)?.is_some() {
            return refuse(line, "a guard after alternatives: write an arm for each one");
        }
        let mut bound = Vals::new();
        let mut fits = self.fits(pattern, on, &mut bound, line)?;
        if let Some(guard) = guard {
            let g = self.only_where(fits, true, writes(guard), line, |s| {
                s.scopes.push(bound.clone());
                let g = s.expr(guard);
                s.scopes.pop();
                g
            })?;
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
            |s| s.match_arms(on, &arms[1..], line, types).map(|()| Val::Unit),
        )
        .map(|_| ())
    }

    pub(super) fn sequence(&mut self, body: &[Stmt], types: &BTreeMap<String, Ty>) -> Result<()> {
        self.scopes.push(Vals::new());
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

/// Rust tries the guard of an arm for each alternative of its pattern in turn. So where that can be
/// told from one try, the alternatives are returned, to be arms of their own.
pub(super) fn apart(pattern: &Pattern, guard: Option<&Expr>, line: u32) -> Result<Option<Vec<Pattern>>> {
    fn inside(p: &Pattern) -> bool {
        match p {
            Pattern::Or(_) => true,
            Pattern::Tuple(all) => all.iter().any(inside),
            Pattern::Path(_, fields) => fields.iter().any(|(_, p)| inside(p)),
            Pattern::Variant(_, Some(p)) => inside(p),
            _ => false,
        }
    }
    let mut binds = false;
    names(pattern, &mut |_| binds = true);
    match (pattern, guard) {
        (_, None) => Ok(None),
        (_, Some(guard)) if !binds && !writes(guard) => Ok(None),
        (Pattern::Or(all), _) if !all.iter().any(inside) => Ok(Some(all.clone())),
        (p, _) if inside(p) => refuse(line, "a guard after a pattern with `|` inside it: write an arm for each alternative"),
        _ => Ok(None),
    }
}

/// Whether evaluating `e` may change anything, or leave the code around it.
pub(super) fn writes(e: &Expr) -> bool {
    let mut found = false;
    visit(e, &mut |e| {
        found |= matches!(
            &*e.kind,
            ExprKind::Assign(..) | ExprKind::Call(..) | ExprKind::Method(..) | ExprKind::Macro(..) | ExprKind::Return(_) | ExprKind::Break | ExprKind::Continue | ExprKind::Unary(MUTABLY, _)
        );
    });
    found
}

pub(super) fn visit(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    let block = |b: &Block, f: &mut dyn FnMut(&Expr)| {
        for item in &b.stmts {
            match item {
                Item::Let { value: Some(e), .. } | Item::Unpack { value: e, .. } | Item::Expr(e) => visit(e, f),
                Item::Let { .. } => {}
            }
        }
        if let Some(e) = &b.value {
            visit(e, f);
        }
    };
    match &*e.kind {
        ExprKind::Unary(_, a) | ExprKind::Cast(a, _) | ExprKind::Field(a, _) | ExprKind::Closure(_, a) | ExprKind::Lambda(_, a) => visit(a, f),
        ExprKind::Binary(_, a, b) | ExprKind::Assign(_, a, b) | ExprKind::Index(a, b) | ExprKind::Range(a, b, _) | ExprKind::Repeat(a, b) => {
            visit(a, f);
            visit(b, f);
        }
        ExprKind::Call(_, args) | ExprKind::Array(args) | ExprKind::Tuple(args) => args.iter().for_each(|a| visit(a, f)),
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
            for (_, guard, e) in arms {
                guard.iter().chain([e]).for_each(|e| visit(e, f));
            }
        }
        ExprKind::Struct(_, fields) => fields.iter().for_each(|(_, e)| visit(e, f)),
        ExprKind::For(_, over, b, _) | ExprKind::While(over, b, _) => {
            visit(over, f);
            block(b, f);
        }
        ExprKind::Loop(b, _) => block(b, f),
        ExprKind::Return(Some(e)) => visit(e, f),
        ExprKind::Return(None) | ExprKind::Break | ExprKind::Continue | ExprKind::Macro(..) => {}
        ExprKind::Int(..) | ExprKind::Bool(_) | ExprKind::Text(_) | ExprKind::Name(_) => {}
    }
}

const COMPARES: [&str; 8] = ["==", "!=", "<", "<=", ">", ">=", "&&", "||"];

fn compares(e: &Expr) -> bool {
    matches!(&*e.kind, ExprKind::Binary(op, ..) if COMPARES.contains(&op.as_str()))
}

/// Whether nothing in `e` says what integer type it has.
fn loose(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Int(_, ty) => ty.is_none(),
        ExprKind::Unary('!' | '-', e) => loose(e),
        ExprKind::Binary(op, a, _) if matches!(op.as_str(), "<<" | ">>") => loose(a),
        ExprKind::Binary(op, a, b) => !COMPARES.contains(&op.as_str()) && loose(a) && loose(b),
        ExprKind::If(_, then, Some(otherwise)) => ends(then, loose) && loose(otherwise),
        ExprKind::Block(b) => ends(b, loose),
        _ => false,
    }
}

fn ends(b: &Block, is: fn(&Expr) -> bool) -> bool {
    b.value.as_ref().is_some_and(is)
}

/// Whether an operand in `e` is a literal whose value only the type of the whole says: one moved by a
/// number that is not one, or the bitwise `!` of a literal, as the `!255` of `x & !255`, which is
/// `0xff00` in a `u16` and `-256` in an `i32`.
fn slides(e: &Expr) -> bool {
    sized_by_context(e, true)
}

/// `slides`, for a literal moved by a number that is not one alone.
fn shifted(e: &Expr) -> bool {
    sized_by_context(e, false)
}

fn sized_by_context(e: &Expr, flips: bool) -> bool {
    let inner = |e: &Expr| sized_by_context(e, flips);
    match &*e.kind {
        ExprKind::Unary('!', e) => inner(e) || flips && loose(e),
        ExprKind::Unary('-', e) => inner(e),
        ExprKind::Binary(op, a, b) if matches!(op.as_str(), "<<" | ">>") => inner(a) || loose(a) && !loose(b),
        ExprKind::Binary(op, a, b) => !COMPARES.contains(&op.as_str()) && (inner(a) || inner(b)),
        ExprKind::If(_, then, Some(otherwise)) => then.value.as_ref().is_some_and(inner) || inner(otherwise),
        ExprKind::Block(b) => b.value.as_ref().is_some_and(inner),
        _ => false,
    }
}

/// What a run knows where it leaves a block: the state, the names in scope, whether it has stopped the
/// loop, skipped the turn or returned, and with what value.
/// Whether a term is a member of what is searched, and whether the search ends at it.
pub(super) type Ends<'e, 'a> = dyn FnMut(&mut Eval<'a>, T) -> Result<(T, T)> + 'e;
type Paused = (State, Vec<Vals>, T, T, T, T, Val);

/// Whether `e` is a literal that takes the type it is cast to, or a block that ends in one.
fn written(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Int(..) => true,
        ExprKind::Unary('!' | '-', e) => written(e),
        ExprKind::Block(b) => b.stmts.is_empty() && b.value.as_ref().is_some_and(written),
        _ => false,
    }
}

/// Whether both ends of a range are literals that say nothing of their type.
pub(super) fn unwritten(domain: &Val) -> bool {
    matches!(domain, Val::Range(lo, hi, _) if matches!((&**lo, &**hi), (Val::Lit(..), Val::Lit(..))))
}

/// What the literals that end a range need of the type that its members have.
pub(super) fn span(domain: &Val) -> Need {
    let Val::Range(lo, hi, _) = domain else { return Need::default() };
    let of = |v: &Val| if let Val::Lit(n, need) = v { need.reaching(*n) } else { need(v) };
    of(lo).max(of(hi))
}

/// The `.map(..)` of a `.zip(..)` of an `.iter()`, whose pairs are the same place in two slices:
/// where the chain reads from, the second slice, and the closure that says what a pair keeps.
fn zipped_pair(e: &Expr) -> Option<(&Expr, &Expr, &Expr)> {
    let ExprKind::Method(map_base, map_name, map_args) = &*e.kind else { return None };
    if map_name != "map" || map_args.len() != 1 {
        return None;
    }
    let ExprKind::Method(zip_base, zip_name, zip_args) = &*map_base.kind else { return None };
    if zip_name != "zip" || zip_args.len() != 1 {
        return None;
    }
    let ExprKind::Method(iter_base, iter_name, iter_args) = &*zip_base.kind else { return None };
    if iter_name != "iter" || !iter_args.is_empty() {
        return None;
    }
    Some((iter_base, &zip_args[0], &map_args[0]))
}

/// What a slice value reads its words from: the type it holds, the length it names and the
/// backing that every read of its elements goes to.
fn slice_words(v: Val, line: u32) -> Result<(Ty, T, T)> {
    match v {
        Val::Slice { elem, len, words } | Val::Words { elem, len, words } => Ok((elem, len, words)),
        _ => refuse(line, "mismatched slice type"),
    }
}

/// Whether `name` is a `Vec::new` or `Vec::with_capacity` constructor (optionally with a path
/// prefix like `std::vec::` / `alloc::vec::` or turbofish `Vec::<T>::...`).
/// Returns `(explicit_elem_ty, takes_capacity)`.
fn is_vec_ctor(name: &str) -> Option<(Option<Ty>, bool)> {
    let rest = name
        .strip_prefix("std::vec::")
        .or_else(|| name.strip_prefix("alloc::vec::"))
        .unwrap_or(name);
    let rest = rest.strip_prefix("Vec::")?;
    if let Some(after) = rest.strip_prefix('<') {
        let end = after.rfind(">::")?;
        let elem = parse_ty(after[..end].trim());
        let method = &after[end + 3..];
        return match method {
            "new" => Some((Some(elem), false)),
            "with_capacity" => Some((Some(elem), true)),
            _ => None,
        };
    }
    match rest {
        "new" => Some((None, false)),
        "with_capacity" => Some((None, true)),
        _ => None,
    }
}

/// Whether rustc accepts the literal `n` as a `width`-bit integer. `-1` stands for `MAX` of an
/// unsigned type.
fn fits(n: i128, width: u32, signed: bool) -> bool {
    let width = width.min(127);
    if signed { -(1i128 << (width - 1)) <= n && n < 1i128 << (width - 1) } else { -1 <= n && n < 1i128 << width }
}

/// Like [`fits`], but allows a negative value `n = !x` produced by bitwise `!` on a non-negative
/// integer literal `x` to fit an unsigned type whenever `x` fits that type.
fn literal_fits(n: i128, need: Need, width: u32, signed: bool) -> bool {
    if need.flipped && !need.minus && n < 0 {
        fits(-n - 1, width, signed)
    } else {
        fits(n, width, signed)
    }
}

/// Extracts the root variable name of an assignment target or `&mut` place expression.
fn root_place_name(e: &Expr) -> Option<String> {
    match &*e.kind {
        ExprKind::Name(name) => Some(name.clone()),
        ExprKind::Unary('*' | '&' | MUTABLY, inner) | ExprKind::Field(inner, _) | ExprKind::Index(inner, _) => {
            root_place_name(inner)
        }
        _ => None,
    }
}

/// Collects every variable name potentially modified by a block (via assignments or `&mut` calls).
fn modified_vars_block(b: &Block, out: &mut BTreeSet<String>) {
    for item in &b.stmts {
        match item {
            Item::Let { value: Some(e), .. } | Item::Unpack { value: e, .. } | Item::Expr(e) => {
                modified_vars_expr(e, out);
            }
            Item::Let { value: None, .. } => {}
        }
    }
    if let Some(e) = &b.value {
        modified_vars_expr(e, out);
    }
}

/// Collects every variable name potentially modified by an expression.
/// The places a pair of the chain closure writes what it holds to, where only an assignment or an
/// argument that is borrowed mutably writes the run's own words.
fn what_a_pair_writes(e: &Expr, out: &mut BTreeSet<String>) {
    match &*e.kind {
        ExprKind::Assign(_, target, rhs) => {
            if let Some(name) = root_place_name(target) {
                out.insert(name);
            }
            what_a_pair_writes(target, out);
            what_a_pair_writes(rhs, out);
        }
        ExprKind::Unary(MUTABLY, inner) => {
            if let Some(name) = root_place_name(inner) {
                out.insert(name);
            }
            what_a_pair_writes(inner, out);
        }
        ExprKind::Unary(_, a) | ExprKind::Cast(a, _) | ExprKind::Field(a, _) | ExprKind::Closure(_, a) | ExprKind::Lambda(_, a) => what_a_pair_writes(a, out),
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) | ExprKind::Range(a, b, _) | ExprKind::Repeat(a, b) => {
            what_a_pair_writes(a, out);
            what_a_pair_writes(b, out);
        }
        ExprKind::Call(_, args) | ExprKind::Array(args) | ExprKind::Tuple(args) | ExprKind::Method(_, _, args) => {
            for a in args {
                what_a_pair_writes(a, out);
            }
        }
        ExprKind::Struct(_, fields) => {
            for (_, v) in fields {
                what_a_pair_writes(v, out);
            }
        }
        ExprKind::If(c, then, otherwise) => {
            what_a_pair_writes(c, out);
            modified_vars_block(then, out);
            if let Some(otherwise) = otherwise {
                what_a_pair_writes(otherwise, out);
            }
        }
        ExprKind::Match(on, arms) => {
            what_a_pair_writes(on, out);
            for (_, guard, body) in arms {
                if let Some(guard) = guard {
                    what_a_pair_writes(guard, out);
                }
                what_a_pair_writes(body, out);
            }
        }
        _ => {}
    }
}

fn modified_vars_expr(e: &Expr, out: &mut BTreeSet<String>) {
    match &*e.kind {
        ExprKind::Assign(_, target, rhs) => {
            if let Some(name) = root_place_name(target) {
                out.insert(name);
            }
            modified_vars_expr(target, out);
            modified_vars_expr(rhs, out);
        }
        ExprKind::Unary(MUTABLY, inner) => {
            if let Some(name) = root_place_name(inner) {
                out.insert(name);
            }
            modified_vars_expr(inner, out);
        }
        ExprKind::Unary(_, a) | ExprKind::Cast(a, _) | ExprKind::Field(a, _) | ExprKind::Closure(_, a) | ExprKind::Lambda(_, a) => {
            modified_vars_expr(a, out);
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) | ExprKind::Range(a, b, _) | ExprKind::Repeat(a, b) => {
            modified_vars_expr(a, out);
            modified_vars_expr(b, out);
        }
        ExprKind::Call(_, args) | ExprKind::Array(args) | ExprKind::Tuple(args) => {
            for a in args {
                modified_vars_expr(a, out);
            }
        }
        ExprKind::Method(base, _, args) => {
            // Conservatively mark the receiver if it is a place (e.g., `&mut self` method).
            if let Some(name) = root_place_name(base) {
                out.insert(name);
            }
            modified_vars_expr(base, out);
            for a in args {
                modified_vars_expr(a, out);
            }
        }
        ExprKind::Struct(_, fields) => {
            for (_, v) in fields {
                modified_vars_expr(v, out);
            }
        }
        ExprKind::If(c, then, otherwise) => {
            modified_vars_expr(c, out);
            modified_vars_block(then, out);
            if let Some(o) = otherwise {
                modified_vars_expr(o, out);
            }
        }
        ExprKind::Match(on, arms) => {
            modified_vars_expr(on, out);
            for (_, guard, body) in arms {
                if let Some(g) = guard {
                    modified_vars_expr(g, out);
                }
                modified_vars_expr(body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Loop(b, _) => modified_vars_block(b, out),
        ExprKind::While(c, b, _) => {
            modified_vars_expr(c, out);
            modified_vars_block(b, out);
        }
        ExprKind::For(_, range, b, _) => {
            modified_vars_expr(range, out);
            modified_vars_block(b, out);
        }
        ExprKind::Return(Some(v)) => modified_vars_expr(v, out),
        ExprKind::Macro(_, tokens) => {
            for part in split_top(tokens, ",") {
                if let Ok(e) = known_expression(&part, e.line) {
                    modified_vars_expr(&e, out);
                }
            }
        }
        _ => {}
    }
}

/// With `DANGER_PROVE_PROFILE`, how many terms each statement line builds itself (not counting the
/// statements inside it), printed by [`profile::report`].
pub mod profile {
    use std::cell::RefCell;
    use std::collections::BTreeMap;
    use std::time::{Duration, Instant};

    pub fn on() -> bool {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *ON.get_or_init(|| std::env::var_os("DANGER_PROVE_PROFILE").is_some_and(|v| !v.is_empty() && v != "0"))
    }

    thread_local! {
        /// For each statement being evaluated: when it began, and the terms and time of the
        /// statements inside it.
        static STACK: RefCell<Vec<(Instant, usize, Duration)>> = const { RefCell::new(Vec::new()) };
        static LINES: RefCell<BTreeMap<u32, (usize, usize, Duration)>> = const { RefCell::new(BTreeMap::new()) };
    }

    pub fn enter() {
        STACK.with(|s| s.borrow_mut().push((Instant::now(), 0, Duration::ZERO)));
    }

    pub fn leave(line: u32, made: usize) {
        let (began, inner, inner_time) = STACK.with(|s| s.borrow_mut().pop()).unwrap_or((Instant::now(), 0, Duration::ZERO));
        let took = began.elapsed();
        STACK.with(|s| {
            if let Some(outer) = s.borrow_mut().last_mut() {
                outer.1 += made;
                outer.2 += took;
            }
        });
        LINES.with(|l| {
            let mut l = l.borrow_mut();
            let e = l.entry(line).or_default();
            e.0 += made.saturating_sub(inner);
            e.1 += 1;
            e.2 += took.saturating_sub(inner_time);
        });
    }

    /// The lines that took the most time of their own, then forgets them.
    pub fn report(what: &str) {
        if !on() {
            return;
        }
        let lines = LINES.with(|l| std::mem::take(&mut *l.borrow_mut()));
        let mut all: Vec<(u32, (usize, usize, Duration))> = lines.into_iter().collect();
        all.sort_by_key(|(_, (_, _, took))| std::cmp::Reverse(*took));
        let total: usize = all.iter().map(|(_, (m, _, _))| m).sum();
        let time: Duration = all.iter().map(|(_, (_, _, t))| *t).sum();
        eprintln!("danger prove: profile of {what}: {total} terms, {} ms", time.as_millis());
        for (line, (made, times, took)) in all.iter().take(25) {
            eprintln!("  line {line}: {} ms, {made} terms in {times} runs", took.as_millis());
        }
    }
}

fn const_signed_mul_overflow(terms: &mut Terms, w: u32, x: T, k_bits: u64) -> T {
    let k = super::term::signed(w, k_bits);
    if k == 0 || k == 1 {
        return terms.bool(false);
    }
    if k == -1 {
        let min_t = terms.bv(w, 1u64 << (w - 1));
        return terms.eq(x, min_t);
    }
    let max_s = if w >= 64 { i64::MAX } else { (1i64 << (w - 1)) - 1 };
    let min_s = if w >= 64 { i64::MIN } else { -(1i64 << (w - 1)) };
    let hi = terms.bv(w, (max_s / k) as u64);
    let lo = terms.bv(w, (min_s / k) as u64);
    if k > 1 {
        let over = terms.cmp("bvslt", hi, x);
        let under = terms.cmp("bvslt", x, lo);
        terms.or(&[over, under])
    } else {
        let over = terms.cmp("bvslt", x, hi);
        let under = terms.cmp("bvslt", lo, x);
        terms.or(&[over, under])
    }
}
