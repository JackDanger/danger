//! Finds what each name of a program means, gives each local a place in its frame, and finds the
//! type of as many numbers as it can.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;

use super::parse::{Arm, Block, Expr, Fields, Function, Item, Pattern, Read, Statement, Type};
use super::value::{self, Def, Num, Prints, Value, Variant};

/// A closure of the program.
#[derive(Debug)]
pub struct Lambda {
    /// How many slots of the frame the code around it had by then.
    pub captures: usize,
    pub params: Vec<Match>,
    pub body: Node,
}

#[derive(Debug)]
pub struct Routine {
    pub name: String,
    pub params: Vec<Match>,
    /// The types of the parameters and the result, where a number may need one.
    pub types: Vec<Type>,
    pub result: Type,
    pub body: Node,
    pub frame: usize,
}

#[derive(Debug)]
pub enum Match {
    Any,
    Bind(usize, bool, Option<Box<Match>>),
    Equal(Value),
    Within(Option<i128>, Option<i128>, bool),
    /// A variant of an enum or of a struct, and what its fields are.
    Variant(Arc<Def>, u32, Vec<(usize, Match)>),
    Tuple(Vec<Match>, Option<usize>),
    Slice(Vec<Match>, Option<usize>),
    Or(Vec<Match>),
    Ref(Box<Match>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Op {
    pub fn read(text: &str) -> Option<Op> {
        Some(match text {
            "+" => Op::Add,
            "-" => Op::Sub,
            "*" => Op::Mul,
            "/" => Op::Div,
            "%" => Op::Rem,
            "<<" => Op::Shl,
            ">>" => Op::Shr,
            "&" => Op::BitAnd,
            "|" => Op::BitOr,
            "^" => Op::BitXor,
            "==" => Op::Eq,
            "!=" => Op::Ne,
            "<" => Op::Lt,
            "<=" => Op::Le,
            ">" => Op::Gt,
            ">=" => Op::Ge,
            _ => return None,
        })
    }

    pub fn compares(self) -> bool {
        matches!(self, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge)
    }
}

/// A piece of a format string.
#[derive(Debug)]
pub enum Piece {
    Text(String),
    /// The value of a node, and whether `{:?}` prints it.
    Value(Node, bool),
}

#[derive(Debug)]
pub enum Node {
    Const(Value),
    Local(usize),
    Global(usize),
    Ref(Box<Node>),
    Deref(Box<Node>),
    Field(Box<Node>, String),
    Index(Box<Node>, Box<Node>),
    Tuple(Vec<Node>),
    List(value::Shape, Vec<Node>),
    Repeat(value::Shape, Box<Node>, Box<Node>),
    /// An array of this length, each element made from its index.
    Fill(Box<Node>, Box<Node>),
    Data(Arc<Def>, u32, Vec<Node>),
    /// A struct with some fields replaced.
    Update(Box<Node>, Vec<(usize, Node)>),
    Not(Box<Node>),
    Minus(Box<Node>),
    Binary(Op, Box<Node>, Box<Node>),
    And(Box<Node>, Box<Node>),
    Or(Box<Node>, Box<Node>),
    Assign(Option<Op>, Box<Node>, Box<Node>),
    Range(Option<Box<Node>>, Option<Box<Node>>, bool),
    Call(usize, Vec<Node>),
    /// A function that is not the program's own.
    Known(String, Vec<Type>, Vec<Node>, Type),
    CallValue(Box<Node>, Vec<Node>),
    Method(Box<Node>, String, Vec<Node>, Type),
    Cast(Box<Node>, Num),
    /// Gives the numbers in a value the type that the program says they have.
    Typed(Box<Node>, Type),
    Block(Option<u32>, Vec<Node>),
    If(Box<Node>, Box<Node>, Option<Box<Node>>),
    Matches(Box<Node>, Match),
    Match(Box<Node>, Vec<(Match, Option<Node>, Node)>),
    Loop(u32, Option<Box<Node>>, Box<Node>),
    For(u32, Match, Box<Node>, Box<Node>),
    Break(u32, Option<Box<Node>>),
    Continue(u32),
    Return(Option<Box<Node>>),
    Try(Box<Node>),
    /// A closure by its number, and whether it outlives the function that makes it.
    Closure(usize, bool),
    Format(Vec<Piece>),
    Panic(Box<Node>),
    /// What the interpreter does not know, and why.
    Unknown(String),
    Let(Match, Box<Node>, Option<Box<Node>>),
    Default(Type),
    /// One of the audit's cells: nameable, name, whole, value, member, element, kind.
    Cell(bool, Vec<Node>),
}

/// A program, ready to run.
pub struct Program {
    pub routines: Vec<Routine>,
    pub lambdas: Vec<Lambda>,
    pub named: HashMap<String, usize>,
    pub globals: Vec<(Type, Node)>,
    pub types: HashMap<String, Arc<Def>>,
    /// Methods, by the name of their type.
    pub methods: HashMap<String, HashMap<String, usize>>,
    features: Vec<String>,
    constants: HashMap<String, usize>,
    aliases: HashMap<String, Type>,
    /// `use`d names of variants, by the short name.
    variants: HashMap<String, (Arc<Def>, u32)>,
}

const NUMBERS: Type = Type::Unknown;

fn named(name: &str) -> Type {
    Type::Named(name.into(), Vec::new())
}

fn of(name: &str, inner: Type) -> Type {
    Type::Named(name.into(), vec![inner])
}

fn bare(ty: &Type) -> &Type {
    match ty {
        Type::Ref(inner) => bare(inner),
        Type::Named(name, args) if name == "Box" && args.len() == 1 => bare(&args[0]),
        ty => ty,
    }
}

fn number(ty: &Type) -> Option<Num> {
    match bare(ty) {
        Type::Named(name, _) => Num::named(name),
        _ => None,
    }
}

/// The type of what a collection holds.
fn element(ty: &Type) -> Type {
    match bare(ty) {
        Type::Array(inner, _) => (**inner).clone(),
        Type::Named(name, args) if matches!(name.as_str(), "Vec" | "VecDeque" | "BTreeSet" | "Option" | "Iter" | "Range") => args.first().cloned().unwrap_or(Type::Unknown),
        _ => Type::Unknown,
    }
}

/// Whether a value of this type could hold a number whose type was not found.
fn sure(ty: &Type) -> bool {
    match ty {
        Type::Unknown => false,
        Type::Tuple(all) => all.iter().all(sure),
        Type::Array(inner, _) | Type::Ref(inner) => sure(inner),
        Type::Named(name, args) => match name.as_str() {
            "Vec" | "Option" | "Box" | "Result" | "VecDeque" | "BTreeSet" | "Outcome" | "Range" | "Iter" => !args.is_empty() && args.iter().all(sure),
            _ => true,
        },
    }
}

/// The traits that a program may implement for a type, and still have it behave as derived ones do.
const TRAITS: &[&str] = &["Default", "Model", "Audited", "__Envelope"];

impl Program {
    pub fn new(items: Vec<Item>, features: &[String]) -> Read<Program> {
        let mut program = Program {
            routines: Vec::new(),
            lambdas: Vec::new(),
            named: HashMap::new(),
            globals: Vec::new(),
            types: HashMap::new(),
            methods: HashMap::new(),
            features: features.to_vec(),
            constants: HashMap::new(),
            aliases: HashMap::new(),
            variants: HashMap::new(),
        };
        for def in [&value::OPTION, &value::RESULT] {
            for (k, variant) in def.variants.iter().enumerate() {
                program.variants.insert(variant.name.clone(), ((*def).clone(), k as u32));
            }
        }
        for (name, def) in [("Pending", &value::PENDING), ("Status", &value::STATUS), ("__Status", &value::STATUS), ("Option", &value::OPTION), ("Result", &value::RESULT), ("Outcome", &value::OUTCOME)] {
            program.types.insert(name.into(), (*def).clone());
        }
        let mut bodies: Vec<(String, Option<String>, Function)> = Vec::new();
        let mut constants = Vec::new();
        program.declare(items, "", &mut bodies, &mut constants)?;
        let mut taken: HashMap<String, usize> = HashMap::new();
        for (k, (name, target, _)) in bodies.iter().enumerate() {
            match target {
                Some(target) => {
                    if program.methods.entry(target.clone()).or_default().insert(name.clone(), k).is_some() {
                        return Err(format!("two functions `{target}::{name}`"));
                    }
                }
                None => {
                    if program.named.insert(name.clone(), k).is_some() {
                        return Err(format!("two functions `{name}`"));
                    }
                    let short = name.rsplit("::").next().unwrap_or(name).to_string();
                    *taken.entry(short).or_default() += 1;
                }
            }
        }
        for (k, (name, target, _)) in bodies.iter().enumerate() {
            if let (None, Some((_, short))) = (target, name.rsplit_once("::")) {
                if taken[short] == 1 && !matches!(name.split("::").next(), Some("pid" | "loc")) {
                    program.named.insert(short.to_string(), k);
                }
            }
        }
        for (k, (name, _, _)) in constants.iter().enumerate() {
            if program.constants.insert(name.clone(), k).is_some() {
                return Err(format!("two constants `{name}`"));
            }
        }
        let signatures: Vec<(Vec<Type>, Type)> = bodies.iter().map(|(_, target, f)| {
            let own = |ty: &Type| resolved(ty, target.as_deref());
            (f.params.iter().map(|(_, ty)| own(ty)).collect(), own(&f.result))
        }).collect();
        let types: Vec<Type> = constants.iter().map(|(_, ty, _)| ty.clone()).collect();
        let lambdas = RefCell::new(Vec::new());
        for (_, ty, value) in constants {
            let mut lower = Lower::new(&program, &lambdas, &signatures, &types, None, Type::Unknown);
            let node = lower.typed(&value, &ty)?;
            if lower.frame > 0 {
                return Err("a constant with locals".into());
            }
            program.globals.push((ty, node));
        }
        for (k, (name, target, function)) in bodies.into_iter().enumerate() {
            let result = signatures[k].1.clone();
            let mut lower = Lower::new(&program, &lambdas, &signatures, &types, target.clone(), result.clone());
            let types = signatures[k].0.clone();
            let lowered = function.body.and_then(|body| {
                let params = function.params.iter().zip(&types).map(|((p, _), ty)| lower.pattern(p, ty)).collect::<Read<Vec<_>>>()?;
                Ok((params, lower.block_node(None, &body, &result)?.0))
            });
            // Only a run that calls it has to know it.
            let (params, body) = lowered.unwrap_or_else(|why| (types.iter().map(|_| Match::Any).collect(), Node::Unknown(format!("{name}: {why}"))));
            program.routines.push(Routine { params, types, result, body, frame: lower.frame, name });
        }
        program.lambdas = lambdas.into_inner();
        Ok(program)
    }

    fn declare(&mut self, items: Vec<Item>, within: &str, bodies: &mut Vec<(String, Option<String>, Function)>, constants: &mut Vec<(String, Type, Expr)>) -> Read<()> {
        let full = |name: &str| if within.is_empty() { name.to_string() } else { format!("{within}::{name}") };
        let mut uses = Vec::new();
        for item in items {
            match item {
                Item::Struct { name, fields, derives } => self.define(name.clone(), false, vec![(name, fields, None, false)], &derives)?,
                Item::Enum { name, variants, derives } => self.define(name, true, variants, &derives)?,
                Item::Function { name, function } => bodies.push((full(&name), None, function)),
                // What a checker keeps for later. Nothing that is run here reads it.
                Item::Constant { ty: Type::Named(kept, _), .. } if kept == "OnceLock" => {}
                Item::Constant { name, ty, value } => constants.push((name, ty, value)),
                Item::Module { name, items } => self.declare(items, &full(&name), bodies, constants)?,
                Item::Alias { name, ty } => drop(self.aliases.insert(name, ty)),
                Item::Use { from, name } => uses.push((from, name)),
                Item::Impl { of, target, functions, constants: own } => {
                    let Type::Named(mut target, args) = target else { return Err("an impl for a type of no name".into()) };
                    let shown = of.as_deref() == Some("Debug") && target == "__Message";
                    // How the compiled checker writes a state as words: this one keeps its own values.
                    let rows = of.as_deref() == Some("Words");
                    // Field by field, as a copy of any value here is.
                    let copied = of.as_deref() == Some("Clone") && target == "__State";
                    if shown || rows || copied {
                        continue;
                    }
                    // The questions that a claim asks of the only process of a set.
                    if let (Some(true), "Vec", [Type::Named(held, _)]) = (of.as_ref().map(|of| of.ends_with("_Labels")), &*target, &args[..]) {
                        target = value::list_of(held);
                    } else if let Some(of) = of.as_deref().filter(|of| !TRAITS.contains(of)) {
                        return Err(format!("an impl of `{of}`"));
                    }
                    bodies.extend(functions.into_iter().map(|(name, f)| (name, Some(target.clone()), f)));
                    constants.extend(own.into_iter().map(|(name, ty, value)| (format!("{target}::{name}"), ty, value)));
                }
            }
        }
        for (from, name) in uses {
            let Some(def) = from.iter().rev().take(2).find_map(|part| self.types.get(part).cloned()) else { continue };
            for (k, variant) in def.variants.iter().enumerate().filter(|_| def.is_enum) {
                if name == "*" || from.last() == Some(&variant.name) {
                    let short = if name == "*" { variant.name.clone() } else { name.clone() };
                    self.variants.insert(short, (def.clone(), k as u32));
                }
            }
        }
        Ok(())
    }

    fn define(&mut self, name: String, is_enum: bool, all: Vec<(String, Fields, Option<i128>, bool)>, derives: &[String]) -> Read<()> {
        let mut variants = Vec::new();
        let default = all.iter().position(|(_, _, _, default)| *default).or_else(|| (!is_enum && derives.iter().any(|d| d == "Default")).then_some(0));
        let mut next = 0;
        for (name, fields, number, _) in all {
            let number = number.unwrap_or(next);
            next = number + 1;
            variants.push(Variant { name, fields, number });
        }
        let prints = if name == "__Message" { Prints::Inside } else { Prints::Derived };
        let def = Arc::new(Def { name: name.clone(), is_enum, variants, default, prints });
        if self.types.insert(name.clone(), def).is_some() {
            return Err(format!("two types `{name}`"));
        }
        Ok(())
    }

    pub fn constant(&self, name: &str) -> Option<usize> {
        self.constants.get(name).copied()
    }

    pub fn method(&self, ty: &str, name: &str) -> Option<usize> {
        self.methods.get(ty)?.get(name).copied()
    }

    /// The names of the methods of a type.
    pub fn methods(&self, ty: &str) -> impl Iterator<Item = &str> {
        self.methods.get(ty).into_iter().flat_map(|all| all.keys()).map(String::as_str)
    }

    pub fn function(&self, name: &str) -> Option<usize> {
        self.named.get(name).copied()
    }
}

/// A type with `Self` replaced.
fn resolved(ty: &Type, own: Option<&str>) -> Type {
    match (ty, own) {
        (Type::Named(name, _), Some(own)) if name == "Self" => named(own),
        (Type::Named(name, args), _) if name == "State" && args.is_empty() => named("__State"),
        (Type::Named(name, args), _) => Type::Named(name.clone(), args.iter().map(|a| resolved(a, own)).collect()),
        (Type::Tuple(all), _) => Type::Tuple(all.iter().map(|a| resolved(a, own)).collect()),
        (Type::Array(inner, len), _) => Type::Array(Box::new(resolved(inner, own)), len.clone()),
        (Type::Ref(inner), _) => Type::Ref(Box::new(resolved(inner, own))),
        (Type::Unknown, _) => Type::Unknown,
    }
}

struct Lower<'p> {
    program: &'p Program,
    lambdas: &'p RefCell<Vec<Lambda>>,
    signatures: &'p [(Vec<Type>, Type)],
    constants: &'p [Type],
    own: Option<String>,
    result: Type,
    scope: Vec<(String, usize, Type)>,
    frame: usize,
    /// The label, the number and the type of each loop or block that a jump may end, and whether it is a
    /// loop.
    loops: Vec<(Option<String>, u32, Type, bool)>,
    next: u32,
}

type Lowered = Read<(Node, Type)>;

impl<'p> Lower<'p> {
    fn new(program: &'p Program, lambdas: &'p RefCell<Vec<Lambda>>, signatures: &'p [(Vec<Type>, Type)], constants: &'p [Type], own: Option<String>, result: Type) -> Self {
        Lower { program, lambdas, signatures, constants, own, result, scope: Vec::new(), frame: 0, loops: Vec::new(), next: 0 }
    }

    fn ty(&self, ty: &Type) -> Type {
        let ty = resolved(ty, self.own.as_deref());
        match &ty {
            Type::Named(name, _) => self.program.aliases.get(name).map_or(ty.clone(), |ty| self.ty(ty)),
            _ => ty,
        }
    }

    fn bind(&mut self, name: &str, ty: Type) -> usize {
        self.scope.push((name.to_string(), self.frame, ty));
        self.frame += 1;
        self.frame - 1
    }

    fn local(&self, name: &str) -> Option<(usize, Type)> {
        self.scope.iter().rev().find(|(n, _, _)| n == name).map(|(_, slot, ty)| (*slot, ty.clone()))
    }

    /// An expression whose value goes where the program says the type.
    fn typed(&mut self, expr: &Expr, ty: &Type) -> Read<Node> {
        let ty = self.ty(ty);
        let (node, found) = self.expr(expr, &ty)?;
        Ok(if sure(&found) || ty == Type::Unknown { node } else { Node::Typed(Box::new(node), ty) })
    }

    fn all(&mut self, all: &[Expr], ty: &Type) -> Read<(Vec<Node>, Type)> {
        let (mut nodes, mut found) = (Vec::new(), ty.clone());
        for e in all {
            let (node, one) = self.expr(e, &found)?;
            if !sure(&found) && sure(&one) {
                found = one;
            }
            nodes.push(node);
        }
        Ok((nodes, found))
    }

    /// The variant that a path names, if it does.
    fn variant(&self, path: &[String]) -> Option<(Arc<Def>, u32)> {
        let name = path.last()?;
        let Some(ty) = path.len().checked_sub(2).map(|k| path[k].as_str()) else {
            return self.program.variants.get(name).cloned();
        };
        let ty = if ty == "Self" { self.own.as_deref()? } else { ty };
        let ty = match self.program.aliases.get(ty) {
            Some(Type::Named(name, _)) => name,
            _ => ty,
        };
        let def = self.program.types.get(ty).filter(|def| def.is_enum)?;
        Some((def.clone(), def.variants.iter().position(|v| v.name == *name)? as u32))
    }

    fn structure(&self, path: &[String]) -> Option<Arc<Def>> {
        let name = path.last()?;
        let name = if name == "Self" { self.own.as_deref()? } else { name };
        self.program.types.get(name).filter(|def| !def.is_enum).cloned()
    }

    fn constant(&self, path: &[String]) -> Option<usize> {
        let name = path.last()?;
        let owned = path.len().checked_sub(2).and_then(|k| self.program.constants.get(&format!("{}::{name}", if path[k] == "Self" { self.own.as_deref().unwrap_or("Self") } else { &path[k] })));
        owned.or_else(|| self.program.constants.get(name)).copied()
    }

    fn pattern(&mut self, pattern: &Pattern, ty: &Type) -> Read<Match> {
        let inner = bare(ty).clone();
        Ok(match pattern {
            Pattern::Any | Pattern::Rest => Match::Any,
            Pattern::Bind { name, by_ref, inner: None } if !by_ref && (self.program.constants.contains_key(name) || self.program.variants.contains_key(name)) => {
                return self.pattern(&Pattern::Path(vec![name.clone()]), ty);
            }
            Pattern::Bind { name, by_ref, inner } => {
                let inner = inner.as_ref().map(|p| self.pattern(p, ty)).transpose()?.map(Box::new);
                Match::Bind(self.bind(name, ty.clone()), *by_ref, inner)
            }
            Pattern::Literal(value) => match self.expr(value, &inner)?.0 {
                Node::Const(value) => Match::Equal(value),
                Node::Minus(value) => match *value {
                    Node::Const(Value::Int(n, num)) => Match::Equal(Value::Int(-n, num)),
                    _ => return Err("a pattern that is not a literal".into()),
                },
                _ => return Err("a pattern that is not a literal".into()),
            },
            Pattern::Range(from, to, closed) => {
                let mut end = |e: &Option<Box<Expr>>| -> Read<Option<i128>> {
                    let Some(e) = e else { return Ok(None) };
                    match self.pattern(&Pattern::Literal(e.clone()), ty)? {
                        Match::Equal(Value::Int(n, _)) => Ok(Some(n)),
                        _ => Err("a range pattern of no number".into()),
                    }
                };
                Match::Within(end(from)?, end(to)?, *closed)
            }
            Pattern::Path(path) => match self.variant(path) {
                Some((def, k)) => Match::Variant(def, k, Vec::new()),
                None => match path.last().map(String::as_str) {
                    Some("__DONE") => Match::Equal(Value::Int(u32::MAX.into(), Num::U32)),
                    _ => match self.structure(path) {
                        Some(def) => Match::Variant(def, 0, Vec::new()),
                        // A capital letter alone makes no constant.
                        None => match (&path[..], self.constant(path)) {
                            ([name], None) => Match::Bind(self.bind(name, ty.clone()), false, None),
                            _ => return Err(format!("a pattern `{}`", path.join("::"))),
                        },
                    },
                },
            },
            Pattern::Tuple(all) => {
                let types = if let Type::Tuple(types) = &inner { types.clone() } else { Vec::new() };
                let (all, rest) = self.sequence(all, |k| types.get(k).cloned().unwrap_or(Type::Unknown), types.len())?;
                Match::Tuple(all, rest)
            }
            Pattern::Slice(all) => {
                let ty = element(&inner);
                let (all, rest) = self.sequence(all, |_| ty.clone(), 0)?;
                Match::Slice(all, rest)
            }
            Pattern::TupleVariant(path, all) => {
                let (def, k) = self.variant(path).or_else(|| self.structure(path).map(|def| (def, 0))).ok_or_else(|| format!("a pattern `{}`", path.join("::")))?;
                let held = self.held(&def, k, &inner);
                let (all, rest) = self.sequence(all, |k| held.get(k).cloned().unwrap_or(Type::Unknown), held.len())?;
                let (len, total) = (all.len(), held.len());
                let fields = all.into_iter().enumerate().map(|(k, m)| (if rest.is_some_and(|r| k >= r) { total + k - len } else { k }, m)).collect();
                Match::Variant(def, k, fields)
            }
            Pattern::Fields(path, all) => {
                let (def, k) = self.variant(path).or_else(|| self.structure(path).map(|def| (def, 0))).ok_or_else(|| format!("a pattern `{}`", path.join("::")))?;
                let mut fields = Vec::new();
                for (name, p) in all {
                    let at = def.variants[k as usize].place(name).ok_or_else(|| format!("no field `{name}`"))?;
                    fields.push((at, self.pattern(p, &def.variants[k as usize].ty(at))?));
                }
                Match::Variant(def, k, fields)
            }
            Pattern::Or(all) => {
                let before = self.scope.len();
                let mut matches = vec![self.pattern(&all[0], ty)?];
                let first: Vec<(String, usize, Type)> = self.scope[before..].to_vec();
                for p in &all[1..] {
                    let start = self.scope.len();
                    let mut one = self.pattern(p, ty)?;
                    let own: Vec<(String, usize, Type)> = self.scope.drain(start..).collect();
                    for (name, slot, _) in own {
                        let to = first.iter().find(|(n, _, _)| *n == name).ok_or("a name that only one side of `|` binds")?.1;
                        rebind(&mut one, slot, to);
                    }
                    matches.push(one);
                }
                Match::Or(matches)
            }
            Pattern::Ref(p) => Match::Ref(Box::new(self.pattern(p, &inner)?)),
        })
    }

    /// The types of what a variant holds, where the generics of `ty` say it.
    fn held(&self, def: &Arc<Def>, k: u32, ty: &Type) -> Vec<Type> {
        let variant = &def.variants[k as usize];
        let args = if let Type::Named(_, args) = ty { args.clone() } else { Vec::new() };
        let arg = |k: usize| args.get(k).cloned().unwrap_or(Type::Unknown);
        match (def.name.as_str(), variant.name.as_str()) {
            ("Option", "Some") | ("Result", "Ok") => vec![arg(0)],
            ("Result", "Err") => vec![arg(1)],
            _ => (0..variant.len()).map(|k| variant.ty(k)).collect(),
        }
    }

    fn sequence(&mut self, all: &[Pattern], ty: impl Fn(usize) -> Type, total: usize) -> Read<(Vec<Match>, Option<usize>)> {
        let rest = all.iter().position(|p| matches!(p, Pattern::Rest));
        let mut out = Vec::new();
        let len = all.len() - usize::from(rest.is_some());
        for p in all.iter().filter(|p| !matches!(p, Pattern::Rest)) {
            let k = out.len();
            let at = if rest.is_some_and(|r| k >= r) { (total + k).saturating_sub(len) } else { k };
            out.push(self.pattern(p, &ty(at))?);
        }
        Ok((out, rest))
    }

    fn block_node(&mut self, label: Option<u32>, block: &Block, want: &Type) -> Lowered {
        let depth = self.scope.len();
        let mut nodes = Vec::new();
        for statement in &block.statements {
            match statement {
                Statement::Expr(e) => nodes.push(self.expr(e, &NUMBERS)?.0),
                Statement::Let(pattern, ty, init, other) => {
                    let ty = self.ty(ty);
                    let (init, found) = match init {
                        None => (None, ty.clone()),
                        Some(e) => {
                            let (node, found) = self.expr(e, &ty)?;
                            let node = if sure(&found) || ty == Type::Unknown { node } else { Node::Typed(Box::new(node), ty.clone()) };
                            (Some(node), if ty == Type::Unknown { found } else { ty.clone() })
                        }
                    };
                    let other = other.as_ref().map(|b| self.block_node(None, b, &NUMBERS)).transpose()?.map(|(node, _)| Box::new(node));
                    let pattern = self.pattern(pattern, &found)?;
                    nodes.push(match init {
                        Some(init) => Node::Let(pattern, Box::new(init), other),
                        None => Node::Const(value::UNIT),
                    });
                }
            }
        }
        let ty = match &block.value {
            Some(e) => {
                let (node, ty) = self.expr(e, want)?;
                nodes.push(node);
                ty
            }
            None => {
                nodes.push(Node::Const(value::UNIT));
                Type::Tuple(Vec::new())
            }
        };
        self.scope.truncate(depth);
        Ok((Node::Block(label, nodes), ty))
    }

    fn target(&self, label: &Option<String>) -> Read<u32> {
        let found = match label {
            Some(_) => self.loops.iter().rev().find(|(l, _, _, _)| l == label),
            None => self.loops.iter().rev().find(|(_, _, _, is_loop)| *is_loop),
        };
        found.map(|(_, id, _, _)| *id).ok_or_else(|| "a jump to nowhere".into())
    }

    fn closure(&mut self, expr: &Expr, params: &[Type], want: &Type) -> Lowered {
        let Expr::Closure { moves, params: patterns, body } = expr else { return self.expr(expr, &NUMBERS) };
        let (depth, captures) = (self.scope.len(), self.frame);
        let mut matches = Vec::new();
        for (k, (pattern, ty)) in patterns.iter().enumerate() {
            let ty = if *ty == Type::Unknown { params.get(k).cloned().unwrap_or(Type::Unknown) } else { self.ty(ty) };
            matches.push(self.pattern(pattern, &ty)?);
        }
        let loops = std::mem::take(&mut self.loops);
        let (body, ty) = self.expr(body, want)?;
        self.loops = loops;
        self.scope.truncate(depth);
        let mut all = self.lambdas.borrow_mut();
        all.push(Lambda { captures, params: matches, body });
        Ok((Node::Closure(all.len() - 1, *moves), ty))
    }

    fn format(&mut self, args: &[Expr]) -> Read<Node> {
        let Some(Expr::Text(text)) = args.first() else { return Err("a format that is not a literal".into()) };
        let (mut pieces, mut plain, mut next) = (Vec::new(), String::new(), 1);
        let mut rest = text.chars().peekable();
        while let Some(c) = rest.next() {
            match c {
                '{' | '}' if rest.peek() == Some(&c) => {
                    rest.next();
                    plain.push(c);
                }
                '{' => {
                    let inside: String = rest.by_ref().take_while(|c| *c != '}').collect();
                    let (name, how) = inside.split_once(':').unwrap_or((&inside, ""));
                    if !matches!(how, "" | "?") {
                        return Err(format!("a format `{{{inside}}}`"));
                    }
                    let node = if name.is_empty() {
                        next += 1;
                        self.expr(args.get(next - 1).ok_or("a format without a value")?, &NUMBERS)?.0
                    } else if let Ok(k) = name.parse::<usize>() {
                        self.expr(args.get(k + 1).ok_or("a format without a value")?, &NUMBERS)?.0
                    } else {
                        self.expr(&Expr::Path(vec![name.to_string()], Vec::new()), &NUMBERS)?.0
                    };
                    pieces.push(Piece::Text(std::mem::take(&mut plain)));
                    pieces.push(Piece::Value(node, how == "?"));
                }
                c => plain.push(c),
            }
        }
        pieces.push(Piece::Text(plain));
        Ok(Node::Format(pieces))
    }

    fn pair(&mut self, left: &Expr, right: &Expr, want: &Type) -> Read<(Node, Node, Type)> {
        let (l, lt) = self.expr(left, want)?;
        let hint = if sure(&lt) { bare(&lt).clone() } else { want.clone() };
        let (r, rt) = self.expr(right, &hint)?;
        if !sure(&lt) && sure(&rt) {
            let (l, _) = self.expr(left, bare(&rt))?;
            return Ok((l, r, bare(&rt).clone()));
        }
        Ok((l, r, bare(&lt).clone()))
    }

    fn expr(&mut self, expr: &Expr, want: &Type) -> Lowered {
        let boxed = |(node, _): (Node, Type)| Box::new(node);
        let boolean = named("bool");
        Ok(match expr {
            Expr::Int(n, suffix) => {
                let num = suffix.as_deref().and_then(Num::named).or_else(|| number(want)).unwrap_or(Num::Any);
                let n = i128::try_from(*n).map_err(|_| "a number that is too large")?;
                (Node::Const(Value::Int(n, num)), if num == Num::Any { Type::Unknown } else { named(num.name()) })
            }
            Expr::Bool(b) => (Node::Const(Value::Bool(*b)), boolean),
            Expr::Text(t) => (Node::Const(Value::text(t)), named("str")),
            Expr::Char(c) => (Node::Const(Value::Char(*c)), named("char")),
            Expr::Path(path, _) => return self.path(path),
            Expr::Of(ty, name) => {
                let Type::Named(ty, _) = self.ty(ty) else { return Err("a type of no name".into()) };
                return self.path(&[ty, name.clone()]);
            }
            Expr::Struct(path, fields, rest) => {
                let (def, k) = self.variant(path).or_else(|| self.structure(path).map(|def| (def, 0))).ok_or_else(|| {
                    format!("a struct `{}`", path.join("::"))
                }).or_else(|e| self.foreign(path).ok_or(e))?;
                let ty = named(&def.name);
                let mut nodes = Vec::new();
                for (name, value) in fields {
                    let at = def.variants[k as usize].place(name).ok_or_else(|| format!("no field `{name}`"))?;
                    let held = def.variants[k as usize].ty(at);
                    nodes.push((at, self.typed(value, &held)?));
                }
                match rest {
                    Some(rest) => {
                        let (rest, _) = self.expr(rest, &ty)?;
                        (Node::Update(Box::new(rest), nodes), ty)
                    }
                    // The fields run in the order they are written, so they go to their places after.
                    None if nodes.windows(2).all(|w| w[0].0 < w[1].0) && nodes.len() == def.variants[k as usize].len() => (Node::Data(def, k, nodes.into_iter().map(|(_, n)| n).collect()), ty),
                    None if nodes.len() == def.variants[k as usize].len() => {
                        let blank = Node::Const(Value::data(def.clone(), k, vec![value::UNIT; nodes.len()]));
                        (Node::Update(Box::new(blank), nodes), ty)
                    }
                    None => return Err(format!("a struct `{}` with fields that are not known", path.join("::"))),
                }
            }
            Expr::Tuple(all) => {
                if all.is_empty() {
                    return Ok((Node::Const(value::UNIT), Type::Tuple(Vec::new())));
                }
                let types = if let Type::Tuple(types) = want { types.clone() } else { Vec::new() };
                let (mut nodes, mut found) = (Vec::new(), Vec::new());
                for (k, e) in all.iter().enumerate() {
                    let (node, ty) = self.expr(e, types.get(k).unwrap_or(&NUMBERS))?;
                    nodes.push(node);
                    found.push(ty);
                }
                (Node::Tuple(nodes), Type::Tuple(found))
            }
            Expr::Array(all) => {
                let (nodes, ty) = self.all(all, &element(want))?;
                (Node::List(value::Shape::Array, nodes), Type::Array(Box::new(ty), String::new()))
            }
            Expr::Repeat(value, count) => {
                let (value, ty) = self.expr(value, &element(want))?;
                let (count, _) = self.expr(count, &named("usize"))?;
                (Node::Repeat(value::Shape::Array, Box::new(value), Box::new(count)), Type::Array(Box::new(ty), String::new()))
            }
            Expr::Fill(len, made) => {
                let ty = element(want);
                let (len, _) = self.expr(len, &named("usize"))?;
                let (made, found) = self.closure(made, &[named("usize")], &ty)?;
                (Node::Fill(Box::new(len), Box::new(made)), Type::Array(Box::new(found), String::new()))
            }
            Expr::Not(e) => {
                let (node, ty) = self.expr(e, want)?;
                (Node::Not(Box::new(node)), bare(&ty).clone())
            }
            Expr::Minus(e) => {
                let (node, ty) = self.expr(e, want)?;
                (Node::Minus(Box::new(node)), bare(&ty).clone())
            }
            Expr::Deref(e) => {
                let (node, ty) = self.expr(e, want)?;
                let ty = match ty {
                    Type::Ref(inner) => *inner,
                    Type::Named(name, mut args) if name == "Box" && args.len() == 1 => return Ok((node, args.remove(0))),
                    _ => Type::Unknown,
                };
                (Node::Deref(Box::new(node)), ty)
            }
            Expr::Ref(e) => {
                let inner = if let Type::Ref(inner) = want { inner } else { &Type::Unknown };
                let (node, ty) = self.expr(e, inner)?;
                (Node::Ref(Box::new(node)), Type::Ref(Box::new(ty)))
            }
            Expr::Binary(op, left, right) if op == "&&" || op == "||" => {
                let depth = self.scope.len();
                let left = boxed(self.expr(left, &boolean)?);
                let right = boxed(self.expr(right, &boolean)?);
                if op == "||" {
                    self.scope.truncate(depth);
                }
                (if op == "&&" { Node::And(left, right) } else { Node::Or(left, right) }, boolean)
            }
            Expr::Binary(op, left, right) => {
                let op = Op::read(op).ok_or("an operator that is not known")?;
                if matches!(op, Op::Shl | Op::Shr) {
                    let (left, ty) = self.expr(left, want)?;
                    let (right, _) = self.expr(right, &NUMBERS)?;
                    return Ok((Node::Binary(op, Box::new(left), Box::new(right)), bare(&ty).clone()));
                }
                let (left, right, ty) = self.pair(left, right, if op.compares() { &NUMBERS } else { want })?;
                (Node::Binary(op, Box::new(left), Box::new(right)), if op.compares() { boolean } else { ty })
            }
            Expr::Assign(op, to, value) => {
                if matches!(&**to, Expr::Path(path, _) if path.len() == 1 && path[0] == "_") {
                    return self.expr(value, &NUMBERS);
                }
                let (place, ty) = self.expr(to, &NUMBERS)?;
                let op = match op {
                    Some(op) => Some(Op::read(op).ok_or("an operator that is not known")?),
                    None => None,
                };
                let hint = if matches!(op, Some(Op::Shl | Op::Shr)) { NUMBERS } else { ty.clone() };
                let value = if op.is_none() { self.typed(value, &hint)? } else { self.expr(value, &hint)?.0 };
                (Node::Assign(op, Box::new(place), Box::new(value)), Type::Tuple(Vec::new()))
            }
            Expr::Range(from, to, closed) => {
                let hint = element(want);
                let (from, to, ty) = match (from, to) {
                    (Some(from), Some(to)) => {
                        let (from, to, ty) = self.pair(from, to, &hint)?;
                        (Some(Box::new(from)), Some(Box::new(to)), ty)
                    }
                    (Some(one), None) => {
                        let (node, ty) = self.expr(one, &hint)?;
                        (Some(Box::new(node)), None, ty)
                    }
                    (None, Some(one)) => {
                        let (node, ty) = self.expr(one, &hint)?;
                        (None, Some(Box::new(node)), ty)
                    }
                    (None, None) => (None, None, Type::Unknown),
                };
                (Node::Range(from, to, *closed), of("Range", ty))
            }
            Expr::Field(e, name) => {
                let (node, ty) = self.expr(e, &NUMBERS)?;
                let ty = match bare(&ty) {
                    Type::Tuple(all) => name.parse::<usize>().ok().and_then(|k| all.get(k).cloned()),
                    Type::Named(owner, _) => self.program.types.get(owner).filter(|d| !d.is_enum).and_then(|def| Some(def.variants[0].ty(def.variants[0].place(name)?))),
                    _ => None,
                };
                (Node::Field(Box::new(node), name.clone()), ty.unwrap_or(Type::Unknown))
            }
            Expr::Index(e, index) => {
                let (node, ty) = self.expr(e, &NUMBERS)?;
                let index_ty = if matches!(**index, Expr::Range(..)) { of("Range", named("usize")) } else { named("usize") };
                (Node::Index(Box::new(node), boxed(self.expr(index, &index_ty)?)), element(&ty))
            }
            Expr::Call(f, args) => return self.call(f, args, want),
            Expr::Method(on, name, generics, args) => return self.method(on, name, generics, args, want),
            Expr::Cast(e, ty) => {
                let ty = self.ty(ty);
                let (node, from) = self.expr(e, &NUMBERS)?;
                let num = number(&ty).ok_or("a cast to no number")?;
                // A literal has the type it is cast to, unless its own does not hold it.
                let node = match (node, sure(&from)) {
                    (Node::Const(Value::Int(n, Num::Any)), _) if num.holds(n) => Node::Const(Value::Int(n, num)),
                    (node, _) => Node::Cast(Box::new(node), num),
                };
                (node, ty)
            }
            Expr::Block(None, block) => return self.block_node(None, block, want),
            Expr::Block(label, block) => {
                let id = self.enter(label.clone(), want, false);
                let (node, _) = self.block_node(Some(id), block, want)?;
                self.loops.pop();
                (node, Type::Unknown)
            }
            Expr::If(condition, then, other) => {
                let depth = self.scope.len();
                let condition = boxed(self.expr(condition, &boolean)?);
                let (then, ty) = self.block_node(None, then, want)?;
                self.scope.truncate(depth);
                let Some(other) = other else { return Ok((Node::If(condition, Box::new(then), None), Type::Tuple(Vec::new()))) };
                let (other, second) = self.expr(other, if sure(&ty) { &ty } else { want })?;
                let ty = join(ty, second);
                (Node::If(condition, Box::new(then), Some(Box::new(other))), ty)
            }
            Expr::Let(pattern, on) => {
                let (on, ty) = self.expr(on, &NUMBERS)?;
                (Node::Matches(Box::new(on), self.pattern(pattern, &ty)?), boolean)
            }
            Expr::Matches(on, pattern, guard) => {
                let depth = self.scope.len();
                let (on, ty) = self.expr(on, &NUMBERS)?;
                let Some(guard) = guard else {
                    let found = Node::Matches(Box::new(on), self.pattern(pattern, &ty)?);
                    self.scope.truncate(depth);
                    return Ok((found, boolean));
                };
                let mut out = Vec::new();
                for pattern in pattern.each_alternative()? {
                    let pattern = self.pattern(&pattern, &ty)?;
                    let guard = self.expr(guard, &boolean)?.0;
                    self.scope.truncate(depth);
                    out.push((pattern, Some(guard), Node::Const(Value::Bool(true))));
                }
                out.push((Match::Any, None, Node::Const(Value::Bool(false))));
                (Node::Match(Box::new(on), out), boolean)
            }
            Expr::Match(on, arms) => {
                let (on, on_ty) = self.expr(on, &NUMBERS)?;
                let (mut out, mut ty) = (Vec::new(), None);
                for Arm { pattern, guard, body } in arms {
                    // Rust asks the guard of each alternative that fits, until it holds.
                    let each = if guard.is_some() { pattern.each_alternative()? } else { vec![pattern.clone()] };
                    for pattern in &each {
                        let depth = self.scope.len();
                        let pattern = self.pattern(pattern, &on_ty)?;
                        let guard = guard.as_ref().map(|g| self.expr(g, &boolean)).transpose()?.map(|(node, _)| node);
                        let (body, one) = self.expr(body, want)?;
                        self.scope.truncate(depth);
                        ty = Some(ty.map_or(one.clone(), |ty| join(ty, one)));
                        out.push((pattern, guard, body));
                    }
                }
                (Node::Match(Box::new(on), out), ty.unwrap_or(Type::Unknown))
            }
            Expr::While(label, condition, body) => {
                let depth = self.scope.len();
                let condition = condition.as_ref().map(|c| self.expr(c, &boolean)).transpose()?.map(boxed);
                let endless = condition.is_none();
                let id = self.enter(label.clone(), want, true);
                let body = boxed(self.block_node(None, body, &NUMBERS)?);
                self.loops.pop();
                self.scope.truncate(depth);
                (Node::Loop(id, condition, body), if endless { Type::Unknown } else { Type::Tuple(Vec::new()) })
            }
            Expr::For(label, pattern, over, body) => {
                let depth = self.scope.len();
                let (over, ty) = self.expr(over, &NUMBERS)?;
                let item = item_of(&ty);
                let pattern = self.pattern(pattern, &item)?;
                let id = self.enter(label.clone(), &NUMBERS, true);
                let body = boxed(self.block_node(None, body, &NUMBERS)?);
                self.loops.pop();
                self.scope.truncate(depth);
                (Node::For(id, pattern, Box::new(over), body), Type::Tuple(Vec::new()))
            }
            Expr::Break(label, value) => {
                let id = self.target(label)?;
                let want = self.loops.iter().find(|(_, k, _, _)| *k == id).map_or(Type::Unknown, |(_, _, ty, _)| ty.clone());
                let value = value.as_ref().map(|v| self.expr(v, &want)).transpose()?.map(boxed);
                (Node::Break(id, value), Type::Unknown)
            }
            Expr::Continue(label) => (Node::Continue(self.target(label)?), Type::Unknown),
            Expr::Return(value) => {
                let want = self.result.clone();
                let value = value.as_ref().map(|v| self.typed(v, &want)).transpose()?.map(Box::new);
                (Node::Return(value), Type::Unknown)
            }
            Expr::Try(e) => {
                let (node, ty) = self.expr(e, &NUMBERS)?;
                let ty = if let Type::Named(_, args) = bare(&ty) { args.first().cloned().unwrap_or(Type::Unknown) } else { Type::Unknown };
                (Node::Try(Box::new(node)), ty)
            }
            Expr::Closure { .. } => {
                let (node, _) = self.closure(expr, &[], &NUMBERS)?;
                (node, Type::Unknown)
            }
            Expr::Macro(name, args) => return self.invocation(name, args, want),
        })
    }

    fn enter(&mut self, label: Option<String>, want: &Type, is_loop: bool) -> u32 {
        self.next += 1;
        self.loops.push((label, self.next, want.clone(), is_loop));
        self.next
    }

    fn foreign(&self, path: &[String]) -> Option<(Arc<Def>, u32)> {
        let name = path.last()?;
        let (name, fields): (&str, &[&str]) = match name.trim_start_matches('_') {
            "Invariant" | "Transition" => ("Invariant", &["name", "holds"]),
            "LeadsTo" => ("LeadsTo", &["name", "p", "q", "within"]),
            "RefinementOf" => ("RefinementOf", &["name", "map", "init", "next"]),
            "Access" => ("Access", &["reads", "writes", "weak", "acquire", "release"]),
            _ => return None,
        };
        let fields = Fields::Named(fields.iter().map(|f| (f.to_string(), Type::Unknown)).collect());
        Some((Arc::new(Def { name: name.into(), is_enum: false, variants: vec![Variant { name: name.into(), fields, number: 0 }], default: None, prints: Prints::Derived }), 0))
    }

    fn path(&mut self, path: &[String]) -> Lowered {
        if let [name] = path {
            if let Some((slot, ty)) = self.local(name) {
                return Ok((Node::Local(slot), ty));
            }
        }
        if let Some((def, k)) = self.variant(path) {
            if def.variants[k as usize].len() == 0 {
                let ty = if matches!(def.name.as_str(), "Option") { of("Option", Type::Unknown) } else { named(&def.name) };
                return Ok((Node::Const(Value::data(def, k, Vec::new())), ty));
            }
            return Err("a variant that is used as a function".into());
        }
        if let Some(k) = self.constant(path) {
            return Ok((Node::Global(k), self.constants[k].clone()));
        }
        if let [.., ty, name] = path {
            if let Some(num) = Num::named(ty) {
                let (least, most, bits) = num.range();
                let value = match name.as_str() {
                    "MAX" if num != Num::U128 => Value::Int(most, num),
                    "MIN" => Value::Int(least, num),
                    "BITS" => return Ok((Node::Const(Value::Int(bits.into(), Num::U32)), named("u32"))),
                    _ => return Err(format!("`{ty}::{name}`")),
                };
                return Ok((Node::Const(value), named(ty)));
            }
        }
        if let Some(def) = self.structure(path).filter(|def| def.variants[0].len() == 0) {
            return Ok((Node::Const(Value::data(def.clone(), 0, Vec::new())), named(&def.name)));
        }
        if let Some(k) = self.function(path) {
            return Ok((Node::Const(Value::Function(k)), Type::Unknown));
        }
        if path.last().is_some_and(|name| name == "PhantomData") {
            return Ok((Node::Const(value::UNIT), Type::Tuple(Vec::new())));
        }
        if let [.., what, name] = path {
            if what == "What" {
                return Ok((Node::Const(Value::text(name)), named("str")));
            }
        }
        Err(format!("a name `{}`", path.join("::")))
    }

    /// The program's own function at a path.
    fn function(&self, path: &[String]) -> Option<usize> {
        let (name, before) = path.split_last()?;
        if let Some(ty) = before.last() {
            let ty = if ty == "Self" { self.own.as_deref()? } else { ty };
            if let Some(k) = self.program.method(ty, name) {
                return Some(k);
            }
            if let Some(k) = self.program.named.get(&path.join("::")) {
                return Some(*k);
            }
            let known = matches!(ty, "pid" | "loc" | "crate" | "super" | "self") || self.program.named.keys().any(|k| k.contains(&format!("{ty}::")));
            return known.then(|| self.program.named.get(name).copied()).flatten();
        }
        self.program.named.get(name).copied().or_else(|| ["pid", "loc"].iter().find_map(|m| self.program.named.get(&format!("{m}::{name}")).copied()))
    }

    fn arguments(&mut self, args: &[Expr], types: &[Type]) -> Read<Vec<Node>> {
        args.iter().enumerate().map(|(k, e)| match (e, types.get(k)) {
            (Expr::Closure { .. }, _) => Ok(self.closure(e, &[], &NUMBERS)?.0),
            (_, Some(ty)) => self.typed(e, ty),
            _ => Ok(self.expr(e, &NUMBERS)?.0),
        }).collect()
    }

    fn call(&mut self, f: &Expr, args: &[Expr], want: &Type) -> Lowered {
        let (path, generics) = match f {
            Expr::Path(path, generics) => (path.clone(), generics.clone()),
            Expr::Of(ty, name) => match self.ty(ty) {
                Type::Named(ty, generics) => (vec![ty, name.clone()], generics),
                _ => return Err("a type of no name".into()),
            },
            _ => {
                let (node, _) = self.expr(f, &NUMBERS)?;
                return Ok((Node::CallValue(Box::new(node), self.arguments(args, &[])?), Type::Unknown));
            }
        };
        if let [name] = &path[..] {
            if let Some((slot, _)) = self.local(name) {
                return Ok((Node::CallValue(Box::new(Node::Local(slot)), self.arguments(args, &[])?), Type::Unknown));
            }
        }
        if let Some((def, k)) = self.variant(&path).or_else(|| self.structure(&path).map(|def| (def, 0))) {
            let held = self.held(&def, k, want);
            let (mut nodes, mut found) = (Vec::new(), Vec::new());
            for (k, e) in args.iter().enumerate() {
                let ty = held.get(k).cloned().unwrap_or(Type::Unknown);
                let (node, one) = self.expr(e, &ty)?;
                nodes.push(if sure(&one) || ty == Type::Unknown { node } else { Node::Typed(Box::new(node), ty) });
                found.push(one);
            }
            let ty = match (def.name.as_str(), def.variants[k as usize].name.as_str()) {
                ("Option", _) => Type::Named("Option".into(), found),
                ("Result", _) if sure(want) => want.clone(),
                ("Result", "Ok") => Type::Named("Result".into(), vec![found.remove(0), Type::Unknown]),
                ("Result", _) => Type::Named("Result".into(), vec![Type::Unknown, found.remove(0)]),
                ("Outcome", _) => found.remove(0),
                _ => named(&def.name),
            };
            return Ok((Node::Data(def, k, nodes), ty));
        }
        if let Some(k) = self.function(&path) {
            let (types, result) = &self.signatures[k];
            return Ok((Node::Call(k, self.arguments(args, types)?), result.clone()));
        }
        let name = path.iter().rev().take(2).rev().cloned().collect::<Vec<_>>().join("::");
        if let ("array::from_fn", Type::Array(_, len), [made]) = (name.as_str(), want, args) {
            if !len.is_empty() {
                return self.expr(&Expr::Fill(Box::new(super::parse::length(len)?), Box::new(made.clone())), want);
            }
        }
        let same = |args: &[Type]| args.first().cloned().unwrap_or(Type::Unknown);
        let ty = match name.as_str() {
            "Default::default" => return Ok((Node::Default(want.clone()), want.clone())),
            "Box::new" => {
                let inner = if let Type::Named(name, args) = want { if name == "Box" { same(args) } else { Type::Unknown } } else { Type::Unknown };
                let Some(e @ Expr::Closure { .. }) = args.first() else { return self.expr(args.first().ok_or("an empty box")?, &inner) };
                // It outlives the function that makes it.
                let (Node::Closure(lambda, _), ty) = self.closure(e, &[], &NUMBERS)? else { return Err("a box of no closure".into()) };
                return Ok((Node::Closure(lambda, true), ty));
            }
            // An operator sees through a reference anyway.
            "ops::val" => return self.expr(args.first().ok_or("an operand")?, want),
            // A place that is read gives a value of its own.
            "Clone::clone" => {
                let of = args.first().ok_or("a copy of nothing")?;
                return self.expr(if let Expr::Ref(inner) = of { inner } else { of }, want);
            }
            "ops::add" | "ops::sub" | "ops::mul" | "ops::div" | "ops::rem" | "ops::shl" | "ops::shr" => {
                let op = match name.as_str() {
                    "ops::add" => Op::Add,
                    "ops::sub" => Op::Sub,
                    "ops::mul" => Op::Mul,
                    "ops::div" => Op::Div,
                    "ops::rem" => Op::Rem,
                    "ops::shl" => Op::Shl,
                    _ => Op::Shr,
                };
                let (left, right) = (args.first().ok_or("a one-sided operator")?, args.get(1).ok_or("a one-sided operator")?);
                if matches!(op, Op::Shl | Op::Shr) {
                    let (left, ty) = self.expr(left, want)?;
                    let (right, _) = self.expr(right, &NUMBERS)?;
                    return Ok((Node::Binary(op, Box::new(left), Box::new(right)), bare(&ty).clone()));
                }
                let (left, right, ty) = self.pair(left, right, want)?;
                return Ok((Node::Binary(op, Box::new(left), Box::new(right)), ty));
            }
            "ops::at" | "ops::at_mut" => {
                // `at(&w, i)` and `at_mut(&mut w, i)` both name the element `w[i]`: the reference
                // the function returns is taken back off at the one place it is called.
                let (container, index) = (args.first().ok_or("an index of nothing")?, args.get(1).ok_or("a one-sided index")?);
                let inner = match container {
                    crate::interpret::parse::Expr::Ref(inner) | crate::interpret::parse::Expr::Deref(inner) => inner,
                    _ => container,
                };
                let (container, ty) = self.expr(inner, want)?;
                let (index, _) = self.expr(index, &NUMBERS)?;
                let element = match &ty {
                    Type::Named(name, args) if name == "Vec" && !args.is_empty() => args[0].clone(),
                    Type::Array(elem, _) => (**elem).clone(),
                    Type::Ref(inner) => (**inner).clone(),
                    _ => Type::Unknown,
                };
                return Ok((Node::Ref(Box::new(Node::Index(Box::new(container), Box::new(index)))), Type::Ref(Box::new(element))));
            }
            "ops::neg" => {
                let (e, ty) = self.expr(args.first().ok_or("an operand")?, want)?;
                return Ok((Node::Minus(Box::new(e)), bare(&ty).clone()));
            }
            "check::fault" => {
                let message = self.expr(args.first().ok_or("an empty fault")?, &NUMBERS)?.0;
                return Ok((Node::Panic(Box::new(message)), Type::Unknown));
            }
            "mem::take" => {
                let (node, ty) = self.expr(args.first().ok_or("nothing to take")?, &NUMBERS)?;
                let ty = bare(&ty).clone();
                return Ok((Node::Known(name, Vec::new(), vec![node], ty.clone()), if sure(want) { want.clone() } else { ty }));
            }
            "mem::replace" | "mem::swap" => {
                let (node, ty) = self.expr(args.first().ok_or("nothing to replace")?, &NUMBERS)?;
                let inner = bare(&ty).clone();
                let hint = if name == "mem::swap" { ty } else { inner.clone() };
                let second = self.typed(args.get(1).ok_or("nothing to replace it with")?, &hint)?;
                return Ok((Node::Known(name, Vec::new(), vec![node, second], Type::Unknown), inner));
            }
            "cmp::min" | "cmp::max" => {
                let [left, right] = args else { return Err(name) };
                let (left, right, ty) = self.pair(left, right, want)?;
                return Ok((Node::Known(name, Vec::new(), vec![left, right], Type::Unknown), ty));
            }
            "Vec::new" | "VecDeque::new" | "BTreeSet::new" | "Vec::with_capacity" => {
                let first = name.split("::").next().unwrap_or_default();
                if sure(want) { want.clone() } else { Type::Named(first.into(), generics.clone()) }
            }
            "Pid::new" => named("Pid"),
            "Hb::new" => named("Hb"),
            "hb::report" => Type::Tuple(Vec::new()),
            "Sender::new" => named("Sender"),
            "String::new" | "String::from" => named("String"),
            "Net::new" | "Net::remembering" => named("Net"),
            "danger_rt::fine" | "danger_rt::splits_locks" | "danger_rt::quiet" | "audit::broken" | "audit::turned" => named("bool"),
            "audit::touch" => {
                let types = [named("usize"), named("bool"), named("u64")];
                return Ok((Node::Known(name, Vec::new(), self.arguments(args, &types)?, Type::Unknown), Type::Tuple(Vec::new())));
            }
            "audit::saw" => Type::Tuple(Vec::new()),
            "check::key_hasher" => named("StateHash"),
            "mem::size_of_val" => named("usize"),
            _ => match path.iter().rev().nth(1).and_then(|ty| Num::named(ty)) {
                Some(num) if path.last().is_some_and(|n| n == "from") => named(num.name()),
                Some(num) if path.last().is_some_and(|n| n == "try_from") => Type::Named("Result".into(), vec![named(num.name()), named("TryFromIntError")]),
                _ => return Err(format!("a function `{}`", path.join("::"))),
            },
        };
        let mut all = Vec::new();
        for (k, e) in args.iter().enumerate() {
            let hint = match name.as_str() {
                "Pid::new" | "Sender::new" | "Hb::new" | "Net::new" | "Net::remembering" | "Vec::with_capacity" => named("usize"),
                "audit::broken" | "audit::turned" => named("u32"),
                "audit::saw" if k == 0 => named("u64"),
                _ => Type::Unknown,
            };
            let (node, found) = self.expr(e, &hint)?;
            if name.ends_with("::from") && number(&ty).is_some() && !sure(&found) {
                return Err("`from` of a number whose type is not known".into());
            }
            all.push(node);
        }
        Ok((Node::Known(name, generics, all, ty.clone()), ty))
    }

    fn invocation(&mut self, name: &str, args: &[Expr], want: &Type) -> Lowered {
        let none = Type::Tuple(Vec::new());
        let message = |lower: &mut Self, args: &[Expr], or: &str| if args.is_empty() { Ok(Node::Const(Value::text(or))) } else { lower.format(args) };
        Ok(match name {
            "format" => (self.format(args)?, named("String")),
            "format_args" => (self.format(args)?, named("String")),
            "panic" => (Node::Panic(Box::new(message(self, args, "explicit panic")?)), Type::Unknown),
            "unreachable" => {
                let message = match args {
                    [] => Node::Const(Value::text("internal error: entered unreachable code")),
                    _ => Node::Format(vec![Piece::Text("internal error: entered unreachable code: ".into()), Piece::Value(self.format(args)?, false)]),
                };
                (Node::Panic(Box::new(message)), Type::Unknown)
            }
            "assert" => {
                let (condition, _) = self.expr(args.first().ok_or("an empty assert")?, &named("bool"))?;
                let message = self.format(&args[1..])?;
                (Node::If(Box::new(condition), Box::new(Node::Const(value::UNIT)), Some(Box::new(Node::Panic(Box::new(message))))), none)
            }
            "assert_eq" | "assert_ne" | "debug_assert_eq" => {
                let [left, right, rest @ ..] = args else { return Err("an assert of too little".into()) };
                let (left, right, _) = self.pair(left, right, &NUMBERS)?;
                let (op, sign) = if name == "assert_ne" { (Op::Ne, "!=") } else { (Op::Eq, "==") };
                let mut pieces = vec![Piece::Text(format!("assertion `left {sign} right` failed"))];
                if !rest.is_empty() {
                    pieces.extend([Piece::Text(": ".into()), Piece::Value(self.format(rest)?, false)]);
                }
                for (text, side) in [("\n  left: ", &args[0]), ("\n right: ", &args[1])] {
                    pieces.extend([Piece::Text(text.into()), Piece::Value(self.expr(side, &NUMBERS)?.0, true)]);
                }
                let failed = Node::Panic(Box::new(Node::Format(pieces)));
                (Node::If(Box::new(Node::Binary(op, Box::new(left), Box::new(right))), Box::new(Node::Const(value::UNIT)), Some(Box::new(failed))), none)
            }
            "vec" => {
                let (node, ty) = self.expr(args.first().ok_or("an empty macro")?, want)?;
                let node = match node {
                    Node::List(_, all) => Node::List(value::Shape::Vec, all),
                    Node::Repeat(_, value, count) => Node::Repeat(value::Shape::Vec, value, count),
                    _ => return Err("a `vec!` that is not known".into()),
                };
                (node, of("Vec", element(&ty)))
            }
            "cfg" => {
                let Some(Expr::Text(feature)) = args.first() else { return Err("a condition".into()) };
                (Node::Const(Value::Bool(self.program.features.contains(feature))), named("bool"))
            }
            "println" | "eprintln" | "print" | "eprint" => {
                let said = message(self, args, "")?;
                (Node::Block(None, vec![said, Node::Const(value::UNIT)]), none)
            }
            "emit" | "ask" => {
                let Some(Expr::Bool(nameable)) = args.first() else { return Err("a cell that is not known".into()) };
                let nodes = args[1..].iter().map(|e| Ok(self.expr(e, &NUMBERS)?.0)).collect::<Read<Vec<_>>>()?;
                (Node::Cell(*nameable, nodes), none)
            }
            _ => return Err(format!("a macro `{name}!`")),
        })
    }

    fn method(&mut self, on: &Expr, name: &str, generics: &[Type], args: &[Expr], want: &Type) -> Lowered {
        let hint = match name {
            "clone" | "min" | "max" | "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_sub" | "saturating_add" | "pow" | "abs" | "abs_diff" => want.clone(),
            _ => Type::Unknown,
        };
        let (on, ty) = self.expr(on, &hint)?;
        let own = bare(&ty).clone();
        if let ("downcast_ref", [wanted]) = (name, generics) {
            let node = Node::Known("downcast_ref".into(), vec![wanted.clone()], vec![on], Type::Unknown);
            return Ok((node, of("Option", Type::Ref(Box::new(wanted.clone())))));
        }
        if let Type::Named(owner, _) = &own {
            if let Some(k) = self.program.method(owner, name) {
                let (types, result) = &self.signatures[k];
                let mut nodes = vec![if matches!(types.first(), Some(Type::Ref(_))) { Node::Ref(Box::new(on)) } else { on }];
                nodes.extend(self.arguments(args, &types[1..])?);
                return Ok((Node::Call(k, nodes), result.clone()));
            }
        }
        let held = element(&own);
        let arg = |k: usize| if let Type::Named(_, args) = &own { args.get(k).cloned().unwrap_or(Type::Unknown) } else { Type::Unknown };
        let by_ref = |ty: &Type| Type::Ref(Box::new(ty.clone()));
        let is = |what: &str| matches!(&own, Type::Named(name, _) if name == what);
        let item = item_of(&ty);
        let params: Vec<Type> = match name {
            "map" | "filter_map" | "for_each" | "any" | "all" | "position" | "flat_map" | "take_while" | "find_map" | "is_some_and" | "is_ok_and" | "is_none_or" | "map_or" | "map_or_else" | "and_then"
                if is("Iter") || is("Range") || is("Option") || is("Result") =>
            {
                if name == "take_while" { vec![by_ref(&item)] } else if is("Option") || is("Result") { vec![arg(0)] } else { vec![item.clone()] }
            }
            "filter" | "find" | "max_by_key" | "min_by_key" | "skip_while" => vec![by_ref(&item)],
            "retain" | "sort_by_key" => vec![by_ref(&held)],
            "then" | "unwrap_or_else" => Vec::new(),
            "fold" => vec![want.clone(), item.clone()],
            _ => Vec::new(),
        };
        let argument = match name {
            "push" | "push_back" | "push_front" | "insert" | "unwrap_or" | "fill" => held.clone(),
            "contains" | "remove" if is("BTreeSet") || name == "contains" => by_ref(&held),
            "access" | "lock" | "unlock" if is("Hb") => named("usize"),
            "remove" | "swap" | "truncate" | "get" | "get_mut" | "nth" | "take" | "skip" | "step_by" | "choose" | "tick" | "swap_remove" | "split_off" => named("usize"),
            "pow" | "checked_pow" | "wrapping_shl" | "wrapping_shr" | "checked_shl" | "checked_shr" | "rotate_left" | "rotate_right" => named("u32"),
            "min" | "max" | "cmp" | "eq" | "ne" | "clamp" | "partial_cmp" | "extend" => own.clone(),
            "choose_range" => of("Range", held.clone()),
            "expect" => named("str"),
            _ if number(&own).is_some() => own.clone(),
            _ => Type::Unknown,
        };
        let mut nodes = Vec::new();
        let mut last = Type::Unknown;
        for (k, e) in args.iter().enumerate() {
            let hint = if name == "insert" && k == 0 && !is("BTreeSet") { named("usize") } else if name == "fold" && k == 0 || name == "map_or" && k == 0 { want.clone() } else { argument.clone() };
            let node = if matches!(e, Expr::Closure { .. }) {
                let (node, ty) = self.closure(e, &params, if matches!(name, "map_or" | "map_or_else" | "unwrap_or_else" | "fold" | "then") { want } else { &NUMBERS })?;
                last = ty;
                node
            } else {
                let (node, ty) = self.expr(e, &hint)?;
                if name == "map_or" || name == "fold" || name == "then_some" {
                    last = ty;
                }
                node
            };
            nodes.push(node);
        }
        let whole = |ty: Type| of("Iter", ty);
        let (optional, bare_item) = (|ty: Type| of("Option", ty), bare(&item).clone());
        let ty = match name {
            "len" | "count" | "index" | "capacity" => named("usize"),
            "count_ones" | "leading_zeros" | "trailing_zeros" | "count_zeros" => named("u32"),
            "is_empty" | "contains" | "is_some" | "is_none" | "is_ok" | "is_err" | "any" | "all" | "is_some_and" | "is_none_or" | "is_power_of_two" | "eq" | "ne" | "has_eligible" | "starts_with" => named("bool"),
            "insert" | "remove" if is("BTreeSet") => named("bool"),
            "remove" | "swap_remove" => held,
            "to_string" | "join" => named("String"),
            "clone" | "cloned" | "copied" if is("Option") || is("Iter") => match bare(&arg(0)) {
                inner if name != "clone" => of(if is("Option") { "Option" } else { "Iter" }, inner.clone()),
                _ => own.clone(),
            },
            "clone" | "to_owned" | "min" | "max" | "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_sub" | "saturating_add" | "saturating_mul" | "pow" | "abs" | "abs_diff" | "next_power_of_two" | "rem_euclid"
            | "div_ceil" | "clamp" | "isqrt" | "div_euclid" | "wrapping_shl" | "wrapping_shr"
                if !is("Iter") && !is("Range") =>
            {
                own.clone()
            }
            "min" | "max" | "next" | "nth" | "last" | "find" | "next_back" => optional(item),
            "checked_add" | "checked_sub" | "checked_mul" | "checked_div" | "checked_rem" | "checked_pow" | "checked_shl" | "checked_shr" => optional(own.clone()),
            "position" => optional(named("usize")),
            "iter" | "iter_mut" | "into_iter" | "drain" | "messages" | "chars" => whole(item),
            "filter" if is("Option") => own.clone(),
            "rev" | "filter" | "take" | "skip" | "step_by" | "take_while" | "chain" | "skip_while" if is("Iter") || is("Range") => whole(item),
            "enumerate" => whole(Type::Tuple(vec![named("usize"), item])),
            "zip" => whole(Type::Tuple(vec![item, Type::Unknown])),
            "map" if is("Iter") || is("Range") => whole(last),
            "map" | "and_then" if is("Option") => if name == "map" { optional(last) } else { last },
            "map_or" | "map_or_else" | "fold" => last,
            "then" | "then_some" => optional(last),
            "sum" | "product" => match generics.first() {
                Some(ty) => self.ty(ty),
                None if sure(want) => want.clone(),
                None => bare_item,
            },
            "collect" => match generics.first().map(|ty| self.ty(ty)) {
                Some(Type::Named(name, args)) if matches!(args.first(), Some(Type::Unknown) | None) => Type::Named(name, vec![item]),
                Some(ty) => ty,
                None => want.clone(),
            },
            "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "unwrap_or_default" => arg(0),
            "ok" => optional(arg(0)),
            "err" => optional(arg(1)),
            "first" | "last_mut" | "front" | "back" | "get" => optional(by_ref(&held)),
            "pop" | "pop_front" | "pop_back" | "pop_first" => optional(held),
            "as_ref" | "as_mut" | "as_deref" => optional(by_ref(&arg(0))),
            "choose" => named("usize"),
            "access" if is("Hb") => optional(named("usize")),
            "choose_range" => {
                let ty = nodes.first().map(|_| Type::Unknown).unwrap_or(Type::Unknown);
                if sure(want) { want.clone() } else { ty }
            }
            _ => Type::Unknown,
        };
        // What `collect` makes depends on the type that is asked for.
        let asked = if matches!(name, "collect" | "sum" | "product" | "unwrap_or_default" | "take" | "choose_range") { ty.clone() } else { Type::Unknown };
        Ok((Node::Method(Box::new(on), name.to_string(), nodes, asked), ty))
    }
}

/// What a loop over a value of this type gives.
fn item_of(ty: &Type) -> Type {
    match ty {
        Type::Ref(inner) => match &**inner {
            Type::Ref(_) => item_of(inner),
            Type::Named(name, _) if name == "Iter" || name == "Range" => element(inner),
            inner => match element(inner) {
                Type::Unknown => Type::Unknown,
                item => Type::Ref(Box::new(item)),
            },
        },
        ty => element(ty),
    }
}

fn join(first: Type, second: Type) -> Type {
    if sure(&first) { first } else { second }
}

/// Makes a pattern bind another local.
fn rebind(m: &mut Match, from: usize, to: usize) {
    match m {
        Match::Bind(slot, _, inner) => {
            if *slot == from {
                *slot = to;
            }
            inner.iter_mut().for_each(|m| rebind(m, from, to));
        }
        Match::Variant(_, _, all) => all.iter_mut().for_each(|(_, m)| rebind(m, from, to)),
        Match::Tuple(all, _) | Match::Slice(all, _) | Match::Or(all) => all.iter_mut().for_each(|m| rebind(m, from, to)),
        Match::Ref(m) => rebind(m, from, to),
        Match::Any | Match::Equal(_) | Match::Within(..) => {}
    }
}
