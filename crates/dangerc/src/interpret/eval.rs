//! Runs the functions of a program. Whatever it is not sure of ends the run with [`Flow::Stop`], and the
//! caller compiles the program instead.

use std::hash::Hasher as _;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::sync::OnceLock;

use danger_rt::hb::{Access, Hb};
use danger_rt::{Net, Oracle};

use super::lower::{Match, Node, Op, Piece, Program};
use super::parse::Type;
use super::value::{self, taken, Def, Iter, Num, Parts, Place, Shape, Value, UNIT};

pub enum Flow {
    Break(u32, Value),
    Continue(u32),
    Return(Value),
    /// The program panics with this message.
    Panic(String),
    /// The interpreter gives up, and why.
    Stop(String),
}

pub type Run<T> = Result<T, Flow>;

fn stop<T>(why: impl Into<String>) -> Run<T> {
    Err(Flow::Stop(why.into()))
}

fn panics<T>(message: impl Into<String>) -> Run<T> {
    Err(Flow::Panic(message.into()))
}

/// A cell of the audit, as the program names it.
pub struct Named {
    pub nameable: bool,
    pub parts: Vec<Value>,
}

/// A program, and the constants it has worked out.
pub struct Loaded {
    pub program: Program,
    constants: Vec<OnceLock<Value>>,
    /// The function that asks whether a state is the first one, and the first one.
    asks_first: Option<usize>,
    first: OnceLock<Value>,
}

impl Loaded {
    pub fn new(program: Program) -> Result<Self, String> {
        let constants = program.globals.iter().map(|_| OnceLock::new()).collect();
        let asks_first = program.named.get("__is_initial").copied();
        Ok(Loaded { program, constants, asks_first, first: OnceLock::new() })
    }
}

/// The nodes that one call from outside may run. The checker bounds each step in its own way, too.
const FUEL: u64 = 20_000_000;
/// How deep calls may nest.
const DEPTH: usize = 200;
/// The most values that an iterator is laid out as.
const LAID_OUT: i128 = 100_000;

pub struct Machine<'p, 'o> {
    loaded: &'p Loaded,
    pub slots: Vec<Value>,
    base: usize,
    frame: usize,
    depth: usize,
    fuel: u64,
    pub oracle: Option<&'o mut Oracle>,
    /// What the program hashed, in order.
    pub hashed: Vec<Value>,
    pub cells: Vec<Named>,
    /// Whether `cells` needs the names, and not only the values.
    pub names_cells: bool,
}

fn whole(p: Option<Place>) -> Run<Place> {
    p.map_or_else(|| stop("a value that is nested too deep"), Ok)
}

fn unify(a: Num, b: Num) -> Run<Num> {
    match (a, b) {
        (a, b) if a == b => Ok(a),
        (Num::Any, n) | (n, Num::Any) => Ok(n),
        _ => stop(format!("numbers of two types, {} and {}", a.name(), b.name())),
    }
}

/// The value that `n` has as a number of type `num` when only its lowest bits are kept.
fn wrapped(n: i128, num: Num) -> Run<Value> {
    let (least, _, bits) = num.range();
    if num.holds(n) && num != Num::Any {
        return Ok(Value::Int(n, num));
    }
    if bits == 0 || bits == 128 {
        return stop("a number that wraps in 128 bits");
    }
    let kept = n & ((1i128 << bits) - 1);
    Ok(Value::Int(if least < 0 && kept >> (bits - 1) != 0 { kept - (1i128 << bits) } else { kept }, num))
}

/// The value that arithmetic has, or none if it overflows.
fn math(op: Op, a: i128, b: i128, num: Num) -> Run<Option<i128>> {
    let exact = match op {
        Op::Add => a.checked_add(b),
        Op::Sub => a.checked_sub(b),
        Op::Mul => a.checked_mul(b),
        Op::Div => a.checked_div(b),
        // The quotient does not fit, which rustc checks for the remainder too.
        Op::Rem if b == -1 && a == num.range().0 && num != Num::Any => return Ok(None),
        Op::Rem => a.checked_rem(b),
        Op::BitAnd => Some(a & b),
        Op::BitOr => Some(a | b),
        Op::BitXor => Some(a ^ b),
        _ => return stop("an operator that takes no numbers"),
    };
    let Some(n) = exact else { return stop("arithmetic past 128 bits") };
    if num == Num::Any && !num.holds(n) {
        return stop("arithmetic on numbers whose type is not known");
    }
    if num == Num::U128 && n == i128::MAX {
        return stop("arithmetic past 128 bits");
    }
    Ok(num.holds(n).then_some(n))
}

fn overflow<T>(op: Op) -> Run<T> {
    let name = match op {
        Op::Add => "add",
        Op::Sub => "subtract",
        Op::Mul => "multiply",
        Op::Div => "divide",
        Op::Shl => "shift left",
        Op::Shr => "shift right",
        _ => "calculate the remainder",
    };
    panics(format!("attempt to {name} with overflow"))
}

fn shift(op: Op, a: i128, by: i128, num: Num) -> Run<Value> {
    let (_, _, bits) = num.range();
    if num == Num::Any {
        // Every type has this many bits, and any that has no more panics at a longer shift.
        let n = if (0..8).contains(&by) { if op == Op::Shl { a << by } else { a >> by } } else { i128::MAX };
        return if num.holds(n) { Ok(Value::Int(n, num)) } else { stop("a shift of a number whose type is not known") };
    }
    if by < 0 || by >= bits.into() {
        return overflow(op);
    }
    if op == Op::Shr {
        return Ok(Value::Int(a >> by, num));
    }
    if by >= 64 || a.unsigned_abs() > u64::MAX.into() {
        return stop("a shift past 128 bits");
    }
    if a > 0 && a.leading_zeros() as i128 <= by + 1 {
        return stop("a shift past 128 bits");
    }
    wrapped(a << by, num)
}

pub fn binary(op: Op, a: &Value, b: &Value) -> Run<Value> {
    if op.compares() {
        let order = match (a, b) {
            (Value::Int(_, m), Value::Int(_, n)) => {
                unify(*m, *n)?;
                a.cmp(b)
            }
            (Value::Closure(..) | Value::Iter(_) | Value::Outside | Value::Function(_), _) => return stop("a comparison of what has no order"),
            _ if matches!(op, Op::Eq | Op::Ne) => if a == b { Ordering::Equal } else { Ordering::Less },
            _ => a.cmp(b),
        };
        return Ok(Value::Bool(match op {
            Op::Eq => order == Ordering::Equal,
            Op::Ne => order != Ordering::Equal,
            Op::Lt => order == Ordering::Less,
            Op::Le => order != Ordering::Greater,
            Op::Gt => order == Ordering::Greater,
            _ => order != Ordering::Less,
        }));
    }
    match (a, b) {
        (Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(match op {
            Op::BitAnd => a & b,
            Op::BitOr => a | b,
            Op::BitXor => a ^ b,
            _ => return stop("arithmetic on truth values"),
        })),
        (Value::Int(a, m), Value::Int(b, _)) if matches!(op, Op::Shl | Op::Shr) => shift(op, *a, *b, *m),
        (Value::Int(a, m), Value::Int(b, n)) => {
            let num = unify(*m, *n)?;
            if *b == 0 && op == Op::Div {
                return panics("attempt to divide by zero");
            }
            if *b == 0 && op == Op::Rem {
                return panics("attempt to calculate the remainder with a divisor of zero");
            }
            match math(op, *a, *b, num)? {
                Some(n) => Ok(Value::Int(n, num)),
                None => overflow(op),
            }
        }
        _ => stop("an operator on values that are no numbers"),
    }
}

/// The value with the type that the program gives it.
fn typed(value: Value, ty: &Type) -> Run<Value> {
    let each = |all: Parts, ty: &Type| taken(all).into_iter().map(|v| typed(v, ty)).collect::<Run<Vec<_>>>();
    Ok(match (value, ty) {
        (Value::Int(n, from), Type::Named(name, _)) => match Num::named(name) {
            Some(num) if from == num => Value::Int(n, num),
            Some(num) if from == Num::Any && num.holds(n) => Value::Int(n, num),
            Some(_) => return stop("a number of another type"),
            None => Value::Int(n, from),
        },
        (Value::Tuple(all), Type::Tuple(types)) if all.len() == types.len() => Value::tuple(taken(all).into_iter().zip(types).map(|(v, ty)| typed(v, ty)).collect::<Run<_>>()?),
        (Value::List(shape, all), Type::Array(inner, _)) => Value::list(shape, each(all, inner)?),
        (Value::List(shape, all), Type::Named(_, args)) if args.len() == 1 => Value::list(shape, each(all, &args[0])?),
        (Value::Data(def, k, all), Type::Named(name, args)) if def.name == *name && matches!(name.as_str(), "Option" | "Result") => {
            let at = if name == "Option" { 0 } else { k as usize };
            let all = match args.get(at) {
                Some(ty) => each(all, ty)?,
                None => taken(all),
            };
            Value::data(def, k, all)
        }
        (value, Type::Named(name, args)) if name == "Box" && args.len() == 1 => typed(value, &args[0])?,
        (value, _) => value,
    })
}

impl<'p, 'o> Machine<'p, 'o> {
    pub fn new(loaded: &'p Loaded, oracle: Option<&'o mut Oracle>) -> Self {
        Machine { loaded, slots: Vec::new(), base: 0, frame: 0, depth: 0, fuel: FUEL, oracle, hashed: Vec::new(), cells: Vec::new(), names_cells: true }
    }

    /// Keeps a value for the rest of the running function.
    pub fn keep(&mut self, value: Value) -> Place {
        self.slots.push(value);
        Place::slot(self.slots.len() - 1)
    }

    pub fn at(&self, p: &Place) -> Run<&Value> {
        let mut v = &self.slots[p.slot as usize];
        for step in p.path() {
            match v.parts().get(*step as usize) {
                Some(next) => v = next,
                None => return stop("a place that is gone"),
            }
        }
        Ok(v)
    }

    fn at_mut(&mut self, p: &Place) -> Run<&mut Value> {
        let mut v = &mut self.slots[p.slot as usize];
        for step in p.path() {
            match v.parts_mut().and_then(|all| all.get_mut(*step as usize)) {
                Some(next) => v = next,
                None => return stop("a place that is gone"),
            }
        }
        Ok(v)
    }

    fn follow(&self, mut p: Place) -> Run<Place> {
        while let Value::Ref(to) = self.at(&p)? {
            p = *to;
        }
        Ok(p)
    }

    /// The value with copies of what its references lead to.
    pub fn own(&self, value: Value) -> Run<Value> {
        self.leaving(value, 0)
    }

    /// The value with copies of what it refers to in the slots from `gone` on.
    fn leaving(&self, value: Value, gone: usize) -> Run<Value> {
        fn refers(v: &Value, gone: usize) -> bool {
            matches!(v, Value::Ref(p) if p.slot as usize >= gone) || v.parts().iter().any(|v| refers(v, gone))
        }
        if !refers(&value, gone) {
            return Ok(value);
        }
        let each = |all: Parts| taken(all).into_iter().map(|v| self.leaving(v, gone)).collect::<Run<Vec<_>>>();
        Ok(match value {
            Value::Ref(p) => self.leaving(self.at(&p)?.clone(), gone)?,
            Value::Tuple(all) => Value::tuple(each(all)?),
            Value::List(shape, all) => Value::list(shape, each(all)?),
            Value::Data(def, k, all) => Value::data(def, k, each(all)?),
            value => value,
        })
    }

    fn owned(&mut self, node: &'p Node) -> Run<Value> {
        let value = self.eval(node)?;
        self.own(value)
    }

    fn truth(&mut self, node: &'p Node) -> Run<bool> {
        match self.eval(node)? {
            Value::Bool(b) => Ok(b),
            v => match self.own(v)? {
                Value::Bool(b) => Ok(b),
                _ => stop("a condition that is no truth value"),
            },
        }
    }

    fn int(value: &Value) -> Run<i128> {
        if let Value::Int(n, _) = value { Ok(*n) } else { stop("a value that is no number") }
    }

    fn count(value: &Value) -> Run<usize> {
        usize::try_from(Self::int(value)?).map_or_else(|_| stop("a number that is no size"), Ok)
    }

    fn global(&mut self, k: usize) -> Run<Value> {
        let loaded = self.loaded;
        if let Some(value) = loaded.constants[k].get() {
            return Ok(value.clone());
        }
        self.depth += 1;
        if self.depth > DEPTH {
            return stop("a constant that needs itself");
        }
        let value = self.eval(&loaded.program.globals[k].1)?;
        self.depth -= 1;
        Ok(loaded.constants[k].get_or_init(|| value).clone())
    }

    pub fn call(&mut self, k: usize, args: Vec<Value>) -> Run<Value> {
        let loaded = self.loaded;
        if loaded.asks_first == Some(k) {
            let first = match (loaded.first.get(), loaded.program.method("__TheModel", "init")) {
                (Some(first), _) => first,
                (None, Some(init)) => {
                    let first = self.call(init, Vec::new())?;
                    loaded.first.get_or_init(|| first)
                }
                _ => return stop("a program without a first state"),
            };
            let state = args.into_iter().next().map_or_else(|| stop("no state"), |v| self.own(v))?;
            return Ok(Value::Bool(state == *first));
        }
        let routine = &loaded.program.routines[k];
        if routine.params.len() != args.len() {
            return stop(format!("a call of `{}`", routine.name));
        }
        let before = (self.base, self.frame, self.slots.len());
        self.depth += 1;
        if self.depth > DEPTH {
            return stop("calls that nest too deep");
        }
        self.base = self.slots.len();
        self.frame = routine.frame;
        self.slots.resize(self.base + routine.frame, UNIT);
        for ((pattern, ty), arg) in routine.params.iter().zip(&routine.types).zip(args) {
            let arg = typed(arg, ty)?;
            let place = self.keep(arg);
            if !self.fits(pattern, place, false)? {
                return stop("a parameter that does not match");
            }
        }
        let value = match self.eval(&routine.body) {
            Ok(value) | Err(Flow::Return(value)) => value,
            Err(other) => return Err(other),
        };
        let value = match value {
            Value::Closure(k, at, None) if at.0 >= before.2 => Value::Closure(k, at, Some(self.snapshot())),
            Value::Iter(_) => return stop("an iterator that leaves its function"),
            value => self.leaving(value, before.2)?,
        };
        let value = typed(value, &routine.result)?;
        self.slots.truncate(before.2);
        self.depth -= 1;
        (self.base, self.frame) = (before.0, before.1);
        Ok(value)
    }

    fn snapshot(&self) -> std::sync::Arc<Vec<Value>> {
        std::sync::Arc::new(self.slots[self.base..self.base + self.frame].to_vec())
    }

    /// Calls a closure or a function that the program holds as a value.
    pub fn apply(&mut self, f: &Value, args: Vec<Value>) -> Run<Value> {
        let (lambda, base, held) = match f {
            Value::Function(k) => return self.call(*k, args),
            Value::Closure(k, base, held) => (&self.loaded.program.lambdas[*k], *base, held.clone()),
            Value::Ref(p) => {
                let f = self.at(&self.follow(*p)?)?.clone();
                return self.apply(&f, args);
            }
            _ => return stop("a call of what is no function"),
        };
        if lambda.params.len() != args.len() {
            return stop("a closure with other parameters");
        }
        let before = (self.base, self.frame, self.slots.len());
        match &held {
            Some(held) => {
                self.base = self.slots.len();
                self.frame = held.len();
                self.slots.extend(held.iter().cloned());
            }
            None => (self.base, self.frame) = base,
        }
        let held = held.map(|held| (self.base, held));
        for (pattern, arg) in lambda.params.iter().zip(args) {
            let place = self.keep(arg);
            if !self.fits(pattern, place, false)? {
                return stop("a parameter that does not match");
            }
        }
        let value = match self.eval(&lambda.body) {
            Ok(value) => value,
            Err(Flow::Return(_)) => return stop("a `return` in a closure"),
            Err(other) => return Err(other),
        };
        // What such a closure captured is its own from call to call, and here each call starts anew.
        if let Some((base, held)) = held {
            let same = held.iter().zip(&self.slots[base..]).take(lambda.captures).all(|(was, now)| !matches!(was, Value::Iter(_)) && was == now);
            if !same {
                return stop("a closure that changes what it captured");
            }
        }
        let value = match value {
            Value::Iter(_) => value,
            value => self.leaving(value, before.2)?,
        };
        if !matches!(value, Value::Iter(_)) {
            self.slots.truncate(before.2);
        }
        (self.base, self.frame) = (before.0, before.1);
        Ok(value)
    }

    /// Whether a pattern matches what is at a place. `through` is set once a reference was followed, and
    /// then names are bound to references.
    fn fits(&mut self, pattern: &Match, p: Place, through: bool) -> Run<bool> {
        let (p, through) = match pattern {
            Match::Any | Match::Bind(..) | Match::Ref(_) | Match::Or(_) => (p, through),
            _ => {
                let to = self.follow(p)?;
                let to = if matches!(self.at(&to)?, Value::Data(def, _, _) if def.prints == value::Prints::Inside && def.name == "Outcome") { whole(to.then(0))? } else { to };
                (to, through || to != p)
            }
        };
        match pattern {
            Match::Any => Ok(true),
            Match::Bind(slot, by_ref, inner) => {
                if let Some(inner) = inner {
                    if !self.fits(inner, p, through)? {
                        return Ok(false);
                    }
                }
                let value = match self.at(&p)? {
                    v @ Value::Ref(_) => v.clone(),
                    _ if through || *by_ref => Value::Ref(p),
                    v => v.clone(),
                };
                let at = self.base + slot;
                self.slots[at] = value;
                Ok(true)
            }
            Match::Equal(value) => Ok(*value == *self.at(&p)?),
            Match::Within(from, to, closed) => {
                let n = match self.at(&p)? {
                    Value::Int(n, _) => *n,
                    _ => return stop("a range pattern on no number"),
                };
                Ok(from.is_none_or(|from| from <= n) && to.is_none_or(|to| if *closed { n <= to } else { n < to }))
            }
            Match::Variant(def, k, fields) => {
                match self.at(&p)? {
                    Value::Data(own, at, _) if own.name == def.name => {
                        if at != k {
                            return Ok(false);
                        }
                    }
                    _ => return stop(format!("a pattern of `{}` on another value", def.name)),
                }
                for (at, inner) in fields {
                    if !self.fits(inner, whole(p.then(*at))?, through)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Match::Tuple(all, rest) | Match::Slice(all, rest) => {
                let len = self.at(&p)?.parts().len();
                if all.len() > len || rest.is_none() && all.len() != len {
                    return if matches!(pattern, Match::Slice(..)) { Ok(false) } else { stop("a tuple of another length") };
                }
                for (k, inner) in all.iter().enumerate() {
                    let at = if rest.is_some_and(|r| k >= r) { len + k - all.len() } else { k };
                    if !self.fits(inner, whole(p.then(at))?, through)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Match::Or(all) => {
                for one in all {
                    if self.fits(one, p, through)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Match::Ref(inner) => match self.at(&p)? {
                Value::Ref(to) => {
                    let to = *to;
                    self.fits(inner, to, false)
                }
                // A copy was passed where the program passes a reference.
                _ => self.fits(inner, p, false),
            },
        }
    }

    /// Writes `value` to the place that `to` names, and not to a copy made for the evaluation.
    fn store(&mut self, to: &'p Node, value: Value) -> Run<()> {
        let edge = self.slots.len();
        let p = self.place(to)?;
        if p.slot as usize >= edge {
            return stop("an assignment to what is no place");
        }
        *self.at_mut(&p)? = value;
        Ok(())
    }

    fn place(&mut self, node: &'p Node) -> Run<Place> {
        match node {
            Node::Local(k) => Ok(Place::slot(self.base + k)),
            Node::Field(on, name) => {
                let p = self.place(on)?;
                let p = self.follow(p)?;
                let step = match self.at(&p)? {
                    Value::Data(def, k, _) => def.variants[*k as usize].place(name),
                    Value::Tuple(all) => name.parse().ok().filter(|k| *k < all.len()),
                    Value::Net(net) if name == "boxes" => {
                        let boxes = net.boxes.iter().map(|one| Value::list(Shape::Vec, one.iter().map(|(from, m)| Value::tuple(vec![Value::usize(*from), m.clone()])).collect()));
                        let boxes = Value::list(Shape::Vec, boxes.collect());
                        return Ok(self.keep(boxes));
                    }
                    _ => None,
                };
                match step {
                    Some(step) => whole(p.then(step)),
                    None => stop(format!("a field `{name}`")),
                }
            }
            Node::Index(on, index) => {
                let p = self.place(on)?;
                let p = self.follow(p)?;
                let index = self.owned(index)?;
                let len = match self.at(&p)? {
                    Value::List(shape, all) if *shape != Shape::Set => all.len(),
                    _ => return stop("an index into what is no list"),
                };
                if let Value::Range(from, to, closed) = index {
                    let (from, to) = self.bounds(&from, &to, closed, len)?;
                    let part = self.at(&p)?.parts()[from..to].to_vec();
                    return Ok(self.keep(Value::list(Shape::Vec, part)));
                }
                let k = Self::int(&index)?;
                if k < 0 || k >= len as i128 {
                    return panics(format!("index out of bounds: the len is {len} but the index is {k}"));
                }
                whole(p.then(k as usize))
            }
            Node::Deref(on) => {
                let p = self.place(on)?;
                match self.at(&p)? {
                    Value::Ref(to) => Ok(*to),
                    _ => Ok(p),
                }
            }
            _ => {
                let value = self.eval(node)?;
                Ok(self.keep(value))
            }
        }
    }

    fn bounds(&self, from: &Option<Box<Value>>, to: &Option<Box<Value>>, closed: bool, len: usize) -> Run<(usize, usize)> {
        let from = from.as_ref().map_or(Ok(0), |v| Self::count(v))?;
        let to = to.as_ref().map_or(Ok(len), |v| Ok(Self::count(v)? + usize::from(closed)))?;
        if from > to {
            return panics(format!("slice index starts at {from} but ends at {to}"));
        }
        if to > len {
            return panics(format!("range end index {to} out of range for slice of length {len}"));
        }
        Ok((from, to))
    }

    fn list(&mut self, nodes: &'p [Node]) -> Run<Vec<Value>> {
        nodes.iter().map(|n| self.eval(n)).collect()
    }

    pub fn text(&self, value: &Value, debug: bool) -> Run<String> {
        let mut out = String::new();
        match self.own(value.clone())?.show(&mut out, debug) {
            Ok(()) => Ok(out),
            Err(_) => stop("a value that does not print"),
        }
    }

    fn eval(&mut self, node: &'p Node) -> Run<Value> {
        self.fuel -= 1;
        if self.fuel == 0 {
            return stop("a run that is too long to interpret");
        }
        Ok(match node {
            Node::Const(value) => value.clone(),
            Node::Local(k) => self.slots[self.base + k].clone(),
            Node::Global(k) => self.global(*k)?,
            // `&mut list[..]` must reach the list: a copy of the part would take writes that
            // the list never sees. A reference to a smaller part is left to rustc.
            Node::Ref(on) => match on.as_ref() {
                Node::Index(list, k) if matches!(**k, Node::Range(None, None, false)) => {
                    let p = self.place(list)?;
                    Value::Ref(self.follow(p)?)
                }
                Node::Index(_, k) if matches!(**k, Node::Range(..)) => return stop("a reference to a part of a list"),
                _ => Value::Ref(self.place(on)?),
            },
            Node::Deref(_) | Node::Field(..) | Node::Index(..) => {
                let p = self.place(node)?;
                self.at(&p)?.clone()
            }
            Node::Tuple(all) => Value::tuple(self.list(all)?),
            Node::List(shape, all) => Value::list(*shape, self.list(all)?),
            Node::Repeat(shape, value, count) => {
                let value = self.eval(value)?;
                let count = self.owned(count)?;
                Value::list(*shape, vec![value; Self::count(&count)?])
            }
            Node::Fill(len, made) => {
                let len = self.owned(len)?;
                let made = self.eval(made)?;
                let mut all = Vec::new();
                for k in 0..Self::count(&len)? {
                    all.push(self.apply(&made, vec![Value::usize(k)])?);
                }
                Value::list(Shape::Array, all)
            }
            Node::Data(def, k, all) => Value::data(def.clone(), *k, self.list(all)?),
            Node::Update(rest, fields) => {
                let mut values = Vec::new();
                for (at, node) in fields {
                    values.push((*at, self.eval(node)?));
                }
                let mut whole = self.owned(rest)?;
                for (at, value) in values {
                    match whole.parts_mut().and_then(|all| all.get_mut(at)) {
                        Some(field) => *field = value,
                        None => return stop("a struct without that field"),
                    }
                }
                whole
            }
            Node::Not(on) => match self.owned(on)? {
                Value::Bool(b) => Value::Bool(!b),
                Value::Int(n, num) if num != Num::Any && num != Num::U128 => {
                    let (least, most, _) = num.range();
                    Value::Int(if least < 0 { !n } else { most - n }, num)
                }
                _ => return stop("`!` of a value whose type is not known"),
            },
            Node::Minus(on) => match self.owned(on)? {
                Value::Int(n, Num::Any) if (-127..=127).contains(&n) => Value::Int(-n, Num::Any),
                Value::Int(n, num) if num != Num::Any => {
                    match n.checked_neg() {
                        Some(n) if num.holds(n) => Value::Int(n, num),
                        _ => return panics("attempt to negate with overflow"),
                    }
                }
                _ => return stop("`-` of a value whose type is not known"),
            },
            Node::Binary(op, a, b) => {
                let a = self.owned(a)?;
                let b = self.owned(b)?;
                binary(*op, &a, &b)?
            }
            Node::And(a, b) => Value::Bool(self.truth(a)? && self.truth(b)?),
            Node::Or(a, b) => Value::Bool(self.truth(a)? || self.truth(b)?),
            Node::Assign(None, to, value) if matches!(&**to, Node::Field(_, name) if name == "spurious") => {
                let spurious = self.truth(value)?;
                self.oracle()?.spurious = spurious;
                UNIT
            }
            Node::Assign(op, to, value) => {
                if let (None, Node::Default(ty)) = (op, &**value) {
                    let p = self.place(to)?;
                    let blank = match self.default_of(ty) {
                        Err(Flow::Stop(_)) => {
                            let now = self.at(&p)?.clone();
                            self.default_like(&now)?
                        }
                        blank => blank?,
                    };
                    *self.at_mut(&p)? = blank;
                    return Ok(UNIT);
                }
                let value = self.eval(value)?;
                if let (None, Node::Tuple(places)) = (op, &**to) {
                    let Value::Tuple(parts) = self.own(value)? else { return stop("parts of what is no tuple") };
                    for (to, part) in places.iter().zip(taken(parts)) {
                        self.store(to, part)?;
                    }
                    return Ok(UNIT);
                }
                let Some(op) = op else {
                    self.store(to, value)?;
                    return Ok(UNIT);
                };
                let edge = self.slots.len();
                let p = self.place(to)?;
                let (value, now) = (self.own(value)?, self.own(self.at(&p)?.clone())?);
                let value = binary(*op, &now, &value)?;
                let to = self.follow(p)?;
                if to.slot as usize >= edge {
                    return stop("an assignment to what is no place");
                }
                *self.at_mut(&to)? = value;
                UNIT
            }
            Node::Range(from, to, closed) => {
                let mut end = |n: &'p Option<Box<Node>>| n.as_ref().map(|n| self.owned(n).map(Box::new)).transpose();
                Value::Range(end(from)?, end(to)?, *closed)
            }
            Node::Call(k, args) => {
                let args = self.list(args)?;
                self.call(*k, args)?
            }
            Node::Known(name, types, args, ty) => self.known(name, types, args, ty)?,
            Node::CallValue(f, args) => {
                let f = self.eval(f)?;
                let args = self.list(args)?;
                self.apply(&f, args)?
            }
            Node::Method(on, name, args, asked) => self.method(on, name, args, asked)?,
            Node::Cast(on, num) => match self.owned(on)? {
                Value::Int(n, Num::Any) if !num.holds(n) => return stop("a cast of a number whose type is not known"),
                Value::Int(n, _) => wrapped(n, *num)?,
                Value::Bool(b) => Value::Int(b.into(), *num),
                Value::Char(c) => wrapped(u32::from(c).into(), *num)?,
                Value::Data(def, k, all) if def.is_enum && all.is_empty() => wrapped(def.variants[k as usize].number, *num)?,
                _ => return stop("a cast of what is no number"),
            },
            Node::Typed(on, ty) => typed(self.eval(on)?, ty)?,
            Node::Block(label, all) => {
                let mut last = UNIT;
                for node in all {
                    match self.eval(node) {
                        Ok(value) => last = value,
                        Err(Flow::Break(id, value)) if *label == Some(id) => return Ok(value),
                        Err(other) => return Err(other),
                    }
                }
                last
            }
            Node::If(condition, then, other) => {
                if self.truth(condition)? {
                    let value = self.eval(then)?;
                    if other.is_some() { value } else { UNIT }
                } else if let Some(other) = other {
                    self.eval(other)?
                } else {
                    UNIT
                }
            }
            Node::Matches(on, pattern) => {
                let p = self.place(on)?;
                Value::Bool(self.fits(pattern, p, false)?)
            }
            Node::Match(on, arms) => {
                let p = self.place(on)?;
                for (pattern, guard, body) in arms {
                    if self.fits(pattern, p, false)? && guard.as_ref().map_or(Ok(true), |g| self.truth(g))? {
                        return self.eval(body);
                    }
                }
                return stop("a match without an arm for its value");
            }
            Node::Loop(id, condition, body) => loop {
                if let Some(condition) = condition {
                    if !self.truth(condition)? {
                        break UNIT;
                    }
                }
                match self.eval(body) {
                    Err(Flow::Break(k, value)) if k == *id => break value,
                    Err(Flow::Continue(k)) if k == *id => {}
                    Err(other) => return Err(other),
                    Ok(_) => {}
                }
            },
            Node::For(id, pattern, over, body) => {
                let over = self.eval(over)?;
                let mut iter = self.iterate(over)?;
                while let Some(item) = self.next(&mut iter)? {
                    let depth = self.slots.len();
                    let p = self.keep(item);
                    if !self.fits(pattern, p, false)? {
                        return stop("a loop pattern that does not match");
                    }
                    let result = self.eval(body);
                    match result {
                        Err(Flow::Break(k, _)) if k == *id => break,
                        Err(Flow::Continue(k)) if k == *id => {}
                        Err(other) => return Err(other),
                        Ok(_) => {}
                    }
                    self.slots.truncate(depth);
                }
                UNIT
            }
            Node::Break(id, value) => {
                let value = value.as_ref().map_or(Ok(UNIT), |v| self.eval(v))?;
                return Err(Flow::Break(*id, value));
            }
            Node::Continue(id) => return Err(Flow::Continue(*id)),
            Node::Return(value) => {
                let value = value.as_ref().map_or(Ok(UNIT), |v| self.eval(v))?;
                return Err(Flow::Return(value));
            }
            Node::Try(on) => match self.eval(on)? {
                Value::Data(def, 1, all) if def.name == "Option" => taken(all).remove(0),
                Value::Data(def, 0, all) if def.name == "Result" => taken(all).remove(0),
                value @ Value::Data(..) => return Err(Flow::Return(value)),
                _ => return stop("`?` on another value"),
            },
            Node::Closure(k, held) => Value::Closure(*k, (self.base, self.frame), held.then(|| self.snapshot())),
            Node::Format(pieces) => {
                let mut out = String::new();
                for piece in pieces {
                    match piece {
                        Piece::Text(text) => out.push_str(text),
                        Piece::Value(node, debug) => {
                            let value = self.eval(node)?;
                            out.push_str(&self.text(&value, *debug)?);
                        }
                    }
                }
                Value::text(&out)
            }
            Node::Panic(message) => {
                let message = self.owned(message)?;
                return panics(self.text(&message, false)?);
            }
            Node::Unknown(why) => return stop(why.as_str()),
            Node::Let(pattern, init, other) => {
                let value = self.eval(init)?;
                if let Match::Bind(slot, false, None) = pattern {
                    let at = self.base + slot;
                    self.slots[at] = value;
                    return Ok(UNIT);
                }
                let p = self.keep(value);
                if !self.fits(pattern, p, false)? {
                    let Some(other) = other else { return stop("a `let` that does not match") };
                    self.eval(other)?;
                    return stop("an `else` that goes on");
                }
                UNIT
            }
            Node::Default(ty) => self.default_of(ty)?,
            Node::Cell(nameable, parts) => {
                let mut values = Vec::new();
                let value = if parts.len() == 4 { 2 } else { 1 };
                for (k, node) in parts.iter().enumerate() {
                    values.push(if self.names_cells || k == value { self.owned(node)? } else { UNIT });
                }
                self.cells.push(Named { nameable: *nameable, parts: values });
                UNIT
            }
        })
    }

    fn default_of(&mut self, ty: &Type) -> Run<Value> {
        let (name, args) = match ty {
            Type::Named(name, args) => (name.as_str(), args),
            Type::Tuple(all) => return Ok(Value::tuple(all.iter().map(|ty| self.default_of(ty)).collect::<Run<_>>()?)),
            Type::Array(inner, len) => {
                let program = &self.loaded.program;
                let len = match len.replace('_', "").trim_end_matches("usize").parse() {
                    Ok(len) => len,
                    Err(_) => match program.constant(len) {
                        Some(k) => Self::count(&self.global(k)?)?,
                        None => return stop("an array whose length is not known"),
                    },
                };
                return Ok(Value::list(Shape::Array, vec![self.default_of(inner)?; len]));
            }
            _ => return stop("a default of no type"),
        };
        if let Some(num) = Num::named(name) {
            return Ok(Value::Int(0, num));
        }
        Ok(match name {
            "bool" => Value::Bool(false),
            "char" => Value::Char('\0'),
            "String" | "str" => Value::text(""),
            "Option" => Value::none(),
            "Vec" => Value::list(Shape::Vec, Vec::new()),
            "VecDeque" => Value::list(Shape::Deque, Vec::new()),
            "BTreeSet" => Value::list(Shape::Set, Vec::new()),
            "Pid" => Value::data(value::PID.clone(), 0, vec![Value::usize(0)]),
            "Sender" => Value::data(value::SENDER.clone(), 0, vec![Value::usize(0)]),
            "Box" if args.len() == 1 => self.default_of(&args[0])?,
            "Outcome" if args.len() == 2 => {
                let inner = self.default_of(&args[1])?;
                Value::data(value::OUTCOME.clone(), 0, vec![Value::result(Err(inner))])
            }
            _ => {
                let program = &self.loaded.program;
                if let Some(k) = program.method(name, "default") {
                    return self.call(k, Vec::new());
                }
                let Some(def) = program.types.get(name).cloned() else { return stop(format!("a default of `{name}`")) };
                let Some(k) = def.default else { return stop(format!("a default of `{name}`")) };
                let fields = (0..def.variants[k].len()).map(|at| self.default_of(&def.variants[k].ty(at))).collect::<Run<_>>()?;
                Value::data(def, k as u32, fields)
            }
        })
    }

    /// The default of the type that a value has, when the program does not say the type.
    fn default_like(&mut self, value: &Value) -> Run<Value> {
        Ok(match value {
            Value::Int(_, num) => Value::Int(0, *num),
            Value::Bool(_) => Value::Bool(false),
            Value::Char(_) => Value::Char('\0'),
            Value::Text(_) => Value::text(""),
            Value::Tuple(all) => Value::tuple(all.iter().map(|v| self.default_like(v)).collect::<Run<_>>()?),
            Value::List(Shape::Array, all) => Value::list(Shape::Array, all.iter().map(|v| self.default_like(v)).collect::<Run<_>>()?),
            Value::List(shape, _) => Value::list(*shape, Vec::new()),
            Value::Data(def, _, _) if matches!(def.name.as_str(), "Outcome" | "Result") => return stop("a default of a result"),
            Value::Data(def, _, _) => self.default_of(&Type::Named(def.name.clone(), Vec::new()))?,
            _ => return stop("a default of no value"),
        })
    }

    fn known(&mut self, name: &str, types: &[Type], args: &'p [Node], ty: &Type) -> Run<Value> {
        let named = |def: &std::sync::Arc<Def>, v: Value| Value::data(def.clone(), 0, vec![v]);
        if matches!(name, "mem::take" | "mem::replace" | "mem::swap") {
            let p = self.place(&args[0])?;
            let p = self.follow(p)?;
            let now = self.at(&p)?.clone();
            match name {
                "mem::take" => {
                    let blank = match self.default_of(ty) {
                        Err(Flow::Stop(_)) => self.default_like(&now)?,
                        blank => blank?,
                    };
                    *self.at_mut(&p)? = blank;
                    return Ok(now);
                }
                "mem::replace" => {
                    let value = self.eval(&args[1])?;
                    *self.at_mut(&p)? = value;
                    return Ok(now);
                }
                _ => {
                    let q = self.place(&args[1])?;
                    let q = self.follow(q)?;
                    let other = std::mem::replace(self.at_mut(&q)?, now);
                    *self.at_mut(&p)? = other;
                    return Ok(UNIT);
                }
            }
        }
        if let ("downcast_ref", [Type::Named(wanted, inside)]) = (name, types) {
            let p = self.place(&args[0])?;
            let p = self.follow(p)?;
            let found = match self.at(&p)? {
                Value::Data(def, _, _) if inside.is_empty() && !matches!(def.name.as_str(), "Option" | "Result") => def.name == *wanted,
                Value::Int(_, num) if *num != Num::Any => num.name() == wanted,
                Value::Bool(_) => wanted == "bool",
                _ => return stop("an event whose type is not known"),
            };
            return Ok(Value::option(found.then_some(Value::Ref(p))));
        }
        let mut values = Vec::new();
        for arg in args {
            values.push(self.owned(arg)?);
        }
        let values = &values[..];
        Ok(match (name, values) {
            ("cmp::min", [a, b]) => {
                let less = binary(Op::Le, a, b)?;
                if less == Value::Bool(true) { a.clone() } else { b.clone() }
            }
            ("cmp::max", [a, b]) => {
                let less = binary(Op::Le, a, b)?;
                if less == Value::Bool(true) { b.clone() } else { a.clone() }
            }
            // What is too much to hold depends on the type of an element, which is not known here.
            ("Vec::with_capacity", [n]) if Self::count(n)? > u32::MAX as usize => return stop("a `Vec` of so many elements"),
            ("Vec::new" | "Vec::with_capacity", _) => Value::list(Shape::Vec, Vec::new()),
            ("VecDeque::new", _) => Value::list(Shape::Deque, Vec::new()),
            ("BTreeSet::new", _) => Value::list(Shape::Set, Vec::new()),
            ("Pid::new", [v]) => named(&value::PID, v.clone()),
            ("Sender::new", [v]) => named(&value::SENDER, v.clone()),
            ("String::new", _) => Value::text(""),
            ("String::from", [v @ Value::Text(_)]) => v.clone(),
            ("Net::new", [n]) => Value::Net(Box::new(Net::new(Self::count(n)?))),
            ("Net::remembering", [n]) => Value::Net(Box::new(Net::remembering(Self::count(n)?))),
            ("Hb::new", [n, Value::List(_, tracked)]) => {
                let tracked = tracked.iter().map(|t| *t == Value::Bool(true)).collect();
                Value::Hb(Box::new(Hb::new(Self::count(n)?, tracked)))
            }
            ("hb::report", [message]) => {
                danger_rt::hb::report(self.text(message, false)?);
                UNIT
            }
            ("check::key_hasher", _) => Value::Outside,
            ("danger_rt::fine", _) => Value::Bool(danger_rt::fine()),
            ("danger_rt::splits_locks", _) => Value::Bool(danger_rt::splits_locks()),
            ("danger_rt::quiet", _) => Value::Bool(danger_rt::quiet()),
            ("audit::broken", [Value::Int(n, _)]) => Value::Bool(danger_rt::audit::broken(*n as u32)),
            ("audit::turned", [Value::Int(n, _)]) => Value::Bool(danger_rt::audit::turned(*n as u32)),
            ("audit::touch", [place, Value::Bool(writes), Value::Int(site, _)]) => {
                danger_rt::audit::touch(Self::count(place)?, *writes, *site as u64);
                UNIT
            }
            ("audit::saw", [Value::Int(site, _), Value::Text(what), value]) => {
                danger_rt::audit::saw(*site as u64, super::lasting(what), value);
                UNIT
            }
            (_, [Value::Int(n, _)]) if name.ends_with("::from") || name.ends_with("::try_from") => {
                let Some(num) = name.split("::").next().and_then(Num::named) else { return stop(format!("a function `{name}`")) };
                if name.ends_with("::try_from") {
                    let error = Value::text("out of range integral type conversion attempted");
                    return Ok(Value::result(if num.holds(*n) { Ok(Value::Int(*n, num)) } else { Err(error) }));
                }
                wrapped(*n, num)?
            }
            (_, [Value::Bool(b)]) if name.ends_with("::from") => Value::Int((*b).into(), name.split("::").next().and_then(Num::named).unwrap_or(Num::Any)),
            _ => return stop(format!("a function `{name}`")),
        })
    }

    fn oracle(&mut self) -> Run<&mut Oracle> {
        self.oracle.as_deref_mut().map_or_else(|| stop("a choice outside a step"), Ok)
    }

    fn iterate(&self, value: Value) -> Run<Iter> {
        Ok(match value {
            Value::Iter(iter) => *iter,
            Value::Range(Some(from), Some(to), closed) => match (*from, *to) {
                (Value::Int(from, m), Value::Int(to, n)) => Iter::Range(from, to + i128::from(closed), unify(m, n)?),
                _ => return stop("a range of no numbers"),
            },
            Value::Range(Some(from), None, _) => match *from {
                Value::Int(from, num) => Iter::From(from, num),
                _ => return stop("a range of no numbers"),
            },
            Value::List(_, all) => {
                let mut all = taken(all);
                all.reverse();
                Iter::Items(all)
            }
            Value::Data(def, _, all) if def.name == "Option" => Iter::Items(taken(all)),
            Value::Ref(p) => {
                let p = self.follow(p)?;
                let len = match self.at(&p)? {
                    Value::List(_, all) => all.len(),
                    Value::Data(def, _, all) if def.name == "Option" => all.len(),
                    _ => return stop("a loop over a reference to no list"),
                };
                Iter::Items((0..len).rev().map(|k| whole(p.then(k)).map(Value::Ref)).collect::<Run<_>>()?)
            }
            _ => return stop("a loop over what is no list"),
        })
    }

    fn holds(&mut self, f: &Value, args: Vec<Value>) -> Run<bool> {
        let value = self.apply(f, args)?;
        match self.own(value)? {
            Value::Bool(b) => Ok(b),
            _ => stop("a condition that is no truth value"),
        }
    }

    fn next(&mut self, iter: &mut Iter) -> Run<Option<Value>> {
        self.fuel = self.fuel.saturating_sub(1).max(1);
        if self.fuel == 1 {
            return stop("a run that is too long to interpret");
        }
        Ok(match iter {
            Iter::Range(from, to, num) => {
                if *from >= *to {
                    return Ok(None);
                }
                *from += 1;
                Some(Value::Int(*from - 1, *num))
            }
            Iter::From(from, num) => {
                if !num.holds(*from + 1) {
                    return stop("a range without an end");
                }
                *from += 1;
                Some(Value::Int(*from - 1, *num))
            }
            Iter::Items(all) => all.pop(),
            Iter::Map(inner, f) => {
                let f = f.clone();
                match self.next(inner)? {
                    Some(v) => Some(self.apply(&f, vec![v])?),
                    None => None,
                }
            }
            Iter::Filter(inner, f) => {
                let f = f.clone();
                loop {
                    let Some(v) = self.next(inner)? else { break None };
                    let p = self.keep(v.clone());
                    if self.holds(&f, vec![Value::Ref(p)])? {
                        break Some(v);
                    }
                }
            }
            Iter::FilterMap(inner, f) => {
                let f = f.clone();
                loop {
                    let Some(v) = self.next(inner)? else { break None };
                    match self.apply(&f, vec![v])? {
                        Value::Data(_, 1, all) => break Some(taken(all).remove(0)),
                        Value::Data(_, 0, _) => {}
                        _ => return stop("a `filter_map` to no option"),
                    }
                }
            }
            Iter::TakeWhile(inner, f, over) => {
                if *over {
                    return Ok(None);
                }
                let f = f.clone();
                let Some(v) = self.next(inner)? else { return Ok(None) };
                let p = self.keep(v.clone());
                if self.holds(&f, vec![Value::Ref(p)])? {
                    Some(v)
                } else {
                    *over = true;
                    None
                }
            }
            Iter::Enumerate(inner, k) => match self.next(inner)? {
                Some(v) => {
                    *k += 1;
                    Some(Value::tuple(vec![Value::usize(*k - 1), v]))
                }
                None => None,
            },
            Iter::Zip(a, b) => match self.next(a)? {
                Some(v) => self.next(b)?.map(|w| Value::tuple(vec![v, w])),
                None => None,
            },
            Iter::Chain(a, b) => match self.next(a)? {
                Some(v) => Some(v),
                None => self.next(b)?,
            },
            Iter::Take(inner, n) => {
                if *n == 0 {
                    return Ok(None);
                }
                *n -= 1;
                self.next(inner)?
            }
            Iter::Copied(inner) => match self.next(inner)? {
                Some(v) => Some(self.own(v)?),
                None => None,
            },
            Iter::Flat(inner, now) => loop {
                if let Some(one) = now {
                    if let Some(v) = self.next(one)? {
                        break Some(v);
                    }
                }
                let Some(v) = self.next(inner)? else { break None };
                *now = Some(Box::new(self.iterate(v)?));
            },
        })
    }

    fn rest(&mut self, iter: &mut Iter) -> Run<Vec<Value>> {
        let mut all = Vec::new();
        while let Some(v) = self.next(iter)? {
            all.push(v);
        }
        Ok(all)
    }

    fn reversed(&mut self, iter: Iter) -> Run<Iter> {
        Ok(match iter {
            Iter::Range(from, to, num) => {
                if to - from > LAID_OUT {
                    return stop("a long range backwards");
                }
                Iter::Items((from..to).map(|n| Value::Int(n, num)).collect())
            }
            Iter::Items(mut all) => {
                all.reverse();
                Iter::Items(all)
            }
            Iter::Map(inner, f) => Iter::Map(Box::new(self.reversed(*inner)?), f),
            Iter::Filter(inner, f) => Iter::Filter(Box::new(self.reversed(*inner)?), f),
            Iter::Copied(inner) => Iter::Copied(Box::new(self.reversed(*inner)?)),
            Iter::Enumerate(inner, 0) if matches!(*inner, Iter::Items(_) | Iter::Range(..)) => {
                let all = self.rest(&mut Iter::Enumerate(inner, 0))?;
                Iter::Items(all)
            }
            Iter::Chain(a, b) => Iter::Chain(Box::new(self.reversed(*b)?), Box::new(self.reversed(*a)?)),
            _ => return stop("an iterator backwards"),
        })
    }

    fn collect(&mut self, all: Vec<Value>, ty: &Type) -> Run<Value> {
        let Type::Named(name, args) = ty else { return stop("a `collect` whose type is not known") };
        let value = match name.as_str() {
            "Vec" => Value::list(Shape::Vec, all),
            "VecDeque" => Value::list(Shape::Deque, all),
            "BTreeSet" => Value::list(Shape::Set, set(all.into_iter().map(|v| self.own(v)).collect::<Run<_>>()?)),
            "String" => {
                let mut out = String::new();
                for v in &all {
                    out.push_str(&self.text(v, false)?);
                }
                Value::text(&out)
            }
            "Option" if args.len() == 1 => {
                let mut held = Vec::new();
                for v in all {
                    match v {
                        Value::Data(_, 1, one) => held.push(taken(one).remove(0)),
                        _ => return stop("a `collect` that ends early"),
                    }
                }
                Value::some(self.collect(held, &args[0])?)
            }
            _ => return stop(format!("a `collect` to `{name}`")),
        };
        typed(value, ty)
    }

    fn method(&mut self, on: &'p Node, name: &str, args: &'p [Node], asked: &Type) -> Run<Value> {
        const WRITES: &[&str] = &["sort", "sort_unstable", "swap", "reverse", "iter_mut", "fill", "copy_from_slice", "rotate_left", "rotate_right", "sort_by_key", "get_mut", "last_mut", "first_mut"];
        if WRITES.contains(&name) && matches!(on, Node::Index(_, k) if matches!(**k, Node::Range(..))) {
            return stop("a write to a part of a list");
        }
        let first = self.place(on)?;
        let by_ref = matches!(self.at(&first)?, Value::Ref(_));
        let mut p = self.follow(first)?;
        if matches!(self.at(&p)?, Value::Data(def, _, _) if def.name == "Outcome") && !matches!(name, "clone" | "hash") {
            p = whole(p.then(0))?;
        }
        let receiver_type = match self.at(&p)? {
            Value::Data(def, _, _) => Some(def.name.as_str()),
            Value::Int(_, num) if *num != Num::Any => Some(num.name()),
            Value::Bool(_) => Some("bool"),
            _ => None,
        };
        if let Some(ty_name) = receiver_type {
            if let Some(k) = self.loaded.program.method(ty_name, name) {
                let own = match self.loaded.program.routines[k].types.first() {
                    Some(Type::Ref(_)) => Value::Ref(p),
                    _ => self.at(&p)?.clone(),
                };
                let mut all = vec![own];
                all.extend(self.list(args)?);
                return self.call(k, all);
            }
        }
        if let Value::List(Shape::Vec, all) = self.at(&p)? {
            if let Some(Value::Data(def, _, _)) = all.first() {
                if let Some(k) = self.loaded.program.method(&value::list_of(&def.name), name) {
                    return self.call(k, vec![Value::Ref(p)]);
                }
            }
        }
        // A number is copied before the arguments are evaluated, which may write where it was.
        if args.iter().any(|a| !matches!(a, Node::Local(_) | Node::Const(_))) && matches!(self.at(&p)?, Value::Int(..) | Value::Bool(_) | Value::Char(_)) {
            let now = self.at(&p)?.clone();
            p = self.keep(now);
        }
        let mut values = self.list(args)?;
        let short = |len: usize| if values.len() == len { Ok(()) } else { stop(format!("a method `{name}`")) };
        match name {
            "clone" | "to_owned" | "to_vec" | "as_slice" | "borrow" | "deref" if values.is_empty() && !matches!(self.at(&p)?, Value::Iter(_)) => {
                let value = self.at(&p)?.clone();
                return Ok(match value {
                    Value::List(_, all) if name == "to_vec" => Value::List(Shape::Vec, all),
                    Value::Closure(..) | Value::Outside => return stop("a clone of what is no value"),
                    _ if matches!(name, "as_slice" | "borrow" | "deref") => Value::Ref(p),
                    value => value,
                });
            }
            "to_string" => {
                let value = self.at(&p)?.clone();
                return Ok(Value::text(&self.text(&value, false)?));
            }
            "hash" => {
                let value = self.own(self.at(&p)?.clone())?;
                self.hashed.push(value);
                return Ok(UNIT);
            }
            "eq" | "ne" | "cmp" | "lt" | "le" | "gt" | "ge" if values.len() == 1 && name != "cmp" => {
                let (a, b) = (self.own(self.at(&p)?.clone())?, self.own(values.remove(0))?);
                let op = match name {
                    "eq" => Op::Eq,
                    "ne" => Op::Ne,
                    "lt" => Op::Lt,
                    "le" => Op::Le,
                    "gt" => Op::Gt,
                    _ => Op::Ge,
                };
                return binary(op, &a, &b);
            }
            _ => {}
        }
        match self.at(&p)? {
            Value::Int(n, num) => {
                let (n, num) = (*n, *num);
                let mut others = Vec::new();
                for v in values {
                    others.push(self.own(v)?);
                }
                self.on_number(n, num, name, &others)
            }
            Value::Bool(b) => {
                let b = *b;
                short(1)?;
                match name {
                    "then" => Ok(if b { Value::some(self.apply(&values[0], Vec::new())?) } else { Value::none() }),
                    "then_some" => Ok(if b { Value::some(values.remove(0)) } else { Value::none() }),
                    _ => stop(format!("a method `{name}` of a truth value")),
                }
            }
            Value::Text(t) => {
                let t = t.clone();
                match name {
                    "len" => Ok(Value::usize(t.len())),
                    "is_empty" => Ok(Value::Bool(t.is_empty())),
                    "as_str" => Ok(Value::Text(t)),
                    "split" => match &values[..] {
                        [Value::Text(sep)] => Ok(Value::Iter(Box::new(Iter::Items(t.split(sep.as_ref()).map(Value::text).collect())))),
                        [Value::Char(sep)] => Ok(Value::Iter(Box::new(Iter::Items(t.split(*sep).map(Value::text).collect())))),
                        _ => stop("a split of a text by what is no text"),
                    },
                    "split_once" => match &values[..] {
                        [Value::Text(sep)] => Ok(t.split_once(sep.as_ref()).map_or(Value::none(), |(a, b)| Value::some(Value::tuple(vec![Value::text(a), Value::text(b)])))),
                        [Value::Char(sep)] => Ok(t.split_once(*sep).map_or(Value::none(), |(a, b)| Value::some(Value::tuple(vec![Value::text(a), Value::text(b)])))),
                        _ => stop("a split of a text by what is no text"),
                    },
                    _ => stop(format!("a method `{name}` of a text")),
                }
            }
            Value::List(shape, _) => {
                let shape = *shape;
                self.on_list(p, by_ref, shape, name, values, args)
            }
            Value::Data(def, k, _) => {
                let (def, k) = (def.clone(), *k);
                match def.name.as_str() {
                    "Option" => self.on_option(p, by_ref, k == 1, name, values, asked),
                    "Result" => self.on_result(p, k == 0, name, values),
                    "Pid" if name == "index" => Ok(self.at(&p)?.parts()[0].clone()),
                    other => stop(format!("a method `{name}` of `{other}`")),
                }
            }
            Value::Net(_) => self.on_net(p, name, values),
            Value::Hb(_) => {
                let mut given = Vec::new();
                for v in values {
                    given.push(self.own(v)?);
                }
                let place = (given.first().map(Self::count), given.get(1).map(Self::count));
                let (Some(process), Some(location)) = place else { return stop(format!("a method `{name}` of the clocks")) };
                let (process, location) = (process?, location?);
                let Value::Hb(hb) = self.at_mut(&p)? else { return stop("clocks that are none") };
                match (name, given.get(2).map(Value::parts)) {
                    ("access", Some([Value::Bool(reads), Value::Bool(writes), Value::Bool(weak), Value::Bool(acquire), Value::Bool(release)])) => {
                        let access = Access { reads: *reads, writes: *writes, weak: *weak, acquire: *acquire, release: *release };
                        Ok(Value::option(hb.access(process, location, access).map(Value::usize)))
                    }
                    ("lock", None) => {
                        hb.lock(process, location);
                        Ok(UNIT)
                    }
                    ("unlock", None) => {
                        hb.unlock(process, location);
                        Ok(UNIT)
                    }
                    _ => stop(format!("a method `{name}` of the clocks")),
                }
            }
            Value::Outside => match (name, &values[..]) {
                ("finish", []) => {
                    let mut h = danger_rt::check::key_hasher();
                    if self.hashed.iter().any(|v| v.hash_as_compiled(&mut h).is_none()) {
                        return stop("a hash of a value whose type is not known");
                    }
                    Ok(Value::Int(h.finish().into(), Num::U64))
                }
                ("tick", []) => {
                    let went = self.oracle()?.tick();
                    Ok(Value::Bool(went))
                }
                ("choose", [n]) => {
                    let n = self.own(n.clone())?;
                    let n = Self::count(&n)?;
                    if n == 0 {
                        return panics("choose over an empty range");
                    }
                    Ok(Value::usize(self.oracle()?.choose(n)))
                }
                ("choose_range", [Value::Range(Some(from), Some(to), false)]) => {
                    let (Value::Int(from, m), Value::Int(to, n)) = (&**from, &**to) else { return stop("a choice of no number") };
                    let num = unify(*m, *n)?;
                    let (Ok(from), Ok(to)) = (u128::try_from(*from), u128::try_from(*to)) else { return stop("a choice of a negative number") };
                    if from >= to {
                        return panics("choose over an empty range");
                    }
                    let n = self.oracle()?.choose_range(from..to);
                    typed(Value::Int(n as i128, num), asked)
                }
                _ => stop(format!("a method `{name}` of the oracle")),
            },
            Value::Iter(_) | Value::Range(..) => {
                let value = self.at(&p)?.clone();
                if let (Value::Range(Some(from), to, closed), "contains", [v]) = (&value, name, &values[..]) {
                    let v = self.own(v.clone())?;
                    let above = binary(Op::Ge, &v, from)? == Value::Bool(true);
                    let below = to.as_ref().map_or(Ok(Value::Bool(true)), |to| binary(if *closed { Op::Le } else { Op::Lt }, &v, to))? == Value::Bool(true);
                    return Ok(Value::Bool(above && below));
                }
                let iter = self.iterate(value)?;
                self.on_iterator(p, iter, name, values, asked)
            }
            Value::Unit | Value::Closure(..) | Value::Function(_) | Value::Tuple(_) | Value::Char(_) | Value::Ref(_) => stop(format!("a method `{name}`")),
        }
    }

    fn on_number(&mut self, n: i128, num: Num, name: &str, args: &[Value]) -> Run<Value> {
        let other = |k: usize| -> Run<i128> {
            let Some(Value::Int(m, of)) = args.get(k) else { return stop(format!("a method `{name}` of a number")) };
            unify(num, *of)?;
            Ok(*m)
        };
        let op = |op: Op| -> Run<Option<i128>> { math(op, n, other(0)?, num) };
        let ordered = matches!(name, "min" | "max" | "clamp");
        if num == Num::Any && !ordered {
            return stop(format!("a method `{name}` of a number whose type is not known"));
        }
        let (least, most, bits) = num.range();
        let count = |n: u32| Ok(Value::Int(n.into(), Num::U32));
        let optional = |n: Option<i128>| Ok(Value::option(n.map(|n| Value::Int(n, num))));
        let of = |name: &str| match name.rsplit('_').next() {
            Some("add") => Some(Op::Add),
            Some("sub") => Some(Op::Sub),
            Some("mul") => Some(Op::Mul),
            Some("div") => Some(Op::Div),
            Some("rem") => Some(Op::Rem),
            _ => None,
        };
        if bits == 128 {
            return stop("a method of a number of 128 bits");
        }
        match name {
            "min" | "max" => {
                let num = if let Some(Value::Int(_, of)) = args.first() { unify(num, *of)? } else { num };
                let m = other(0)?;
                Ok(Value::Int(if name == "min" { n.min(m) } else { n.max(m) }, num))
            }
            "clamp" => {
                let (low, high) = (other(0)?, other(1)?);
                if low > high {
                    return panics("assertion failed: min <= max");
                }
                Ok(Value::Int(n.clamp(low, high), num))
            }
            "checked_add" | "checked_sub" | "checked_mul" => optional(op(of(name).unwrap_or(Op::Add))?),
            "checked_div" | "checked_rem" => optional(if other(0)? == 0 { None } else { op(of(name).unwrap_or(Op::Div))? }),
            "wrapping_add" => wrapped(n + other(0)?, num),
            "wrapping_sub" => wrapped(n - other(0)?, num),
            "wrapping_mul" => n.checked_mul(other(0)?).map_or_else(|| stop("arithmetic past 128 bits"), |n| wrapped(n, num)),
            "saturating_add" => Ok(Value::Int((n + other(0)?).clamp(least, most), num)),
            "saturating_sub" => Ok(Value::Int((n - other(0)?).clamp(least, most), num)),
            "saturating_mul" => n.checked_mul(other(0)?).map_or_else(|| stop("arithmetic past 128 bits"), |n| Ok(Value::Int(n.clamp(least, most), num))),
            "pow" => {
                let Some(Value::Int(by, _)) = args.first() else { return stop("a power of nothing") };
                match u32::try_from(*by).ok().and_then(|by| n.checked_pow(by)) {
                    Some(n) if num.holds(n) => Ok(Value::Int(n, num)),
                    Some(_) => overflow(Op::Mul),
                    None => stop("arithmetic past 128 bits"),
                }
            }
            "abs_diff" if least == 0 => Ok(Value::Int((n - other(0)?).abs(), num)),
            "is_power_of_two" if least == 0 => Ok(Value::Bool(n.count_ones() == 1)),
            "count_ones" if n >= 0 => count(n.count_ones()),
            "count_zeros" if n >= 0 => count(bits - n.count_ones()),
            "leading_zeros" if n >= 0 => count(n.leading_zeros() - (128 - bits)),
            "trailing_zeros" if n >= 0 => count(n.trailing_zeros().min(bits)),
            "div_ceil" if least == 0 && other(0)? > 0 => Ok(Value::Int((n + other(0)? - 1) / other(0)?, num)),
            "rem_euclid" if other(0)? > 0 => Ok(Value::Int(n.rem_euclid(other(0)?), num)),
            _ => stop(format!("a method `{name}` of a number")),
        }
    }

    fn on_list(&mut self, p: Place, by_ref: bool, shape: Shape, name: &str, mut args: Vec<Value>, nodes: &'p [Node]) -> Run<Value> {
        let len = self.at(&p)?.parts().len();
        let item = |k: usize| whole(p.then(k)).map(Value::Ref);
        let one = |k: Option<usize>| -> Run<Value> { Ok(Value::option(k.map(item).transpose()?)) };
        let growing = |machine: &mut Self| -> Run<()> {
            if shape == Shape::Array || machine.at(&p)?.parts().len() as i128 > LAID_OUT { stop("a list that cannot grow") } else { Ok(()) }
        };
        if shape == Shape::Set {
            match name {
                "insert" | "contains" | "remove" => {
                    let v = self.own(args.remove(0))?;
                    let found = self.at(&p)?.parts().binary_search(&v);
                    return Ok(Value::Bool(match (name, found) {
                        ("contains", found) => found.is_ok(),
                        ("insert", Err(at)) => {
                            if let Some(all) = self.at_mut(&p)?.parts_mut() {
                                all.insert(at, v);
                            }
                            true
                        }
                        ("remove", Ok(at)) => {
                            self.at_mut(&p)?.parts_mut().map(|all| all.remove(at));
                            true
                        }
                        ("insert", _) | (_, _) => false,
                    }));
                }
                "len" | "is_empty" | "iter" | "into_iter" | "first" | "last" | "clear" | "retain" => {}
                "pop_first" => {
                    let all = self.at_mut(&p)?.parts_mut().filter(|all| !all.is_empty());
                    return Ok(Value::option(all.map(|all| all.remove(0))));
                }
                "extend" => {
                    let mut more = self.iterate(args.remove(0))?;
                    let mut all = self.at(&p)?.parts().to_vec();
                    for v in self.rest(&mut more)? {
                        all.push(self.own(v)?);
                    }
                    *self.at_mut(&p)? = Value::list(Shape::Set, set(all));
                    return Ok(UNIT);
                }
                _ => return stop(format!("a method `{name}` of a set")),
            }
        }
        match name {
            "len" => return Ok(Value::usize(len)),
            "is_empty" => return Ok(Value::Bool(len == 0)),
            "iter" | "iter_mut" => return Ok(Value::Iter(Box::new(self.iterate(Value::Ref(p))?))),
            "into_iter" => {
                let over = if by_ref { Value::Ref(p) } else { self.at(&p)?.clone() };
                return Ok(Value::Iter(Box::new(self.iterate(over)?)));
            }
            "first" | "front" => return one((len > 0).then_some(0)),
            "last" | "back" | "last_mut" | "back_mut" => return one(len.checked_sub(1)),
            "get" | "get_mut" => {
                let k = self.own(args.remove(0))?;
                return one(usize::try_from(Self::int(&k)?).ok().filter(|k| *k < len));
            }
            "contains" => {
                let v = self.own(args.remove(0))?;
                return Ok(Value::Bool(self.at(&p)?.parts().contains(&v)));
            }
            "join" => {
                let between = self.own(args.remove(0))?;
                let between = self.text(&between, false)?;
                let texts = self.at(&p)?.parts().iter().map(|v| self.text(v, false)).collect::<Run<Vec<_>>>()?;
                return Ok(Value::text(&texts.join(&between)));
            }
            "starts_with" => {
                let v = self.own(args.remove(0))?;
                return Ok(Value::Bool(self.at(&p)?.parts().starts_with(v.parts())));
            }
            "retain" => {
                let all = self.at(&p)?.parts().to_vec();
                let mut kept = Vec::new();
                for v in all {
                    let q = self.keep(v.clone());
                    if self.holds(&args[0], vec![Value::Ref(q)])? {
                        kept.push(v);
                    }
                }
                *self.at_mut(&p)? = Value::list(shape, kept);
                return Ok(UNIT);
            }
            "extend" => {
                growing(self)?;
                let more = self.iterate(args.remove(0))?;
                for v in self.rest(&mut { more })? {
                    let v = self.own(v)?;
                    if let Some(all) = self.at_mut(&p)?.parts_mut() {
                        all.push(v);
                    }
                }
                return Ok(UNIT);
            }
            "drain" if matches!(nodes.first(), Some(Node::Range(None, None, _))) => {
                let all = std::mem::replace(self.at_mut(&p)?, Value::list(shape, Vec::new()));
                return Ok(Value::Iter(Box::new(self.iterate(all)?)));
            }
            "push" | "push_back" | "push_front" | "insert" => growing(self)?,
            _ => {}
        }
        let mut given = Vec::new();
        for v in args {
            given.push(self.own(v)?);
        }
        let at = given.first().and_then(|v| Self::count(v).ok());
        let Some(all) = self.at_mut(&p)?.parts_mut() else { return stop("a list that is none") };
        Ok(match (name, at) {
            ("push" | "push_back", _) => {
                all.push(given.remove(0));
                UNIT
            }
            ("push_front", _) => {
                all.insert(0, given.remove(0));
                UNIT
            }
            ("pop" | "pop_back", _) => Value::option(all.pop()),
            ("pop_front", _) => Value::option((!all.is_empty()).then(|| all.remove(0))),
            ("insert", Some(k)) => {
                if k > all.len() {
                    return panics(format!("insertion index (is {k}) should be <= len (is {})", all.len()));
                }
                all.insert(k, given.remove(1));
                UNIT
            }
            ("remove", Some(k)) if shape == Shape::Deque => Value::option((k < all.len()).then(|| all.remove(k))),
            ("remove" | "swap_remove", Some(k)) => {
                if k >= all.len() {
                    return panics(format!("{name} index (is {k}) should be < len (is {})", all.len()));
                }
                if name == "remove" { all.remove(k) } else { all.swap_remove(k) }
            }
            ("swap", Some(k)) => {
                let j = Self::count(&given[1])?;
                if k.max(j) >= all.len() {
                    return panics(format!("index out of bounds: the len is {} but the index is {}", all.len(), if k >= all.len() { k } else { j }));
                }
                all.swap(k, j);
                UNIT
            }
            ("clear", _) => {
                all.clear();
                UNIT
            }
            ("truncate", Some(k)) => {
                all.truncate(k);
                UNIT
            }
            ("reverse", _) => {
                all.reverse();
                UNIT
            }
            ("sort" | "sort_unstable", _) => {
                all.sort();
                UNIT
            }
            ("dedup", _) => {
                all.dedup();
                UNIT
            }
            ("fill", _) => {
                let v = given.remove(0);
                all.iter_mut().for_each(|one| *one = v.clone());
                UNIT
            }
            _ => return stop(format!("a method `{name}` of a list")),
        })
    }

    fn on_option(&mut self, p: Place, by_ref: bool, some: bool, name: &str, mut args: Vec<Value>, asked: &Type) -> Run<Value> {
        let inner = whole(p.then(0))?;
        let held = |machine: &Self| machine.at(&inner).cloned();
        Ok(match name {
            "is_some" => Value::Bool(some),
            "is_none" => Value::Bool(!some),
            "as_ref" | "as_mut" | "as_deref" => Value::option(some.then_some(Value::Ref(inner))),
            "iter" => Value::Iter(Box::new(Iter::Items(if some { vec![Value::Ref(inner)] } else { Vec::new() }))),
            "into_iter" if !by_ref => Value::Iter(Box::new(Iter::Items(if some { vec![held(self)?] } else { Vec::new() }))),
            "unwrap" if some => held(self)?,
            "unwrap" => return panics("called `Option::unwrap()` on a `None` value"),
            "expect" if some => held(self)?,
            "expect" => return panics(self.text(&args[0], false)?),
            "unwrap_or" => if some { held(self)? } else { args.remove(0) },
            "unwrap_or_else" => if some { held(self)? } else { self.apply(&args[0], Vec::new())? },
            "unwrap_or_default" => if some { held(self)? } else { self.default_of(asked)? },
            "copied" | "cloned" => {
                let value = self.at(&p)?.clone();
                self.own(value)?
            }
            "map" => if some { let v = held(self)?; Value::some(self.apply(&args[0], vec![v])?) } else { Value::none() },
            "and_then" => if some { let v = held(self)?; self.apply(&args[0], vec![v])? } else { Value::none() },
            "is_some_and" => if some { let v = held(self)?; Value::Bool(self.holds(&args[0], vec![v])?) } else { Value::Bool(false) },
            "is_none_or" => if some { let v = held(self)?; Value::Bool(self.holds(&args[0], vec![v])?) } else { Value::Bool(true) },
            "map_or" => if some { let v = held(self)?; self.apply(&args[1], vec![v])? } else { args.remove(0) },
            "map_or_else" => if some { let v = held(self)?; self.apply(&args[1], vec![v])? } else { self.apply(&args[0], Vec::new())? },
            "filter" => if some && self.holds(&args[0], vec![Value::Ref(inner)])? { Value::some(held(self)?) } else { Value::none() },
            "or" => if some { self.at(&p)?.clone() } else { args.remove(0) },
            "ok_or" => Value::result(if some { Ok(held(self)?) } else { Err(args.remove(0)) }),
            "take" => std::mem::replace(self.at_mut(&p)?, Value::none()),
            "replace" => {
                let v = self.own(args.remove(0))?;
                std::mem::replace(self.at_mut(&p)?, Value::some(v))
            }
            _ => return stop(format!("a method `{name}` of an option")),
        })
    }

    fn on_result(&mut self, p: Place, ok: bool, name: &str, mut args: Vec<Value>) -> Run<Value> {
        let inner = whole(p.then(0))?;
        let held = self.at(&inner)?.clone();
        Ok(match name {
            "is_ok" => Value::Bool(ok),
            "is_err" => Value::Bool(!ok),
            "ok" => Value::option(ok.then_some(held)),
            "err" => Value::option((!ok).then_some(held)),
            "unwrap" | "expect" if ok => held,
            "unwrap" => return panics(format!("called `Result::unwrap()` on an `Err` value: {}", self.text(&held, true)?)),
            "expect" => return panics(format!("{}: {}", self.text(&args[0], false)?, self.text(&held, true)?)),
            "unwrap_err" if !ok => held,
            "unwrap_or" => if ok { held } else { args.remove(0) },
            "unwrap_or_else" => if ok { held } else { self.apply(&args[0], vec![held])? },
            "map" => Value::result(if ok { Ok(self.apply(&args[0], vec![held])?) } else { Err(held) }),
            "map_err" => Value::result(if ok { Ok(held) } else { Err(self.apply(&args[0], vec![held])?) }),
            "is_ok_and" => Value::Bool(ok && self.holds(&args[0], vec![held])?),
            "as_ref" => Value::result(if ok { Ok(Value::Ref(inner)) } else { Err(Value::Ref(inner)) }),
            _ => return stop(format!("a method `{name}` of a result")),
        })
    }

    fn on_net(&mut self, p: Place, name: &str, args: Vec<Value>) -> Run<Value> {
        let mut given = Vec::new();
        for v in args {
            given.push(self.own(v)?);
        }
        let Value::Net(net) = self.at_mut(&p)? else { return stop("a network that is none") };
        let mut net = std::mem::replace(net, Box::new(Net::new(0)));
        let pair = |(to, from, m): (usize, usize, &Value)| Value::tuple(vec![Value::usize(to), Value::usize(from), m.clone()]);
        let value = match (name, &given[..]) {
            ("send", [to, from, message, Value::Bool(unordered)]) => {
                let to = Self::count(to)?;
                if net.boxes[to].len() >= danger_rt::net::MAX_MAILBOX {
                    return panics(format!("the mailbox of process {to} grew past {} messages: the model is unbounded", danger_rt::net::MAX_MAILBOX));
                }
                net.send(to, Self::count(from)?, message.clone(), *unordered);
                UNIT
            }
            ("note_sent", [to, from, message]) => {
                net.note_sent(Self::count(to)?, Self::count(from)?, message);
                UNIT
            }
            ("note_received", [to, from, message]) => {
                net.note_received(Self::count(to)?, Self::count(from)?, message);
                UNIT
            }
            ("messages", [pid]) => Value::list(Shape::Vec, net.messages(Self::count(pid)?).into_iter().cloned().collect()),
            ("sent", []) => Value::Iter(Box::new(Iter::Items(net.sent().map(pair).collect::<Vec<_>>().into_iter().rev().collect()))),
            ("received", []) => Value::Iter(Box::new(Iter::Items(net.received().map(pair).collect::<Vec<_>>().into_iter().rev().collect()))),
            ("has_eligible" | "receive", [me, wanted, ..]) => {
                let me = Self::count(me)?;
                let mut oracle = self.oracle.take();
                let (machine, failed) = (RefCell::new(&mut *self), RefCell::new(None));
                let wants = |m: &Value| {
                    let mut machine = machine.borrow_mut();
                    let q = machine.keep(m.clone());
                    machine.holds(wanted, vec![Value::Ref(q)]).unwrap_or_else(|flow| {
                        failed.borrow_mut().get_or_insert(flow);
                        false
                    })
                };
                let value = if name == "has_eligible" {
                    Value::Bool(net.has_eligible(me, wants))
                } else {
                    let Some(Value::Bool(timeout)) = given.get(2) else { return stop("a receive that is not known") };
                    let Some(oracle) = oracle.as_deref_mut() else { return stop("a receive outside a step") };
                    // An empty mailbox without a timeout has nothing to choose from.
                    if !timeout && !net.has_eligible(me, wants) {
                        return stop("a receive of nothing");
                    }
                    Value::option(net.receive(me, wants, *timeout, oracle).map(|(from, m)| Value::tuple(vec![Value::usize(from), m])))
                };
                let failed = failed.into_inner();
                self.oracle = oracle;
                if let Some(flow) = failed {
                    return Err(flow);
                }
                value
            }
            _ => return stop(format!("a method `{name}` of the network")),
        };
        *self.at_mut(&p)? = Value::Net(net);
        Ok(value)
    }

    fn on_iterator(&mut self, p: Place, mut iter: Iter, name: &str, mut args: Vec<Value>, asked: &Type) -> Run<Value> {
        let made = |iter: Iter| Ok(Value::Iter(Box::new(iter)));
        let arg = args.first().cloned();
        let f = || arg.clone().map_or_else(|| stop(format!("a method `{name}` without its argument")), Ok);
        let size = |machine: &Self| -> Run<usize> { Self::count(&machine.own(f()?)?) };
        match name {
            "iter" | "into_iter" | "by_ref" if name != "by_ref" => return made(iter),
            "map" => return made(Iter::Map(Box::new(iter), f()?)),
            "filter" => return made(Iter::Filter(Box::new(iter), f()?)),
            "filter_map" => return made(Iter::FilterMap(Box::new(iter), f()?)),
            "flat_map" => return made(Iter::Flat(Box::new(Iter::Map(Box::new(iter), f()?)), None)),
            "flatten" => return made(Iter::Flat(Box::new(iter), None)),
            "take_while" => return made(Iter::TakeWhile(Box::new(iter), f()?, false)),
            "enumerate" => return made(Iter::Enumerate(Box::new(iter), 0)),
            "copied" | "cloned" => return made(Iter::Copied(Box::new(iter))),
            "take" => {
                let n = size(self)?;
                return made(Iter::Take(Box::new(iter), n));
            }
            "zip" | "chain" => {
                let other = Box::new(self.iterate(args.remove(0))?);
                return made(if name == "zip" { Iter::Zip(Box::new(iter), other) } else { Iter::Chain(Box::new(iter), other) });
            }
            "rev" => {
                let iter = self.reversed(iter)?;
                return made(iter);
            }
            "skip" | "step_by" if matches!(iter, Iter::Range(..) | Iter::Items(_)) => {
                let n = size(self)?;
                if let (Iter::Range(from, to, num), "skip") = (&iter, name) {
                    return made(Iter::Range((from + n as i128).min(*to), *to, *num));
                }
                if n == 0 && name == "step_by" {
                    return panics("assertion failed: step != 0");
                }
                if matches!(iter, Iter::Range(from, to, _) if to - from > LAID_OUT) {
                    return stop("a long range by steps");
                }
                let all = self.rest(&mut iter)?;
                let mut kept: Vec<Value> = if name == "skip" { all.into_iter().skip(n).collect() } else { all.into_iter().step_by(n).collect() };
                kept.reverse();
                return made(Iter::Items(kept));
            }
            "next" | "nth" => {
                let n = if name == "nth" { size(self)? } else { 0 };
                let mut value = self.next(&mut iter)?;
                for _ in 0..n {
                    value = if value.is_some() { self.next(&mut iter)? } else { None };
                }
                *self.at_mut(&p)? = Value::Iter(Box::new(iter));
                return Ok(Value::option(value));
            }
            "all" | "any" | "find" | "position" | "find_map" => {
                let f = f()?;
                let mut k = 0;
                while let Some(v) = self.next(&mut iter)? {
                    let found = match name {
                        "find" => {
                            let q = self.keep(v.clone());
                            self.holds(&f, vec![Value::Ref(q)])?.then_some(Value::some(v))
                        }
                        "find_map" => match self.apply(&f, vec![v])? {
                            found @ Value::Data(_, 1, _) => Some(found),
                            _ => None,
                        },
                        "position" => self.holds(&f, vec![v])?.then(|| Value::some(Value::usize(k))),
                        "all" => (!self.holds(&f, vec![v])?).then_some(Value::Bool(false)),
                        _ => self.holds(&f, vec![v])?.then_some(Value::Bool(true)),
                    };
                    if let Some(found) = found {
                        // The iterator goes on from there if it has a name.
                        *self.at_mut(&p)? = Value::Iter(Box::new(iter));
                        return Ok(found);
                    }
                    k += 1;
                }
                *self.at_mut(&p)? = Value::Iter(Box::new(iter));
                return Ok(match name {
                    "all" => Value::Bool(true),
                    "any" => Value::Bool(false),
                    _ => Value::none(),
                });
            }
            "for_each" => {
                let f = f()?;
                while let Some(v) = self.next(&mut iter)? {
                    self.apply(&f, vec![v])?;
                }
                return Ok(UNIT);
            }
            "fold" => {
                let mut sum = args.remove(0);
                while let Some(v) = self.next(&mut iter)? {
                    sum = self.apply(&args[0], vec![sum, v])?;
                }
                return Ok(sum);
            }
            _ => {}
        }
        let all = self.rest(&mut iter)?;
        match name {
            "count" => Ok(Value::usize(all.len())),
            "len" => Ok(Value::usize(all.len())),
            "last" => Ok(Value::option(all.into_iter().next_back())),
            "collect" => self.collect(all, asked),
            "sum" | "product" => {
                let mut sum = Value::Int(i128::from(name == "product"), Num::Any);
                if *asked != Type::Unknown {
                    sum = typed(sum, asked)?;
                } else if all.is_empty() {
                    return Ok(sum);
                }
                for v in all {
                    let v = self.own(v)?;
                    sum = binary(if name == "sum" { Op::Add } else { Op::Mul }, &sum, &v)?;
                }
                Ok(sum)
            }
            "min" | "max" | "min_by_key" | "max_by_key" => {
                let mut best: Option<(Value, Value)> = None;
                for v in all {
                    let key = if name.ends_with("_key") {
                        let q = self.keep(v.clone());
                        let key = self.apply(&f()?, vec![Value::Ref(q)])?;
                        self.own(key)?
                    } else {
                        self.own(v.clone())?
                    };
                    let better = match &best {
                        None => true,
                        Some((old, _)) if name.starts_with("max") => key >= *old,
                        Some((old, _)) => key < *old,
                    };
                    if better {
                        best = Some((key, v));
                    }
                }
                Ok(Value::option(best.map(|(_, v)| v)))
            }
            _ => stop(format!("a method `{name}` of an iterator")),
        }
    }
}

fn set(mut all: Vec<Value>) -> Vec<Value> {
    all.sort();
    all.dedup();
    all
}

/// Whether a value has a type of its own that the audit writes as a number.
pub fn plain(value: &Value) -> Option<(&'static str, i64)> {
    match value {
        Value::Int(n, num) if *num != Num::Any => Some((num.name(), i64::try_from(*n).unwrap_or(i64::MAX))),
        Value::Bool(b) => Some(("bool", i64::from(*b))),
        _ => None,
    }
}
