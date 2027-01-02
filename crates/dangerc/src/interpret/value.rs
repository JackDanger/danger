//! The values of an interpreted program. They compare, order and print as the compiled ones do.

use std::cmp::Ordering;
use std::fmt::{self, Write as _};
use std::hash::{Hash, Hasher};
use std::sync::{Arc, LazyLock};

use danger_rt::hb::Hb;
use danger_rt::Net;

use super::parse::{Fields, Type};

macro_rules! numbers {
    ($($name:ident $ty:ident)*) => {
        /// The type of a number. `Any` is one that the program does not say near the number: arithmetic
        /// on two of those is refused unless no type could tell.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Num { Any, $($name),* }

        impl Num {
            pub fn named(name: &str) -> Option<Num> {
                match name { $(stringify!($ty) => Some(Num::$name),)* _ => None }
            }

            pub fn name(self) -> &'static str {
                match self { Num::Any => "?", $(Num::$name => stringify!($ty)),* }
            }

            fn bytes(self, n: i128) -> Option<Vec<u8>> {
                match self { Num::Any => None, $(Num::$name => Some($ty::try_from(n).ok()?.to_ne_bytes().to_vec())),* }
            }

            fn hash_as_compiled(self, n: i128, h: &mut impl Hasher) -> Option<()> {
                match self { Num::Any => return None, $(Num::$name => $ty::try_from(n).ok()?.hash(h)),* }
                Some(())
            }

            /// The least and the largest value, and how many bits it has. The largest `u128` do not fit
            /// here, and are refused.
            pub fn range(self) -> (i128, i128, u32) {
                match self { Num::Any => (0, 127, 0), $(Num::$name => (i128::try_from($ty::MIN).unwrap_or(i128::MIN), i128::try_from($ty::MAX).unwrap_or(i128::MAX), $ty::BITS)),* }
            }
        }
    };
}
numbers!(U8 u8 U16 u16 U32 u32 U64 u64 U128 u128 Usize usize I8 i8 I16 i16 I32 i32 I64 i64 I128 i128 Isize isize);

impl Num {
    pub fn holds(self, n: i128) -> bool {
        let (least, most, _) = self.range();
        (least..=most).contains(&n)
    }
}

#[derive(Debug)]
pub struct Variant {
    pub name: String,
    pub fields: Fields,
    pub number: i128,
}

impl Variant {
    pub fn place(&self, field: &str) -> Option<usize> {
        match &self.fields {
            Fields::Named(all) => all.iter().position(|(name, _)| name == field),
            Fields::Tuple(all) => field.parse().ok().filter(|&k: &usize| k < all.len()),
            Fields::Unit => None,
        }
    }

    pub fn ty(&self, k: usize) -> Type {
        match &self.fields {
            Fields::Named(all) => all.get(k).map(|(_, ty)| ty.clone()),
            Fields::Tuple(all) => all.get(k).cloned(),
            Fields::Unit => None,
        }
        .unwrap_or(Type::Unknown)
    }

    pub fn len(&self) -> usize {
        match &self.fields {
            Fields::Named(all) => all.len(),
            Fields::Tuple(all) => all.len(),
            Fields::Unit => 0,
        }
    }
}

/// The name that the methods of a list of these are filed under.
pub fn list_of(name: &str) -> String {
    format!("Vec<{name}>")
}

/// How a type prints itself.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prints {
    Derived,
    /// As the one value it holds.
    Inside,
    /// As a word and its number.
    Word(&'static str),
}

/// A struct, which has one variant, or an enum.
#[derive(Debug)]
pub struct Def {
    pub name: String,
    pub is_enum: bool,
    pub variants: Vec<Variant>,
    /// The variant that `#[default]` marks.
    pub default: Option<usize>,
    pub prints: Prints,
}

fn known(name: &str, prints: Prints, is_enum: bool, variants: &[(&str, usize)], default: Option<usize>) -> Arc<Def> {
    let variants = variants.iter().enumerate().map(|(k, (name, len))| Variant {
        name: name.to_string(),
        fields: if *len == 0 { Fields::Unit } else { Fields::Tuple(vec![Type::Unknown; *len]) },
        number: k as i128,
    });
    Arc::new(Def { name: name.into(), is_enum, variants: variants.collect(), default, prints })
}

pub static OPTION: LazyLock<Arc<Def>> = LazyLock::new(|| known("Option", Prints::Derived, true, &[("None", 0), ("Some", 1)], Some(0)));
pub static RESULT: LazyLock<Arc<Def>> = LazyLock::new(|| known("Result", Prints::Derived, true, &[("Ok", 1), ("Err", 1)], None));
pub static OUTCOME: LazyLock<Arc<Def>> = LazyLock::new(|| known("Outcome", Prints::Inside, false, &[("Outcome", 1)], None));
pub static PENDING: LazyLock<Arc<Def>> = LazyLock::new(|| known("Pending", Prints::Derived, true, &[("Send", 2), ("Unlock", 1)], None));
pub static STATUS: LazyLock<Arc<Def>> = LazyLock::new(|| known("Status", Prints::Derived, true, &[("Ran", 0), ("Blocked", 0), ("BlockedOnLock", 0), ("Done", 0)], None));
pub static PID: LazyLock<Arc<Def>> = LazyLock::new(|| known("Pid", Prints::Word("pid"), false, &[("Pid", 1)], None));
pub static SENDER: LazyLock<Arc<Def>> = LazyLock::new(|| known("Sender", Prints::Word("sender"), false, &[("Sender", 1)], None));

/// Where a value is: a slot, and the way from there through fields and elements.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Place {
    pub slot: u32,
    len: u8,
    path: [u32; 9],
}

impl Place {
    pub fn slot(slot: usize) -> Self {
        Place { slot: slot as u32, len: 0, path: [0; 9] }
    }

    pub fn then(mut self, step: usize) -> Option<Self> {
        *self.path.get_mut(self.len as usize)? = step as u32;
        self.len += 1;
        Some(self)
    }

    pub fn path(&self) -> &[u32] {
        &self.path[..self.len as usize]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Array,
    Vec,
    Deque,
    /// Sorted, without doubles.
    Set,
}

/// Something that gives values one by one, each when it is asked for.
#[derive(Clone)]
pub enum Iter {
    Range(i128, i128, Num),
    /// Without an end.
    From(i128, Num),
    /// The items that are left, the next one last.
    Items(Vec<Value>),
    Map(Box<Iter>, Value),
    Filter(Box<Iter>, Value),
    FilterMap(Box<Iter>, Value),
    TakeWhile(Box<Iter>, Value, bool),
    Enumerate(Box<Iter>, usize),
    Zip(Box<Iter>, Box<Iter>),
    Chain(Box<Iter>, Box<Iter>),
    Take(Box<Iter>, usize),
    Copied(Box<Iter>),
    /// The items of each item, and those of the one it is at.
    Flat(Box<Iter>, Option<Box<Iter>>),
}

#[derive(Clone)]
pub enum Value {
    Int(i128, Num),
    Bool(bool),
    Char(char),
    Text(Arc<str>),
    Unit,
    /// Never an empty one, which is `Unit`.
    Tuple(Parts),
    List(Shape, Parts),
    Data(Arc<Def>, u32, Parts),
    Net(Box<Net<Value>>),
    Hb(Box<Hb>),
    Ref(Place),
    /// A closure by its number, the start and the size of the frame it reads, or what that frame held if it outlives it.
    Closure(usize, (usize, usize), Option<Arc<Vec<Value>>>),
    /// A function of the program, by its number.
    Function(usize),
    Iter(Box<Iter>),
    Range(Option<Box<Value>>, Option<Box<Value>>, bool),
    /// The hasher or the oracle that the running call was given.
    Outside,
}

pub const UNIT: Value = Value::Unit;

/// The values inside another. Copies of a state share those that no step has changed.
pub type Parts = Arc<Vec<Value>>;

pub fn taken(parts: Parts) -> Vec<Value> {
    Arc::unwrap_or_clone(parts)
}

impl Value {
    /// Feeds `h` just what the compiled program's value of this type feeds it, if that is known.
    pub fn hash_as_compiled(&self, h: &mut impl Hasher) -> Option<()> {
        match self {
            Value::Int(n, num) => num.hash_as_compiled(*n, h)?,
            Value::Bool(b) => b.hash(h),
            Value::Char(c) => c.hash(h),
            Value::Text(text) => text.hash(h),
            Value::Unit => {}
            Value::Tuple(all) => all.iter().try_for_each(|v| v.hash_as_compiled(h))?,
            Value::List(shape, all) => {
                h.write_usize(all.len());
                match all.first() {
                    // A slice of numbers is hashed as its bytes.
                    Some(Value::Int(..)) if matches!(shape, Shape::Array | Shape::Vec) => {
                        let mut bytes = Vec::new();
                        for v in all.iter() {
                            let Value::Int(n, num) = v else { return None };
                            bytes.extend(num.bytes(*n)?);
                        }
                        h.write(&bytes);
                    }
                    _ => all.iter().try_for_each(|v| v.hash_as_compiled(h))?,
                }
            }
            Value::Data(def, k, all) => {
                if def.is_enum && def.variants.len() > 1 {
                    h.write_isize(isize::try_from(def.variants[*k as usize].number).ok()?);
                }
                all.iter().try_for_each(|v| v.hash_as_compiled(h))?;
            }
            _ => return None,
        }
        Some(())
    }

    pub fn usize(n: usize) -> Value {
        Value::Int(n as i128, Num::Usize)
    }

    pub fn text(text: &str) -> Value {
        Value::Text(text.into())
    }

    pub fn tuple(all: Vec<Value>) -> Value {
        if all.is_empty() { UNIT } else { Value::Tuple(Arc::new(all)) }
    }

    pub fn list(shape: Shape, all: Vec<Value>) -> Value {
        Value::List(shape, Arc::new(all))
    }

    pub fn data(def: Arc<Def>, variant: u32, all: Vec<Value>) -> Value {
        Value::Data(def, variant, Arc::new(all))
    }

    pub fn some(value: Value) -> Value {
        Value::data(OPTION.clone(), 1, vec![value])
    }

    pub fn none() -> Value {
        Value::data(OPTION.clone(), 0, Vec::new())
    }

    pub fn option(value: Option<Value>) -> Value {
        value.map_or_else(Value::none, Value::some)
    }

    pub fn result(value: Result<Value, Value>) -> Value {
        match value {
            Ok(v) => Value::data(RESULT.clone(), 0, vec![v]),
            Err(v) => Value::data(RESULT.clone(), 1, vec![v]),
        }
    }

    pub fn parts(&self) -> &[Value] {
        match self {
            Value::Tuple(all) | Value::List(_, all) | Value::Data(_, _, all) => all,
            _ => &[],
        }
    }

    pub fn parts_mut(&mut self) -> Option<&mut Vec<Value>> {
        match self {
            Value::Tuple(all) | Value::List(_, all) | Value::Data(_, _, all) => Some(Arc::make_mut(all)),
            _ => None,
        }
    }

    fn rank(&self) -> u8 {
        match self {
            Value::Int(..) => 0,
            Value::Bool(_) => 1,
            Value::Char(_) => 2,
            Value::Text(_) => 3,
            Value::Unit | Value::Tuple(_) => 4,
            Value::List(..) => 5,
            Value::Data(..) => 6,
            _ => 7,
        }
    }

    pub fn show(&self, out: &mut String, debug: bool) -> fmt::Result {
        let list = |out: &mut String, all: &[Value], open: char, close: char| {
            out.push(open);
            for (k, v) in all.iter().enumerate() {
                out.push_str(if k > 0 { ", " } else { "" });
                v.show(out, true)?;
            }
            out.push(close);
            Ok(())
        };
        match self {
            Value::Int(n, _) => write!(out, "{n}"),
            Value::Bool(b) => write!(out, "{b}"),
            Value::Char(c) if debug => write!(out, "{c:?}"),
            Value::Char(c) => write!(out, "{c}"),
            Value::Text(t) if debug => write!(out, "{t:?}"),
            Value::Text(t) => write!(out, "{t}"),
            Value::Unit if debug => {
                out.push_str("()");
                Ok(())
            }
            Value::Tuple(all) if debug => {
                list(out, all, '(', ')')?;
                if all.len() == 1 {
                    out.insert(out.len() - 1, ',');
                }
                Ok(())
            }
            Value::List(Shape::Set, all) if debug => list(out, all, '{', '}'),
            Value::List(_, all) if debug => list(out, all, '[', ']'),
            Value::Data(def, variant, all) if debug => {
                match def.prints {
                    Prints::Inside => return all.first().map_or(Err(fmt::Error), |v| v.show(out, true)),
                    Prints::Word(word) => {
                        write!(out, "{word} ")?;
                        return all.first().map_or(Err(fmt::Error), |v| v.show(out, true));
                    }
                    Prints::Derived => {}
                }
                let variant = &def.variants[*variant as usize];
                out.push_str(if def.is_enum { &variant.name } else { &def.name });
                match &variant.fields {
                    Fields::Unit => Ok(()),
                    Fields::Tuple(_) => list(out, all, '(', ')'),
                    Fields::Named(names) if names.is_empty() => Ok(()),
                    Fields::Named(names) => {
                        out.push_str(" { ");
                        for (k, ((name, _), v)) in names.iter().zip(all.iter()).enumerate() {
                            write!(out, "{}{name}: ", if k > 0 { ", " } else { "" })?;
                            v.show(out, true)?;
                        }
                        out.push_str(" }");
                        Ok(())
                    }
                }
            }
            _ => Err(fmt::Error),
        }
    }
}

fn ordered(a: &Parts, b: &Parts) -> Ordering {
    if Arc::ptr_eq(a, b) { Ordering::Equal } else { a.cmp(b) }
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Net(a), Value::Net(b)) => a == b,
            (Value::Hb(a), Value::Hb(b)) => a == b,
            (Value::Tuple(a), Value::Tuple(b)) | (Value::List(_, a), Value::List(_, b)) => Arc::ptr_eq(a, b) || a == b,
            (Value::Data(_, v, a), Value::Data(_, w, b)) => v == w && (Arc::ptr_eq(a, b) || a == b),
            _ => self.cmp(other) == Ordering::Equal,
        }
    }
}

impl Eq for Value {}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Value {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Value::Int(a, _), Value::Int(b, _)) => a.cmp(b),
            (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
            (Value::Char(a), Value::Char(b)) => a.cmp(b),
            (Value::Text(a), Value::Text(b)) => a.cmp(b),
            (Value::Tuple(a), Value::Tuple(b)) | (Value::List(_, a), Value::List(_, b)) => ordered(a, b),
            // Rust orders the variants of an enum by their numbers, which may be written in another order.
            (Value::Data(of, v, a), Value::Data(_, w, b)) => {
                let number = |k: u32| of.variants.get(k as usize).map(|v| v.number);
                number(*v).cmp(&number(*w)).then_with(|| v.cmp(w)).then_with(|| ordered(a, b))
            }
            (Value::Net(a), Value::Net(b)) => a.boxes.cmp(&b.boxes),
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

impl Hash for Value {
    fn hash<H: Hasher>(&self, h: &mut H) {
        match self {
            Value::Int(n, _) => n.hash(h),
            Value::Bool(b) => b.hash(h),
            Value::Char(c) => c.hash(h),
            Value::Text(t) => t.hash(h),
            Value::Tuple(all) | Value::List(_, all) => all.hash(h),
            Value::Data(_, variant, all) => {
                variant.hash(h);
                all.hash(h);
            }
            Value::Net(net) => net.hash(h),
            Value::Hb(hb) => hb.hash(h),
            _ => self.rank().hash(h),
        }
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = String::new();
        match self.show(&mut out, true) {
            Ok(()) => f.write_str(&out),
            Err(_) => f.write_str("?"),
        }
    }
}
