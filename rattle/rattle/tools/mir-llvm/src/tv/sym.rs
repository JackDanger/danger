//! Symbolic values shared by the independently decoded MIR, LLVM and
//! instruction semantics. Booleans are one-bit words. Only memory has width
//! zero: it maps a 64-bit byte address to an eight-bit value.
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bv(pub(super) Rc<Expr>);

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Expr {
    pub bits: u32,
    pub term: Term,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Term {
    Lit(u128),
    Var(String),
    Op(&'static str, Vec<Bv>),
    Extract(u32, u32, Bv),
    Extend(bool, Bv),
}

macro_rules! binary {
    ($($name:ident: $op:literal),+ $(,)?) => {$(
        pub fn $name(&self, b: &Self) -> Self {
            assert_eq!(self.bits(), b.bits());
            Self::op(self.bits(), $op, &[self, b])
        }
    )+}
}
macro_rules! compare {
    ($($name:ident: $op:literal),+ $(,)?) => {$(
        pub fn $name(&self, b: &Self) -> Self {
            assert_eq!(self.bits(), b.bits());
            Self::op(1, $op, &[self,b])
        }
    )+}
}

impl Bv {
    fn term(bits: u32, term: Term) -> Self {
        Self(Rc::new(Expr { bits, term }))
    }
    fn op(bits: u32, op: &'static str, xs: &[&Self]) -> Self {
        Self::term(bits, Term::Op(op, xs.iter().copied().cloned().collect()))
    }
    pub fn bits(&self) -> u32 {
        self.0.bits
    }
    pub fn lit(bits: u32, value: u128) -> Self {
        assert!(bits > 0);
        Self::term(
            bits,
            Term::Lit(if bits >= 128 {
                value
            } else {
                value & ((1u128 << bits) - 1)
            }),
        )
    }
    pub fn bool(b: bool) -> Self {
        Self::lit(1, u128::from(b))
    }
    pub fn var(bits: u32, name: &str) -> Self {
        assert!(bits > 0);
        Self::term(bits, Term::Var(name.into()))
    }
    pub fn constant(&self) -> Option<u128> {
        if let Term::Lit(x) = self.0.term {
            Some(x)
        } else {
            None
        }
    }
    pub fn swap_bytes(&self) -> Self {
        let mut word = self.extract(7, 0);
        for lo in (8..self.bits()).step_by(8) {
            word = word.concat(&self.extract(lo + 7, lo));
        }
        word
    }
    pub fn in_range(&self, lo: &Self, hi: &Self) -> Self {
        assert_eq!(self.bits(), lo.bits());
        assert_eq!(self.bits(), hi.bits());
        Self::op(1, "in_range", &[self, lo, hi])
    }
    pub fn population(&self) -> Self {
        Self::op(self.bits(), "ctpop", &[self])
    }
    pub fn not(&self) -> Self {
        Self::op(self.bits(), "bvnot", &[self])
    }
    pub fn neg(&self) -> Self {
        Self::op(self.bits(), "bvneg", &[self])
    }
    binary!(add:"bvadd", sub:"bvsub", mul:"bvmul", and:"bvand", or:"bvor", xor:"bvxor",
        shl:"bvshl", lshr:"bvlshr", ashr:"bvashr", udiv:"bvudiv", sdiv:"bvsdiv",
        urem:"bvurem", srem:"bvsrem");
    compare!(eqv:"=", ne:"distinct", ult:"bvult", ule:"bvule", ugt:"bvugt", uge:"bvuge",
        slt:"bvslt", sle:"bvsle", sgt:"bvsgt", sge:"bvsge");
    pub fn ite(&self, yes: &Self, no: &Self) -> Self {
        assert_eq!(self.bits(), 1);
        assert_eq!(yes.bits(), no.bits());
        match self.constant() {
            Some(1) => yes.clone(),
            Some(0) => no.clone(),
            _ => Self::op(yes.bits(), "ite", &[self, yes, no]),
        }
    }
    pub fn concat(&self, low: &Self) -> Self {
        Self::op(self.bits() + low.bits(), "concat", &[self, low])
    }
    pub fn extract(&self, hi: u32, lo: u32) -> Self {
        assert!(lo <= hi && hi < self.bits());
        if lo == 0 && hi + 1 == self.bits() {
            return self.clone();
        }
        if let Some(n) = self.constant() {
            return Self::lit(hi + 1 - lo, n.checked_shr(lo).unwrap_or(0));
        }
        Self::term(hi + 1 - lo, Term::Extract(hi, lo, self.clone()))
    }
    pub fn trunc(&self, bits: u32) -> Self {
        self.extract(bits - 1, 0)
    }
    fn extend(&self, sign: bool, bits: u32) -> Self {
        assert!(bits >= self.bits());
        if bits == self.bits() {
            return self.clone();
        }
        if !sign && let Some(n) = self.constant() {
            return Self::lit(bits, n);
        }
        Self::term(bits, Term::Extend(sign, self.clone()))
    }
    pub fn sext(&self, bits: u32) -> Self {
        self.extend(true, bits)
    }
    pub fn zext(&self, bits: u32) -> Self {
        self.extend(false, bits)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Param {
    Int {
        bits: u32,
        signed: bool,
    },
    /// The index of the corresponding byte count in the flattened arguments.
    Ptr {
        len: usize,
        writable: bool,
    },
}

impl Param {
    pub fn bits(&self) -> u32 {
        match self {
            Self::Int { bits, .. } => *bits,
            Self::Ptr { .. } => 64,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Sig {
    pub name: String,
    pub params: Vec<Param>,
    /// Zero denotes a unit result. Such functions have no ABI result register.
    pub ret: u32,
    pub signed: bool,
}

impl Sig {
    /// The observation for () is the sole value false, distinct from
    /// an ABI boolean result. Never construct an SMT zero-width word.
    pub fn observation_bits(&self) -> u32 {
        self.ret.max(1)
    }
    pub fn args(&self) -> Vec<Bv> {
        self.params
            .iter()
            .enumerate()
            .map(|(i, p)| Bv::var(p.bits(), &format!("arg{i}")))
            .collect()
    }
    /// Valid byte slices (including zero-length slices). Shared slices may
    /// alias one another; each mutable borrow is exclusive at the boundary.
    pub fn valid(&self, args: &[Bv]) -> Bv {
        let zero = Bv::lit(64, 0);
        let mut valid = Bv::bool(true);
        for (i, p) in self.params.iter().enumerate() {
            let Param::Ptr { len, writable } = p else {
                continue;
            };
            let start = &args[i];
            let n = &args[*len];
            let end = start.add(n);
            valid = valid
                .and(&start.ne(&zero))
                .and(&n.sge(&zero))
                .and(&start.ule(&end));
            for (j, other) in self.params[..i].iter().enumerate() {
                let Param::Ptr {
                    len: len2,
                    writable: write2,
                } = other
                else {
                    continue;
                };
                if *writable || *write2 {
                    let either_empty = n.eqv(&zero).or(&args[*len2].eqv(&zero));
                    let apart = end.ule(&args[j]).or(&args[j].add(&args[*len2]).ule(start));
                    valid = valid.and(&either_empty.or(&apart));
                }
            }
        }
        valid
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mem {
    pub(super) array: Bv,
    pub(super) writes: Vec<(Bv, Bv)>,
}

impl Mem {
    pub fn input() -> Self {
        Self {
            array: Bv::term(0, Term::Var("heap".into())),
            writes: Vec::new(),
        }
    }
    fn address(addr: &Bv, i: u32) -> Bv {
        assert_eq!(addr.bits(), 64);
        if i == 0 {
            addr.clone()
        } else {
            addr.add(&Bv::lit(64, i.into()))
        }
    }
    pub fn load(&self, addr: &Bv, bits: u32) -> Bv {
        assert!(bits > 0 && bits.is_multiple_of(8));
        let byte = |i| Bv::op(8, "select", &[&self.array, &Self::address(addr, i)]);
        (1..bits / 8).fold(byte(0), |x, i| byte(i).concat(&x))
    }
    pub fn store(&mut self, addr: &Bv, data: &Bv) {
        assert!(data.bits() > 0 && data.bits().is_multiple_of(8));
        for i in 0..data.bits() / 8 {
            let a = Self::address(addr, i);
            let b = data.extract(8 * i + 7, 8 * i);
            self.array = Bv::op(0, "store", &[&self.array, &a, &b]);
            self.writes.push((a, b));
        }
    }
}

#[derive(Clone, Debug)]
pub struct State {
    pub path: Bv,
    pub bad: Bv,
    // A translation outside the lifter's scope is a failed obligation.
    // Keep the reason so we can distinguish an incomplete model from an
    // observed difference on a fully interpreted execution.
    pub incomplete: Option<String>,
    pub mem: Mem,
}

impl State {
    pub fn new() -> Self {
        Self {
            path: Bv::bool(true),
            bad: Bv::bool(false),
            incomplete: None,
            mem: Mem::input(),
        }
    }
    pub fn require(&mut self, valid: &Bv) {
        self.bad = self.bad.or(&valid.not())
    }
    pub fn assume(&mut self, condition: &Bv) {
        self.path = self.path.and(condition)
    }
    /// Select a byte from a finite set of initialized, private cells.
    /// Absence, including every offset outside the reservation, is a
    /// failed obligation. The default value cannot define a successful read.
    pub fn local_byte<'a>(
        &mut self,
        offset: &Bv,
        cells: impl IntoIterator<Item = (u64, &'a Bv)>,
    ) -> Result<Bv, String> {
        let mut found = Bv::bool(false);
        let mut value = Bv::lit(8, 0);
        for (index, cell) in cells {
            if cell.bits() != 8 || offset.bits() != 64 {
                return Err("invalid private byte access".into());
            }
            let hit = offset.eqv(&Bv::lit(64, index.into()));
            found = found.or(&hit);
            value = hit.ite(cell, &value);
        }
        self.require(&found);
        Ok(value)
    }

    pub fn access(&mut self, sig: &Sig, args: &[Bv], addr: &Bv, bytes: u32, write: bool) {
        assert!(bytes > 0);
        let size = Bv::lit(64, bytes.into());
        let mut ok = Bv::bool(false);
        for (i, p) in sig.params.iter().enumerate() {
            let Param::Ptr { len, writable } = p else {
                continue;
            };
            if write && !*writable {
                continue;
            }
            let n = &args[*len];
            let offset = addr.sub(&args[i]);
            ok = ok.or(&size.ule(n).and(&offset.ule(&n.sub(&size))));
        }
        self.require(&ok);
    }
}

#[derive(Clone, Debug)]
pub struct Exit {
    pub state: State,
    pub value: Bv,
}

#[derive(Clone, Debug)]
pub struct Plan {
    pub n: Bv,
    pub reverse: Option<u64>,
}

impl Plan {
    pub fn cursor(&self) -> Bv {
        Bv::var(64, "cursor")
    }
    pub fn acc(&self) -> Option<Bv> {
        self.reverse.map(|_| Bv::var(32, "acc"))
    }
}

#[derive(Clone, Debug)]
pub struct Segments {
    pub entry: Vec<Edge>,
    pub bodies: Vec<Body>,
}
#[derive(Clone, Debug)]
pub struct Body {
    pub width: u32,
    pub edges: Vec<Edge>,
}
#[derive(Clone, Debug)]
pub struct Edge {
    pub state: State,
    pub end: End,
}
#[derive(Clone, Debug)]
pub enum End {
    Ret(Bv),
    Next {
        width: u32,
        cursor: Bv,
        acc: Option<Bv>,
    },
}

/// Propose a pure, single-byte function for vector induction. Substitute
/// non-byte inputs and replace byte reads with a single abstract value. This
/// only produces a candidate. Its universal specification is then proved on
/// the original MIR, with unconstrained input memory, addresses and lengths.
impl Bv {
    pub(super) fn byte_candidate(&self, byte: &Bv) -> Self {
        match &self.0.term {
            Term::Var(name) if name == "cursor" => Self::lit(64, 0),
            Term::Var(name) if name == "arg2" => Self::lit(64, 2),
            Term::Var(_) if self.bits() > 0 => Self::lit(self.bits(), 1),
            Term::Op("select", _) => byte.clone(),
            Term::Op(op, xs) => Self::term(
                self.bits(),
                Term::Op(op, xs.iter().map(|x| x.byte_candidate(byte)).collect()),
            ),
            Term::Extend(signed, x) => x.byte_candidate(byte).extend(*signed, self.bits()),
            Term::Extract(hi, lo, x) => x.byte_candidate(byte).extract(*hi, *lo),
            _ => self.clone(),
        }
    }
}
