use std::cmp::Ordering;
use std::fmt;
use std::hash::Hash;
use std::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Rem, RemAssign, Sub, SubAssign};

use crate::check::rows::{Take, Words};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Big {
    neg: bool,
    limbs: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Repr {
    Small(i128),
    Big(Box<Big>),
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Int(Repr);

impl Default for Int {
    fn default() -> Self {
        Int(Repr::Small(0))
    }
}

impl Int {
    pub fn zero() -> Self {
        Self::default()
    }

    pub fn new(value: i128) -> Self {
        Int(Repr::Small(value))
    }

    pub(crate) fn is_zero(&self) -> bool {
        matches!(self.0, Repr::Small(0))
    }

    fn to_parts(&self) -> (bool, Vec<u32>) {
        match &self.0 {
            Repr::Small(v) => {
                let neg = *v < 0;
                let mag = v.unsigned_abs();
                (neg, u128_to_limbs(mag))
            }
            Repr::Big(b) => (b.neg, b.limbs.clone()),
        }
    }

    fn from_parts(neg: bool, mut limbs: Vec<u32>) -> Self {
        trim(&mut limbs);
        if limbs.is_empty() {
            return Int(Repr::Small(0));
        }
        if limbs.len() <= 4 {
            let mut mag = 0u128;
            for (i, &limb) in limbs.iter().enumerate() {
                mag |= u128::from(limb) << (i * 32);
            }
            if !neg && mag <= i128::MAX as u128 {
                return Int(Repr::Small(mag as i128));
            }
            if neg && mag <= (i128::MAX as u128) + 1 {
                return Int(Repr::Small(0u128.wrapping_sub(mag) as i128));
            }
        }
        Int(Repr::Big(Box::new(Big { neg, limbs })))
    }
}

fn trim(limbs: &mut Vec<u32>) {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
}

fn u128_to_limbs(mut v: u128) -> Vec<u32> {
    let mut out = Vec::new();
    while v != 0 {
        out.push(v as u32);
        v >>= 32;
    }
    out
}

fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| {
        for (&x, &y) in a.iter().rev().zip(b.iter().rev()) {
            match x.cmp(&y) {
                Ordering::Equal => {}
                ord => return ord,
            }
        }
        Ordering::Equal
    })
}

fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len + 1);
    let mut carry = 0u64;
    for i in 0..len {
        let x = u64::from(a.get(i).copied().unwrap_or(0));
        let y = u64::from(b.get(i).copied().unwrap_or(0));
        let sum = x + y + carry;
        out.push(sum as u32);
        carry = sum >> 32;
    }
    if carry != 0 {
        out.push(carry as u32);
    }
    trim(&mut out);
    out
}

fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0i64;
    for (i, &limb) in a.iter().enumerate() {
        let x = i64::from(limb);
        let y = i64::from(b.get(i).copied().unwrap_or(0));
        let mut diff = x - y - borrow;
        if diff < 0 {
            diff += 1i64 << 32;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out.push(diff as u32);
    }
    trim(&mut out);
    out
}

fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u32; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u64;
        let x = u64::from(x);
        for (j, &y) in b.iter().enumerate() {
            let prod = x * u64::from(y) + u64::from(out[i + j]) + carry;
            out[i + j] = prod as u32;
            carry = prod >> 32;
        }
        let mut k = i + b.len();
        while carry != 0 {
            let sum = u64::from(out[k]) + carry;
            out[k] = sum as u32;
            carry = sum >> 32;
            k += 1;
        }
    }
    trim(&mut out);
    out
}

fn shl1_mag(a: &mut Vec<u32>) {
    let mut carry = 0u32;
    for limb in a.iter_mut() {
        let next = *limb >> 31;
        *limb = (*limb << 1) | carry;
        carry = next;
    }
    if carry != 0 {
        a.push(carry);
    }
}

fn div_rem_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
    assert!(!b.is_empty(), "attempt to divide by zero");
    if cmp_mag(a, b) == Ordering::Less {
        return (Vec::new(), a.to_vec());
    }
    let top_bits = a.len() * 32 - a.last().unwrap().leading_zeros() as usize;
    let mut q = vec![0u32; a.len()];
    let mut r: Vec<u32> = Vec::new();
    for bit_idx in (0..top_bits).rev() {
        shl1_mag(&mut r);
        let bit = (a[bit_idx / 32] >> (bit_idx % 32)) & 1;
        if bit != 0 {
            if r.is_empty() {
                r.push(1);
            } else {
                r[0] |= 1;
            }
        }
        if cmp_mag(&r, b) != Ordering::Less {
            r = sub_mag(&r, b);
            q[bit_idx / 32] |= 1u32 << (bit_idx % 32);
        }
    }
    trim(&mut q);
    trim(&mut r);
    (q, r)
}

fn div_small_u32(a: &mut Vec<u32>, d: u32) -> u32 {
    let mut rem = 0u64;
    let d64 = u64::from(d);
    for limb in a.iter_mut().rev() {
        let cur = (rem << 32) | u64::from(*limb);
        *limb = (cur / d64) as u32;
        rem = cur % d64;
    }
    trim(a);
    rem as u32
}

impl Ord for Int {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => a.cmp(b),
            (Repr::Small(_), Repr::Big(b)) => if b.neg { Ordering::Greater } else { Ordering::Less },
            (Repr::Big(a), Repr::Small(_)) => if a.neg { Ordering::Less } else { Ordering::Greater },
            (Repr::Big(a), Repr::Big(b)) => match (a.neg, b.neg) {
                (true, false) => Ordering::Less,
                (false, true) => Ordering::Greater,
                (false, false) => cmp_mag(&a.limbs, &b.limbs),
                (true, true) => cmp_mag(&b.limbs, &a.limbs),
            },
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq<&Int> for Int {
    fn eq(&self, other: &&Int) -> bool {
        self == *other
    }
}

impl PartialEq<Int> for &Int {
    fn eq(&self, other: &Int) -> bool {
        *self == other
    }
}

impl PartialOrd<&Int> for Int {
    fn partial_cmp(&self, other: &&Int) -> Option<Ordering> {
        Some(self.cmp(*other))
    }
}

impl PartialOrd<Int> for &Int {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some((*self).cmp(other))
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Repr::Small(v) => write!(f, "{v}"),
            Repr::Big(b) => {
                let mut tmp = b.limbs.clone();
                let mut chunks = Vec::new();
                while !tmp.is_empty() {
                    chunks.push(div_small_u32(&mut tmp, 1_000_000_000));
                }
                if b.neg {
                    f.write_str("-")?;
                }
                if let Some((&last, rest)) = chunks.split_last() {
                    write!(f, "{last}")?;
                    for &chunk in rest.iter().rev() {
                        write!(f, "{chunk:09}")?;
                    }
                } else {
                    f.write_str("0")?;
                }
                Ok(())
            }
        }
    }
}

impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl Words for Int {
    fn put(&self, out: &mut Vec<u64>) {
        match &self.0 {
            Repr::Small(v) => {
                out.push(0);
                v.put(out);
            }
            Repr::Big(b) => {
                out.push(if b.neg { 2 } else { 1 });
                out.push(b.limbs.len() as u64);
                for &limb in &b.limbs {
                    out.push(u64::from(limb));
                }
            }
        }
    }

    fn take(input: &mut Take<'_>) -> Option<Self> {
        match input.word()? {
            0 => Some(Int(Repr::Small(i128::take(input)?))),
            tag @ (1 | 2) => {
                let len = usize::try_from(input.word()?).ok()?;
                let raw = input.words(len)?;
                let mut limbs = Vec::with_capacity(len);
                for &w in raw {
                    limbs.push(u32::try_from(w).ok()?);
                }
                Some(Int::from_parts(tag == 2, limbs))
            }
            _ => None,
        }
    }
}

macro_rules! impl_from_int {
    ($($t:ty),*) => {$(
        impl From<$t> for Int {
            fn from(v: $t) -> Self {
                Int(Repr::Small(v as i128))
            }
        }
    )*};
}

impl_from_int!(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, i128);

impl Neg for &Int {
    type Output = Int;
    fn neg(self) -> Int {
        match &self.0 {
            Repr::Small(v) => match v.checked_neg() {
                Some(n) => Int(Repr::Small(n)),
                None => Int::from_parts(false, u128_to_limbs(v.unsigned_abs())),
            },
            Repr::Big(b) => Int::from_parts(!b.neg, b.limbs.clone()),
        }
    }
}

impl Neg for Int {
    type Output = Int;
    fn neg(self) -> Int {
        -&self
    }
}

fn add_ref(a: &Int, b: &Int) -> Int {
    if let (Repr::Small(x), Repr::Small(y)) = (&a.0, &b.0) {
        if let Some(s) = x.checked_add(*y) {
            return Int(Repr::Small(s));
        }
    }
    let (an, am) = a.to_parts();
    let (bn, bm) = b.to_parts();
    if an == bn {
        Int::from_parts(an, add_mag(&am, &bm))
    } else {
        match cmp_mag(&am, &bm) {
            Ordering::Equal => Int::zero(),
            Ordering::Greater => Int::from_parts(an, sub_mag(&am, &bm)),
            Ordering::Less => Int::from_parts(bn, sub_mag(&bm, &am)),
        }
    }
}

fn sub_ref(a: &Int, b: &Int) -> Int {
    if let (Repr::Small(x), Repr::Small(y)) = (&a.0, &b.0) {
        if let Some(d) = x.checked_sub(*y) {
            return Int(Repr::Small(d));
        }
    }
    let neg_b = -b;
    add_ref(a, &neg_b)
}

fn mul_ref(a: &Int, b: &Int) -> Int {
    if a.is_zero() || b.is_zero() {
        return Int::zero();
    }
    if let (Repr::Small(x), Repr::Small(y)) = (&a.0, &b.0) {
        if let Some(p) = x.checked_mul(*y) {
            return Int(Repr::Small(p));
        }
    }
    let (an, am) = a.to_parts();
    let (bn, bm) = b.to_parts();
    Int::from_parts(an != bn, mul_mag(&am, &bm))
}

fn div_ref(a: &Int, b: &Int) -> Int {
    assert!(!b.is_zero(), "attempt to divide by zero");
    if let (Repr::Small(x), Repr::Small(y)) = (&a.0, &b.0) {
        if let Some(q) = x.checked_div(*y) {
            return Int(Repr::Small(q));
        }
    }
    let (an, am) = a.to_parts();
    let (bn, bm) = b.to_parts();
    let (q, _) = div_rem_mag(&am, &bm);
    Int::from_parts(an != bn, q)
}

fn rem_ref(a: &Int, b: &Int) -> Int {
    assert!(!b.is_zero(), "attempt to calculate the remainder with a divisor of zero");
    if let (Repr::Small(x), Repr::Small(y)) = (&a.0, &b.0) {
        if let Some(r) = x.checked_rem(*y) {
            return Int(Repr::Small(r));
        }
        return Int::zero();
    }
    let (an, am) = a.to_parts();
    let (_, bm) = b.to_parts();
    let (_, r) = div_rem_mag(&am, &bm);
    Int::from_parts(an, r)
}

macro_rules! impl_binop {
    ($Trait:ident, $method:ident, $AssignTrait:ident, $assign_method:ident, $func:ident) => {
        impl $Trait<&Int> for &Int {
            type Output = Int;
            fn $method(self, rhs: &Int) -> Int { $func(self, rhs) }
        }
        impl $Trait<Int> for Int {
            type Output = Int;
            fn $method(self, rhs: Int) -> Int { $func(&self, &rhs) }
        }
        impl $Trait<&Int> for Int {
            type Output = Int;
            fn $method(self, rhs: &Int) -> Int { $func(&self, rhs) }
        }
        impl $Trait<Int> for &Int {
            type Output = Int;
            fn $method(self, rhs: Int) -> Int { $func(self, &rhs) }
        }
        impl $AssignTrait<Int> for Int {
            fn $assign_method(&mut self, rhs: Int) { *self = $func(self, &rhs); }
        }
        impl $AssignTrait<&Int> for Int {
            fn $assign_method(&mut self, rhs: &Int) { *self = $func(self, rhs); }
        }
    };
}

impl_binop!(Add, add, AddAssign, add_assign, add_ref);
impl_binop!(Sub, sub, SubAssign, sub_assign, sub_ref);
impl_binop!(Mul, mul, MulAssign, mul_assign, mul_ref);
impl_binop!(Div, div, DivAssign, div_assign, div_ref);
impl_binop!(Rem, rem, RemAssign, rem_assign, rem_ref);

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::Hasher;

    fn hash_of(v: &Int) -> u64 {
        let mut h = DefaultHasher::new();
        v.hash(&mut h);
        h.finish()
    }

    #[test]
    fn arithmetic_grows_past_i128_and_normalizes_back() {
        let mut x = Int::from(u64::MAX);
        x = &x * &x;
        x = &x * &x;
        assert!(x > Int::new(i128::MAX));
        assert_eq!(x.to_string(), "115792089237316195398462578067141184799968521174335529155754622898352762650625");
        let back = &x - &x;
        assert_eq!(back, Int::zero());
        assert_eq!(hash_of(&back), hash_of(&Int::zero()));
        assert_eq!(Int::new(i128::MIN) / Int::new(-1), -&Int::new(i128::MIN));
    }

    #[test]
    fn negative_div_and_rem_truncate_toward_zero() {
        assert_eq!(Int::new(-7) / Int::new(3), Int::new(-2));
        assert_eq!(Int::new(-7) % Int::new(3), Int::new(-1));
        assert_eq!(Int::new(7) / Int::new(-3), Int::new(-2));
        assert_eq!(Int::new(7) % Int::new(-3), Int::new(1));
        assert_eq!(Int::new(-7) / Int::new(-3), Int::new(2));
        assert_eq!(Int::new(-7) % Int::new(-3), Int::new(-1));
    }

    #[test]
    fn ordering_and_words_round_trip_across_small_and_big() {
        let big = Int::from(u64::MAX) * Int::from(u64::MAX) * Int::from(10u64);
        let neg_big = -&big;
        let vals = [neg_big, Int::new(i128::MIN), Int::new(-5), Int::zero(), Int::new(5), Int::new(i128::MAX), big];
        for pair in vals.windows(2) {
            assert!(pair[0] < pair[1], "{} should be < {}", pair[0], pair[1]);
        }
        for v in &vals {
            let mut words = Vec::new();
            v.put(&mut words);
            let mut take = Take::new(&words);
            assert_eq!(Int::take(&mut take).as_ref(), Some(v));
            assert!(take.is_empty());
        }
    }
}
