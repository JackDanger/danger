//! Translate a small counterexample DAG directly to a closed AnTT theorem.
//!
//! This is independent of the solver's answer and of SMT-LIB syntax. Its
//! trusted boundary is the encoding below, including the representation of
//! each fixed-width operation. AnTT still has to check the resulting proof.
//! Rendering a candidate is not evidence of validity. Unsupported operations
//! and oversized problems return errors to the caller.
use super::sym::{Bv, Expr, Term};
use std::collections::HashMap;
use std::fmt::Write as _;
use std::rc::Rc;

pub(super) mod arithmetic;
mod reduce;
const MAX_NODES: usize = 1024;
const MAX_HEAP_NODES: usize = 640;
const MAX_DEPTH: usize = 900;

type Result<T> = std::result::Result<T, String>;

fn ty(w: u32) -> &'static str {
    match w {
        0 => "(ℕ → ℕ)",
        1 => "Bool",
        _ => "ℕ",
    }
}

pub(super) fn pow2(w: u32) -> String {
    if w == 128 {
        "340282366920938463463374607431768211456".into()
    } else {
        (1u128 << w).to_string()
    }
}

fn natural(x: &str, bits: u32) -> String {
    if bits == 1 {
        format!("(cond {x} 1 0)")
    } else {
        x.into()
    }
}

fn literal(w: u32, x: u128) -> String {
    if w == 1 {
        (x != 0).to_string()
    } else {
        x.to_string()
    }
}

#[derive(Default)]
struct Printer {
    // The borrowed root keeps every visited node alive for this traversal.
    visited: HashMap<*const Expr, String>,
    shared: HashMap<(u32, String), String>,
    inputs: Vec<(String, u32)>,
    lets: String,
    factor: bool,
    lanes: Vec<String>,
    byte: Option<Vec<Bv>>,
}

// A 32-bit register write can pass through the 64-bit parent before
// an 8-bit read. Follow only extensions and low extracts that preserve
// every requested bit. High-half reads must keep their right shift.
fn low_product(mut v: &Bv, bits: u32) -> Option<(&Bv, &Bv)> {
    for _ in 0..16 {
        if v.bits() <= bits {
            return None;
        }
        match &v.0.term {
            Term::Extend(_, inner) | Term::Extract(_, 0, inner) => v = inner,
            Term::Op("bvmul", xs) => {
                let [x, y] = xs.as_slice() else {
                    return None;
                };
                return (x.bits() == v.bits() && y.bits() == v.bits()).then_some((x, y));
            }
            _ => return None,
        }
    }
    None
}

impl Printer {
    // Exact word identities keep the arithmetic goal small. For instance
    // a store preserves its input array iff the overwritten byte is equal.
    fn special(&mut self, v: &Bv, depth: usize) -> Result<Option<String>> {
        let next = depth + 1;
        let bits = v.bits();
        if let Some(reads) = &mut self.byte
            && matches!(&v.0.term, Term::Op("select", _))
            && bits == 8
        {
            reads.push(v.clone());
            return Ok(Some("(byte % 256)".into()));
        }
        if self.factor
            && bits == 1
            && let Some((rest, base, cursor, mask)) = reduce::pointer_run(v)
        {
            let prefix = self.expr(rest, next)?;
            let addr = self.expr(base, next)?;
            let pos = self.expr(cursor, next)?;
            // pointer_run accepts exactly 1..2^k - 1. Use the predicate
            // that cursor_sound and cursor_complete prove in the bundled
            // theorem, rather than re-encoding either arithmetic test.
            let k = (mask + 1).trailing_zeros();
            return Ok(Some(format!("({prefix} || cursor_fault {addr} {pos} {k})")));
        }
        // Factor repeated obligations that refer to just one byte. All
        // occurrences must have precisely the same printed select; inputs
        // outside the byte are forbidden. AnTT proves the predicate for
        // *every* byte before it can be replaced by true in control.
        if self.factor && bits == 1 && matches!(&v.0.term, Term::Op("=" | "ite", _)) {
            let mut candidate = Printer {
                byte: Some(vec![]),
                ..Printer::default()
            };
            let root = candidate.expr(v, next)?;
            let selects = candidate.byte.unwrap();
            if candidate.inputs.is_empty()
                && let Some(first) = selects.first()
            {
                let arg = self.expr(first, next)?;
                let mut same = true;
                for other in &selects[1..] {
                    if self.expr(other, next)? != arg {
                        same = false;
                        break;
                    }
                }
                if same {
                    let lane = format!("{}    {root}", candidate.lets);
                    let i = if let Some(i) = self.lanes.iter().position(|tpl| *tpl == lane) {
                        i
                    } else {
                        if self.lanes.len() >= 4 {
                            return Err("native lane budget".into());
                        }
                        self.lanes.push(lane);
                        self.lanes.len() - 1
                    };
                    return Ok(Some(format!("(f{i} {arg})")));
                }
            }
        }
        // Testing one bit of a literal shifted by a variable amount
        // reduces to membership in the literal's set-bit positions.
        if let Term::Extract(0, 0, a) = &v.0.term
            && let Term::Op("bvlshr", pair) = &a.0.term
            && let [word, offset] = pair.as_slice()
            && let Some(mask) = word.constant()
            && mask.count_ones() <= 16
            && offset.bits() > 1
        {
            let shift = self.expr(offset, next)?;
            let mut result = "false".to_string();
            for i in 0..word.bits() {
                if mask & (1u128 << i) != 0 {
                    result = format!("((eqb {shift} {i}) || {result})");
                }
            }
            return Ok(Some(result));
        }
        if let Term::Extract(hi, 0, a) = &v.0.term
            && *hi + 1 == bits
        {
            // Keep the signed extensions and both reductions visible
            // in the kernel query. product_low_eq proves their effect
            // even when a machine multiply is wider than the LLVM word.
            if bits > 1
                && let Some((x, y)) = low_product(a, bits)
            {
                let factor = pow2(x.bits() - bits);
                let x = self.expr(x, next)?;
                let y = self.expr(y, next)?;
                return Ok(Some(format!(
                    "(product_low {} {factor} {x} {y})",
                    pow2(bits)
                )));
            }
            if let Term::Extend(_, x) = &a.0.term
                && x.bits() == bits
            {
                return self.expr(x, next).map(Some);
            }
            if let Term::Op("concat", xs) = &a.0.term
                && let [_, lo] = xs.as_slice()
                && lo.bits() == bits
            {
                return self.expr(lo, next).map(Some);
            }
        }
        let Term::Op(op, xs) = &v.0.term else {
            return Ok(None);
        };
        let [a, b] = xs.as_slice() else {
            return Ok(None);
        };
        if matches!(*op, "=" | "distinct") && a.bits() == 0 && b.bits() == 0 {
            // The AnTT byte_store_exact and paired_store_exact theorems
            // quantify arbitrary 64-bit addresses, including coincident
            // ones. They apply only to updates of a common input array.
            fn update(v: &Bv) -> Option<(&Bv, &Bv, &Bv)> {
                if let Term::Op("store", xs) = &v.0.term
                    && let [base, addr, value] = xs.as_slice()
                    && base.bits() == 0
                    && addr.bits() == 64
                    && value.bits() == 8
                {
                    Some((base, addr, value))
                } else {
                    None
                }
            }
            for (store, other) in [(a, b), (b, a)] {
                let Some((base, addr, value)) = update(store) else {
                    continue;
                };
                let peer = if base == other {
                    None
                } else if let Some((input, dest, data)) = update(other)
                    && input == base
                {
                    Some((dest, data))
                } else {
                    continue;
                };
                let heap = self.expr(base, next)?;
                let index = self.expr(addr, next)?;
                let byte = self.expr(value, next)?;
                let same = if let Some((dest, data)) = peer {
                    let to = self.expr(dest, next)?;
                    let val = self.expr(data, next)?;
                    format!("(same_updates {heap} {index} {byte} {to} {val})")
                } else {
                    format!("(preserves_byte {heap} {index} {byte})")
                };
                return Ok(Some(if *op == "=" {
                    same
                } else {
                    format!("(not {same})")
                }));
            }
            return Err("unrelated native arrays require an observation address".into());
        }
        // Modular subtraction is zero precisely on equal bit patterns.
        // A signed remainder vanishes iff the divisor divides the magnitude.
        // For d=2^k dividing the word modulus, testing unsigned bits suffices.
        if bits == 1 && a.bits() > 1 && b.constant() == Some(0) {
            if *op == "bvsge" || *op == "bvslt" {
                let sign = format!("(ltb {} {})", self.expr(a, next)?, pow2(a.bits() - 1));
                return Ok(Some(if *op == "bvsge" {
                    sign
                } else {
                    format!("(not {sign})")
                }));
            }
            if matches!(*op, "=" | "distinct") {
                let same = if let Term::Op("bvsub", parts) = &a.0.term
                    && let [x, y] = parts.as_slice()
                {
                    Some(format!(
                        "(eqb {} {})",
                        self.expr(x, next)?,
                        self.expr(y, next)?
                    ))
                } else if let Term::Op("bvsrem", parts) = &a.0.term
                    && let [x, d] = parts.as_slice()
                    && let Some(d) = d.constant()
                    && d > 0
                    && d < (1u128 << (x.bits() - 1))
                {
                    let s = self.expr(x, next)?;
                    let magnitude = if d.is_power_of_two() {
                        s
                    } else {
                        format!(
                            "(cond (ltb {s} {}) {s} ({} - {s}))",
                            pow2(x.bits() - 1),
                            pow2(x.bits())
                        )
                    };
                    Some(format!("(eqb ({magnitude} % {d}) 0)"))
                } else {
                    None
                };
                if let Some(s) = same {
                    return Ok(Some(if *op == "=" { s } else { format!("(not {s})") }));
                }
            }
        }
        // A contiguous mask is a digit slice, shifted back into place.
        // A masked one-hot word is zero unless the shift selects a set bit.
        if bits > 1 && *op == "bvand" {
            let mask = match &b.0.term {
                Term::Lit(k) => Some(*k),
                Term::Op("bvnot", y) if y.len() == 1 => {
                    y[0].constant().map(|n| (!n) & (u128::MAX >> (128 - bits)))
                }
                _ => None,
            };
            if let Some(mask) = mask {
                if mask == 0 {
                    return Ok(Some("0".into()));
                }
                let k = mask.trailing_zeros();
                let shifted = mask >> k;
                if shifted & shifted.wrapping_add(1) == 0 {
                    let x = self.expr(a, next)?;
                    let places = shifted.trailing_ones();
                    let word = if k == 0 {
                        x
                    } else {
                        format!("({x} / {})", pow2(k))
                    };
                    let value = if k + places == bits {
                        word
                    } else {
                        format!("({word} % {})", pow2(places))
                    };
                    return Ok(Some(if k == 0 {
                        value
                    } else {
                        format!("({value} * {})", pow2(k))
                    }));
                }
                let mut raw = a;
                if let Term::Extract(_, 0, z) = &raw.0.term
                    && let Term::Extend(_, x) = &z.0.term
                    && x.bits() == bits
                {
                    raw = x;
                }
                // Arithmetic shift by at least w-1 replicates the sign
                // across the whole word. The mask need not be contiguous.
                if let Term::Op("bvashr", xs) = &raw.0.term
                    && let [word, amount] = xs.as_slice()
                    && amount.constant().is_some_and(|n| n >= u128::from(bits - 1))
                {
                    let x = self.expr(word, next)?;
                    return Ok(Some(format!(
                        "(cond (ltb {x} {}) 0 {mask})",
                        pow2(bits - 1)
                    )));
                }
                if let Term::Op("bvshl", xs) = &raw.0.term
                    && let [one, b] = xs.as_slice()
                    && one.constant() == Some(1)
                    && mask.count_ones() <= 16
                {
                    let shift = self.expr(b, next)?;
                    let mut result = "0".to_string();
                    for i in 0..bits {
                        if mask & (1u128 << i) != 0 {
                            result = format!("(cond (eqb {shift} {i}) {} {result})", pow2(i));
                        }
                    }
                    return Ok(Some(result));
                }
            }
        }
        Ok(None)
    }

    fn expr(&mut self, v: &Bv, depth: usize) -> Result<String> {
        if depth > MAX_DEPTH || v.bits() > 128 {
            return Err("native certificate expression limit".into());
        }
        let ptr = Rc::as_ptr(&v.0);
        if let Some(s) = self.visited.get(&ptr) {
            return Ok(s.clone());
        }
        let w = v.bits();
        let body = if let Some(s) = self.special(v, depth)? {
            s
        } else {
            match &v.0.term {
                Term::Lit(n) if w != 0 => return Ok(literal(w, *n)),
                Term::Var(s) => {
                    // No names or source text are interpolated as AnTT syntax.
                    let i = if let Some(i) = self.inputs.iter().position(|(name, _)| s == name) {
                        if self.inputs[i].1 != w {
                            return Err("inconsistent variable width".into());
                        }
                        i
                    } else {
                        let i = self.inputs.len();
                        if i >= 8 {
                            return Err("native input budget".into());
                        }
                        self.inputs.push((s.clone(), w));
                        i
                    };
                    return Ok(format!("x{i}"));
                }
                Term::Extend(signed, x) if x.bits() > 0 && w > x.bits() => {
                    let s = self.expr(x, depth + 1)?;
                    if x.bits() == 1 {
                        let set = if *signed {
                            ((u128::MAX) >> (128 - w)).to_string()
                        } else {
                            "1".into()
                        };
                        format!("(cond {s} {set} 0)")
                    } else if *signed {
                        let diff = 0u128.wrapping_sub(1u128 << x.bits());
                        let diff = diff & (u128::MAX >> (128 - w));
                        format!("(cond (ltb {s} {}) {s} ({s} + {diff}))", pow2(x.bits() - 1))
                    } else {
                        s
                    }
                }
                Term::Extract(hi, lo, x) if *hi < x.bits() && lo <= hi && hi - lo + 1 == w => {
                    let x = self.expr(x, depth + 1)?;
                    let q = if *lo == 0 {
                        x
                    } else {
                        format!("{x} / {}", pow2(*lo))
                    };
                    if w == 1 {
                        format!("(eqb ({q} % 2) 1)")
                    } else {
                        format!("({q} % {})", pow2(w))
                    }
                }
                Term::Op("ctpop", xs) => {
                    let [word] = xs.as_slice() else {
                        return Err("invalid population arity".into());
                    };
                    if word.bits() != w || !matches!(w, 8 | 16 | 32 | 64) {
                        return Err("invalid population width".into());
                    }
                    format!("(population {w} {})", self.expr(word, depth + 1)?)
                }
                Term::Op(op, xs) => {
                    let names = xs
                        .iter()
                        .map(|x| self.expr(x, depth + 1))
                        .collect::<Result<Vec<_>>>()?;
                    let args: Vec<_> = xs
                        .iter()
                        .zip(&names)
                        .map(|(x, s)| (s.as_str(), x.bits()))
                        .collect();
                    self.apply(op, w, xs, &args)?
                }
                _ => return Err("invalid native proof term".into()),
            }
        };
        let key = (w, body);
        let name = if let Some(name) = self.shared.get(&key) {
            name.clone()
        } else {
            let i = self.shared.len();
            if i >= MAX_NODES {
                return Err("native certificate node budget".into());
            }
            let name = format!("t{i}");
            writeln!(self.lets, "    let {name} : {} = {} in", ty(w), key.1).unwrap();
            self.shared.insert(key, name.clone());
            name
        };
        self.visited.insert(ptr, name.clone());
        Ok(name)
    }

    fn apply(&mut self, op: &str, w: u32, xs: &[Bv], args: &[(&str, u32)]) -> Result<String> {
        match args {
            [(x, 1)] if op == "bvnot" && w == 1 => return Ok(format!("(not {x})")),
            [(x, n)] if *n == w && w > 1 && op == "bvnot" => {
                return Ok(format!("({} - {x})", u128::MAX >> (128 - w)));
            }
            [(x, n)] if *n == w && w > 1 && op == "bvneg" => {
                let m = pow2(w);
                return Ok(format!("(({m} - {x}) % {m})"));
            }
            [(x, n), (lo, a), (hi, b)]
                if op == "in_range" && w == 1 && *n > 0 && n == a && n == b =>
            {
                return Ok(format!(
                    "(in_range {} {} {} {})",
                    pow2(*n),
                    natural(x, *n),
                    natural(lo, *n),
                    natural(hi, *n)
                ));
            }
            [(c, 1), (y, a), (n, b)] if op == "ite" && *a == w && *b == w && w > 0 => {
                return Ok(format!("(cond {c} {y} {n})"));
            }
            // An arbitrary Nat -> Nat function reduced at every read
            // represents every array of 64-bit addresses to bytes.
            [(heap, 0), (addr, 64), (value, 8)] if op == "store" && w == 0 => {
                return Ok(format!("(write_byte {heap} {addr} {value})"));
            }
            [(heap, 0), (addr, 64)] if op == "select" && w == 8 => {
                return Ok(format!("({heap} {addr} % 256)"));
            }
            [(high, a), (low, b)] if op == "concat" && *a != 0 && *b != 0 && *a + *b == w => {
                return Ok(format!(
                    "({} * {} + {})",
                    natural(high, *a),
                    pow2(*b),
                    natural(low, *b)
                ));
            }
            _ => (),
        }
        let &[(x, n), (y, k)] = args else {
            return Err(format!("unsupported native operation {op}"));
        };
        if n == 0 || k != n {
            return Err("unsupported native operand widths".into());
        }
        if w == 1 && matches!(op, "=" | "distinct") {
            let eq = if n == 1 { "beq" } else { "eqb" };
            let same = format!("({eq} {x} {y})");
            return Ok(if op == "=" {
                same
            } else {
                format!("(not {same})")
            });
        }
        if w == 1
            && matches!(
                op,
                "bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge"
            )
        {
            // Rotating the most significant bit into the opposite half
            // places the signed words in unsigned ascending order.
            let key = |s| {
                let v = natural(s, n);
                if op.starts_with("bvs") {
                    format!("(({v} + {}) % {})", pow2(n - 1), pow2(n))
                } else {
                    v
                }
            };
            let (a, b) = if op.as_bytes()[3] == b'g' {
                (key(y), key(x))
            } else {
                (key(x), key(y))
            };
            let rel = if op.ends_with('t') { "ltb" } else { "leb" };
            return Ok(format!("({rel} {a} {b})"));
        }
        if w != n {
            return Err("native result width".into());
        }
        if w == 1 {
            return match op {
                "bvand" => Ok(format!("({x} && {y})")),
                "bvor" => Ok(format!("({x} || {y})")),
                "bvxor" => Ok(format!("(not (beq {x} {y}))")),
                _ => Err(format!("unsupported Boolean operation {op}")),
            };
        }
        let m = pow2(w);
        Ok(match op {
            "bvadd" | "bvsub" if xs[1].constant() == Some(0) => x.into(),
            "bvadd" if xs[0].constant() == Some(0) => y.into(),
            "bvadd" => format!("(({x} + {y}) % {m})"),
            "bvsub" => format!("(({x} + {m} - {y}) % {m})"),
            // For a negative dividend, re-encode its negated remainder.
            "bvsrem"
                if xs[1]
                    .constant()
                    .is_some_and(|n| n > 0 && n < (1u128 << (w - 1))) =>
            {
                format!(
                    "(cond (ltb {x} {}) ({x} % {y}) (({m} - (({m} - {x}) % {y})) % {m}))",
                    pow2(w - 1)
                )
            }
            "bvashr" if xs[1].constant().is_some() => {
                // Floor division, with sign extension of the high bits.
                // Shifts past the width saturate to zero or all ones.
                let amount = xs[1].constant().unwrap().min(u128::from(w)) as u32;
                let lo = pow2(amount);
                let fill = pow2(w - amount);
                format!(
                    "({x} / {lo} + cond (ltb {x} {}) 0 ({m} - {fill}))",
                    pow2(w - 1)
                )
            }
            "bvashr" => {
                let half = pow2(w - 1);
                // Saturate before exponentiation even for an untrusted,
                // out-of-range count. A negative word shifts in ones.
                let divisor = format!("(2 ^ (cond (ltb {y} {w}) {y} {w}))");
                format!("({x} / {divisor} + cond (ltb {x} {half}) 0 ({m} - {m} / {divisor}))")
            }
            "bvudiv" if xs[1].constant() == Some(0) => format!("({m} - 1)"),
            "bvurem" if xs[1].constant() == Some(0) => x.into(),
            "bvudiv" if xs[1].constant().is_some() => format!("({x} / {y})"),
            "bvurem" if xs[1].constant().is_some() => format!("({x} % {y})"),
            "bvsdiv"
                if xs[1]
                    .constant()
                    .is_some_and(|n| n > 0 && n < (1u128 << (w - 1))) =>
            {
                format!(
                    "(cond (ltb {x} {}) ({x} / {y}) (({m} - (({m} - {x}) / {y})) % {m}))",
                    pow2(w - 1)
                )
            }
            // SMT-LIB division is total. The MIR, LLVM and x86 lifters
            // independently demand the absence of their trapping inputs.
            // Working with magnitudes gives truncation toward zero even
            // when the divisor is negative. REM takes the dividend's sign.
            "bvudiv" if w <= 64 => format!("(cond (eqb {y} 0) ({m} - 1) ({x} / {y}))"),
            "bvurem" if w <= 64 => format!("(cond (eqb {y} 0) {x} ({x} % {y}))"),
            "bvsdiv" | "bvsrem" if w <= 64 => {
                let half = pow2(w - 1);
                let positive = |v: &str| format!("(ltb {v} {half})");
                let abs = |v: &str| format!("(cond {} {v} ({m} - {v}))", positive(v));
                let (operator, sign, by_zero) = if op == "bvsdiv" {
                    (
                        "/",
                        format!("(beq {} {})", positive(x), positive(y)),
                        format!("(cond {} ({m} - 1) 1)", positive(x)),
                    )
                } else {
                    ("%", positive(x), x.to_owned())
                };
                let r = format!("({} {operator} {})", abs(x), abs(y));
                format!("(cond (eqb {y} 0) {by_zero} (cond {sign} {r} (({m} - {r}) % {m})))")
            }
            "bvmul" => format!("(({x} * {y}) % {m})"),
            "bvand" => format!("(bit_and {x} {y})"),
            // No shared one bit means there is no carry, even out of the
            // top bit. Expressing packed bytes as a sum lets the kernel
            // prove equality to concatenation by ordinary Nat arithmetic.
            "bvor" if reduce::possible_ones(&xs[0], 8) & reduce::possible_ones(&xs[1], 8) == 0 => {
                format!("({x} + {y})")
            }
            "bvor" => format!("(bit_or {x} {y})"),
            "bvxor" => format!("(bit_xor {x} {y})"),
            "bvlshr" => format!("(cond (ltb {y} {w}) ({x} / (2 ^ {y})) 0)"),
            "bvshl" => format!("(cond (ltb {y} {w}) ({x} * (2 ^ {y}) % {m}) 0)"),
            _ => return Err(format!("unsupported native operation {op}")),
        })
    }
}

/// Vector proofs may share a lemma about arbitrary lane predicates.
/// The complete generic AnTT source determines its module name, which
/// is itself covered by the receipt for every importing proof.
#[derive(PartialEq, Eq)]
pub(super) struct Source {
    pub main: String,
    pub control: Option<String>,
}

impl Source {
    pub fn control_name(text: &str) -> String {
        format!("Control{}", crate::sha256::hex_digest(text.as_bytes()))
    }
}

impl From<String> for Source {
    fn from(main: String) -> Self {
        Self {
            main,
            control: None,
        }
    }
}

pub(super) fn render(formula: &Bv) -> Result<String> {
    let source = render_proof(formula, false)?;
    if source.control.is_some() {
        return Err("unexpected control import in scalar proof".into());
    }
    Ok(source.main)
}

// A group of four scalar paths is a left-associated Boolean disjunction.
// Restrict this proof strategy to its exact tree. Each arm is rendered
// with the original input slots even when it mentions only some of them.
fn four_paths(root: &Bv) -> Option<[&Bv; 4]> {
    fn pair(x: &Bv) -> Option<(&Bv, &Bv)> {
        if let Term::Op("bvor", xs) = &x.0.term
            && let [a, b] = xs.as_slice()
            && x.bits() == 1
            && a.bits() == 1
            && b.bits() == 1
        {
            Some((a, b))
        } else {
            None
        }
    }
    let (abc, d) = pair(root)?;
    let (ab, c) = pair(abc)?;
    let (a, b) = pair(ab)?;
    let arms = [a, b, c, d];
    arms.iter()
        .all(|arm| matches!(arm.0.term, Term::Op("bvand", _)))
        .then_some(arms)
}

// Lift a common guard through the disjunction by cases on that Bool.
// The kernel checks both endpoints against the original query and all
// the original inputs. Small goals use the direct tactic. Bound the
// additional proof text independently of the original expression limit.
struct Parameters<'a> {
    types: &'a str,
    args: &'a str,
    params: &'a str,
    bounds: &'a str,
    proofs: &'a str,
    generic: &'a str,
    trivial: &'a str,
}

fn guarded_proof(p: &Printer, root: &Bv, bind: Parameters<'_>) -> Option<(String, String)> {
    const MAX_ARMS: usize = 48;
    const MAX_EXTRA: usize = 128 * 1024;
    let Term::Op("bvand", pair) = &root.0.term else {
        return None;
    };
    let [guard, disjunction] = pair.as_slice() else {
        return None;
    };
    let mut head = disjunction;
    let mut arms = Vec::new();
    while let Term::Op("bvor", xs) = &head.0.term {
        let [left, right] = xs.as_slice() else {
            return None;
        };
        if arms.len() + 1 == MAX_ARMS {
            return None;
        }
        arms.push(right);
        head = left;
    }
    arms.push(head);
    arms.reverse();
    if arms.len() < 4 {
        return None;
    }
    let Parameters {
        types,
        args,
        params,
        bounds,
        proofs,
        generic,
        trivial,
    } = bind;
    let mut code = String::new();
    let mut emit = |name: &str, node: &Bv| {
        let mut part = Printer {
            inputs: p.inputs.clone(),
            factor: p.factor,
            lanes: p.lanes.clone(),
            ..Printer::default()
        };
        let result = part.expr(node, 0).ok()?;
        if node.bits() != 1 || part.inputs != p.inputs || part.lanes != p.lanes {
            return None;
        }
        writeln!(
            code,
            "abbrev pub {name} : {types}Bool\n{name}{args}{generic} =\n{}    {result}\n",
            part.lets
        )
        .unwrap();
        (code.len() <= MAX_EXTRA).then_some(())
    };
    emit("guard", guard)?;
    for (k, arm) in arms.iter().enumerate() {
        emit(&format!("branch{k}"), arm)?;
    }

    let mut signature = String::new();
    let mut binders = String::new();
    let mut term = format!("joined (guard{args}{trivial})");
    let mut disjunction = Vec::new();
    let mut path = Vec::new();
    for k in 0..arms.len() {
        write!(signature, "(b{k} : Bool) → ").unwrap();
        write!(binders, " b{k}").unwrap();
        write!(term, " (branch{k}{args}{trivial})").unwrap();
        disjunction.push(format!("b{k}"));
        path.push(format!("p{k} i"));
    }
    for k in 0..arms.len() {
        write!(signature, "(g && b{k}) ≡ false → ").unwrap();
        write!(binders, " p{k}").unwrap();
        write!(term, " (branchProof{k}{args}{proofs})").unwrap();
        writeln!(code,"pub branchProof{k} : {params}{bounds}(guard{args}{trivial} && branch{k}{args}{trivial}) ≡ false\nbranchProof{k}{args}{proofs} = grind_qf steps 12800000\n").unwrap();
    }
    writeln!(code, "pub joined : (g : Bool) → {signature}(g && ({})) ≡ false\njoined true{binders} = λ i. {}\njoined false{binders} = λ i. false\n",disjunction.join(" || "),path.join(" || ")).unwrap();
    (code.len() + term.len() <= MAX_EXTRA).then_some((code, term))
}

/// The caller identifies a grouped independent-byte map. A scalar path
/// can use many reads while depending on a guard for its validity, so the
/// number of loads is never evidence that its byte predicates are total.
pub(super) fn render_proof(formula: &Bv, vector: bool) -> Result<Source> {
    if formula.bits() != 1 {
        return Err("expected counterexample predicate".into());
    }
    let reduced = reduce::prepare(formula)?;
    let mut p = Printer {
        factor: vector,
        ..Printer::default()
    };
    let root = p.expr(&reduced, 0)?;
    // Heap congruence and arithmetic in a single large goal cause costly
    // case splits. Do not label oversized candidates as direct proofs.
    if p.inputs.iter().any(|(_, n)| *n == 0) && p.shared.len() > MAX_HEAP_NODES {
        return Err("native case-split budget".into());
    }
    let mut code = String::new();
    let mut args = String::new();
    let mut types = String::new();
    let mut params = String::new();
    let mut bounds = String::new();
    let mut proofs = String::new();
    for (i, (name, bits)) in p.inputs.iter().enumerate() {
        let encoded = name
            .as_bytes()
            .iter()
            .map(|x| format!("{x:02x}"))
            .collect::<String>();
        writeln!(code, "-- x{i} represents v_{encoded}").unwrap();
        write!(args, " x{i}").unwrap();
        write!(types, "{} → ", ty(*bits)).unwrap();
        write!(params, "(x{i} : {}) → ", ty(*bits)).unwrap();
        if *bits > 1 {
            write!(bounds, "x{i} < {} → ", pow2(*bits)).unwrap();
            write!(proofs, " h{i}").unwrap();
        }
    }
    // In the vector case, "query" takes the actual lane predicates
    // explicitly. Interpolate along their proofs pointwise to transport
    // the control theorem back to the original query.
    let mut actual = String::new();
    let mut generic = String::new();
    let mut trivial = String::new();
    let mut proof = String::new();
    for (i, body) in p.lanes.iter().enumerate() {
        writeln!(code,"abbrev pub lane{i} : ℕ → Bool\nlane{i} byte =\n{body}\n\npub valid{i} : (x : ℕ) → lane{i} x ≡ true\nvalid{i} x = grind_qf steps 12800000\n").unwrap();
        types.push_str("(ℕ → Bool) → ");
        write!(generic, " f{i}").unwrap();
        write!(actual, " lane{i}").unwrap();
        trivial.push_str(" (λ _. true)");
        write!(proof, " (λ t. valid{i} t i)").unwrap();
    }
    let query_start = code.len();
    writeln!(
        code,
        "abbrev pub query : {types}Bool\nquery{args}{generic} =\n{}    {root}\n",
        p.lets
    )
    .unwrap();
    let tactic = if code.contains("(product_low ") {
        if code.contains("(population ") {
            "grind (product_low_eq, bit_laws, population_bound, population_mask, population_one)"
        } else if code.contains("bit_and") || code.contains("bit_xor") || code.contains("bit_or") {
            "grind (product_low_eq, bit_laws)"
        } else {
            "grind product_low_eq"
        }
    } else if code.contains("(population ") {
        "grind (bit_laws, population_bound, population_mask, population_one)"
    } else if code.contains("bit_and") || code.contains("bit_xor") || code.contains("bit_or") {
        "grind bit_laws"
    } else {
        "grind_qf"
    };
    let mut direct = format!("{tactic} steps 12800000");
    if tactic == "grind_qf"
        && p.shared.len() >= 128
        && p.inputs.iter().any(|(_, w)| *w == 0)
        && let Some((helpers, term)) = guarded_proof(
            &p,
            &reduced,
            Parameters {
                types: &types,
                args: &args,
                params: &params,
                bounds: &bounds,
                proofs: &proofs,
                generic: &generic,
                trivial: &trivial,
            },
        )
    {
        code.push_str(&helpers);
        direct = term;
    }
    let mut control = None;
    if !actual.is_empty() {
        writeln!(
            code,
            "pub control : {params}{bounds}query{args}{trivial} ≡ false\ncontrol{args}{proofs} = {direct}\n"
        ).unwrap();
        // Only the generic query and its proof can be shared. Keep
        // lane definitions, the transport along valid{i}, and the
        // instantiation of the refutation local to each obligation.
        control = Some(with_imports(&code.split_off(query_start)));
    }
    // Keep query, its refutation type and the violation type unchanged.
    // The kernel checks that the path of disjunctions starts at the
    // original query and ends at false. No rewrite law is assumed.
    let mut joined = String::new();
    if !vector
        && tactic == "grind_qf"
        && p.inputs.iter().all(|(_, w)| *w != 0)
        && let Some(arms) = four_paths(&reduced)
    {
        for (k, arm) in arms.into_iter().enumerate() {
            let mut part = Printer {
                inputs: p.inputs.clone(),
                ..Printer::default()
            };
            let result = part.expr(arm, 0)?;
            writeln!(
                code,
                "abbrev pub arm{k} : {types}Bool\narm{k}{args} =\n{}    {result}\n",
                part.lets
            )
            .unwrap();
            writeln!(code, "pub deny{k} : {params}{bounds}arm{k}{args} ≡ false\ndeny{k}{args}{proofs} = grind_qf steps 12800000\n").unwrap();
            if k != 0 {
                joined.push_str(" || ");
            }
            write!(joined, "deny{k}{args}{proofs} i").unwrap();
        }
    }
    writeln!(
        code,
        "abbrev pub Refutation : Type 0\nRefutation = {params}{bounds}query{args}{actual} ≡ false\n\npub unsat : Refutation"
    ).unwrap();
    if !joined.is_empty() {
        writeln!(code, "unsat{args}{proofs} = λ i. {joined}").unwrap();
    } else if actual.is_empty() {
        writeln!(code, "unsat{args}{proofs} = {direct}").unwrap();
    } else {
        writeln!(
            code,
            "unsat{args}{proofs} =\n    let p : query{args}{actual} ≡ query{args}{trivial} = λ i. query{args}{proof} in\n    p ∙ control{args}{proofs}"
        ).unwrap();
    }
    // A violation has to supply the concrete assignment, all word
    // bounds, and a proof of the positive counterexample predicate.
    // Apply exactly this query's universal refutation to that assignment.
    writeln!(
        code,
        "
pub data Violation : Type 0 where
  failed : {params}{bounds}query{args}{actual} ≡ true → Violation

pub refute : Refutation → Violation → ⊥
refute deny (failed{args}{proofs} claim) =
    false≢true (sym (deny{args}{proofs}) ∙ claim)"
    )
    .unwrap();
    let mut main = with_imports(&code);
    if let Some(shared) = &control {
        let module = Source::control_name(shared);
        main.insert_str(0, &format!("from tv.{module} use query, control\n"));
    }
    Ok(Source { main, control })
}

/// Check an explicit domain witness by closed reduction. Include every
/// variable's width bound in the statement even for an unconstrained word.
/// Only typed word literals can enter the witness. No solver syntax is spliced into AnTT.
pub(super) fn inhabited(domain: &Bv, sample: &[u128]) -> Result<String> {
    if domain.bits() != 1 {
        return Err("expected domain predicate".into());
    }
    let mut p = Printer::default();
    let root = p.expr(domain, 0)?;
    let mut code = String::new();
    let mut types = String::new();
    let mut params = String::new();
    let mut args = String::new();
    let mut bounds = String::new();
    for (i, (name, w)) in p.inputs.iter().enumerate() {
        let Some(index) = name
            .strip_prefix("arg")
            .and_then(|v| v.parse::<usize>().ok())
        else {
            return Err("unexpected domain variable".into());
        };
        let value = sample.get(index).ok_or("missing domain argument")?;
        if !(1..=64).contains(w) || *value >= (1_u128 << *w) {
            return Err("invalid domain width or literal".into());
        }
        writeln!(code, "-- x{i} represents ABI argument {index}").unwrap();
        write!(types, "{} → ", ty(*w)).unwrap();
        write!(params, " x{i}").unwrap();
        write!(args, " {}", literal(*w, *value)).unwrap();
        // AnTT's Bool already has exactly the two admissible values.
        if *w > 1 {
            write!(bounds, "(ltb {value} {}) && ", pow2(*w)).unwrap();
        }
    }
    writeln!(
        code,
        "abbrev pub query : {types}Bool\nquery{params} =\n{}    {root}\n",
        p.lets
    )
    .unwrap();
    writeln!(code,"abbrev pub Inhabited : Type 0\nInhabited = ({bounds}query{args}) ≡ true\n\npub sat : Inhabited\nsat = refl").unwrap();
    Ok(with_imports(&code))
}

fn with_imports(code: &str) -> String {
    let mut imports = String::new();
    for (module, names) in [
        (
            "Prim.Native.Nat",
            "ℕ ◌%◌ ◌*◌ ◌+◌ ◌-◌ ◌/◌ ◌^◌ ◌<◌ bit_and bit_or bit_xor",
        ),
        ("native.Bool", "ltb leb eqb"),
        ("native.Bits", "bit_laws"),
        (
            "tv.TranslationValidation",
            "product_low product_low_eq population population_bound population_mask population_one cursor_fault in_range preserves_byte same_updates write_byte",
        ),
        (
            "std.Bool",
            "Bool cond beq not true false false≢true ◌&&◌ ◌||◌",
        ),
        ("std.Path", "◌≡◌ ◌∙◌ refl sym"),
    ] {
        let used = names
            .split_whitespace()
            .filter(|name| {
                code.lines()
                    .any(|l| !l.starts_with("--") && l.contains(name.trim_matches('◌')))
            })
            .collect::<Vec<_>>();
        if !used.is_empty() {
            writeln!(imports, "from {module} use {}", used.join(", ")).unwrap();
        }
    }
    format!("{imports}\n{code}")
}

#[cfg(test)]
mod tests;
