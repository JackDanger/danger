// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names for the words that vector registers hold, and the table of what was made of them.

mod alike;

ghost {
  from Rattle.x64_double.specs.Terms use
    Computed, Found, HeldFound, LoadFound, SameBoth, SameValues, SpreadFound, TermsOk, table_of
};
ghost { from Rattle.x64_double.specs.TheConstants use names-TERMS as TERMS };
ghost { use Rattle.x64_double_theory.specs.Table };
ghost { from Rattle.x64_double_theory.specs.Table use Adds, Gets, Makes, Notes, Shuffles, Zips };
ghost { from Rattle.x64_halves.types use Term, Term as TermOf };

use alike::{same_name, same_term};
use machine::{Reg, Width};
use x64::{LaneOp, Mem, Mix, PackedOp, ShiftOp, Whole};
use x64_halves::{Halves, Name, Term, Value};
use x64_support::is_unary;

pub const UNKNOWN: Value = Value {
    low: Name::Unknown,
    high: Name::Unknown,
};

pub const ZERO: Value = Value {
    low: Name::Zero,
    high: Name::Zero,
};

/// The bits in the low word, with 0 above them.
pub fn once(bits: u64) -> Value
    ensures { result ≡ Table.once bits }
{
    Value {
        low: Name::Repeat { bits },
        high: Name::Zero,
    }
}

/// The bits in both words.
pub fn twice(bits: u64) -> Value
    ensures { result ≡ Table.twice bits }
{
    Value {
        low: Name::Repeat { bits },
        high: Name::Repeat { bits },
    }
}

/// The order of `pshufd` that takes the low word twice.
pub const LOW_TWICE: u8 = 0x44;

/// The same for the high word.
pub const HIGH_TWICE: u8 = 0xEE;

const TERMS: usize = wide_limits::DOUBLED_TERMS;

#[derive(Drop)]
pub struct Terms {
    pub rows: [Term; TERMS],
    pub len: usize,
    /// The loads from this row on saw the memory and the general registers as they are.
    pub fresh: usize,
}

/// Whether both values are known and are the same.
pub fn same(a: Value, b: Value) -> bool
    ensures { SameValues result a b }
{
    same_name(a.low, b.low) && same_name(a.high, b.high)
}

/// The same of both halves of two registers.
pub fn same_halves(a: Halves, b: Halves) -> bool
    ensures { SameBoth result a b }
{
    same(a.low, b.low) && same(a.high, b.high)
}

pub fn entry(reg: u32) -> Value
    ensures { result ≡ Table.entry reg }
{
    Value {
        low: Name::Entry { reg, high: false },
        high: Name::Entry { reg, high: true },
    }
}

fn made(nth: usize) -> Value
    requires { nth < TERMS }
    ensures { result ≡ Table.made nth }
{
    let nth = nth as u32;
    Value {
        low: Name::Made { nth, high: false },
        high: Name::Made { nth, high: true },
    }
}

pub fn packs(op: PackedOp) -> bool
    ensures { result ≡ Table.is_pack op }
{
    op == PackedOp::Packsswb
        || op == PackedOp::Packssdw
        || op == PackedOp::Packuswb
        || op == PackedOp::Packusdw
}

fn row_after(name: Name) -> usize {
    match name {
        Name::Made { nth, .. } => nth as usize + 1,
        Name::Unknown | Name::Zero | Name::Repeat { .. } | Name::Entry { .. } => 0,
    }
}

/// A row before which the term cannot stand. A name comes only from a row that is in the table,
/// and none outlives its block, so the rows of a term's operands stand before the term's.
fn first_row(term: Term) -> usize {
    match term {
        Term::Whole { a, b, .. } => row_after(a.low).max(row_after(b.low)),
        Term::Zip { a, b, .. } => row_after(a).max(row_after(b)),
        Term::Extend { a, .. } => row_after(a),
        Term::Pack { a, .. } | Term::Shift { a, .. } | Term::Shuffle { a, .. } => row_after(a.low),
        _ => 0,
    }
}

impl Terms {
    pub fn clear(&mut self)
        ensures { TermsOk self.new × (table_of self.new ≡ record { rows = []; fresh = 0 }) }
    {
        self.len = 0;
        self.fresh = 0;
    }

    /// After a step that may write memory or a general register: loads and held registers lapse.
    pub fn forget_loads(&mut self)
        requires { TermsOk self.old }
        ensures { TermsOk self.new × (table_of self.new ≡ Table.forgot (table_of self.old)) }
    {
        self.fresh = self.len;
    }

    pub fn add(&mut self, term: Term) -> Value
        requires { TermsOk self.old }
        ensures { TermsOk self.new × Adds (table_of self.old) term result (table_of self.new) }
    {
        if self.len == TERMS {
            return UNKNOWN;
        }
        self.rows[self.len] = term;
        self.len += 1;
        made(self.len - 1)
    }

    pub fn find(&self, term: Term, from: usize) -> Option<Value>
        requires { TermsOk self.now }
        ensures { Found (table_of self.now) term from result }
    {
        for k in from..self.len {
            if same_term(self.rows[k], term) {
                return Some(made(k));
            }
        }
        None
    }

    pub fn named(&mut self, term: Term) -> Value
        requires { TermsOk self.old × Computed term }
        ensures { TermsOk self.new × Gets (table_of self.old) term result (table_of self.new) }
    {
        match self.find(term, first_row(term)) {
            Some(found) => found,
            None => self.add(term),
        }
    }

    pub fn given(&mut self) -> Value
        requires { TermsOk self.old }
        ensures {
            TermsOk self.new × Adds (table_of self.old) Term.Given result (table_of self.new)
        }
    {
        self.add(Term::Given)
    }

    pub fn note_load(&mut self, at: Mem) -> Value
        requires { TermsOk self.old }
        ensures { TermsOk self.new × Notes (table_of self.old) at result (table_of self.new) }
    {
        if let Some(value) = self.loaded(at) {
            return value;
        }
        self.add(Term::Loaded { at })
    }

    /// Notes that the function before has repeated the lane.
    pub fn note_broadcast(&mut self, w: Width, at: Mem) -> Value
        requires { TermsOk self.old }
        ensures {
            TermsOk self.new
            × Adds (table_of self.old) (Term.Broadcast w at) result (table_of self.new)
        }
    {
        self.add(Term::Broadcast { w, at })
    }

    /// The value of the lane repeated, if it is still good.
    pub fn broadcast(&self, w: Width, at: Mem) -> Option<Value>
        requires { TermsOk self.now }
        ensures { SpreadFound (table_of self.now) w at result }
    {
        self.find(Term::Broadcast { w, at }, self.fresh)
    }

    /// Notes that both functions have `bits` in `reg`.
    pub fn note_held(&mut self, reg: Reg, bits: u64) -> Value
        requires { TermsOk self.old }
        ensures {
            TermsOk self.new
            × Adds (table_of self.old) (Term.Held reg bits) result (table_of self.new)
        }
    {
        self.add(Term::Held { reg, bits })
    }

    /// The bits that `reg` holds, if a row that is still good says so.
    pub fn held(&self, reg: Reg) -> Option<u64>
        requires { TermsOk self.now }
        ensures { HeldFound (table_of self.now) reg result }
    {
        for k in self.fresh..self.len {
            if let Term::Held { reg: r, bits } = self.rows[k] {
                if r.n == reg.n {
                    return Some(bits);
                }
            }
        }
        None
    }

    pub fn loaded(&self, at: Mem) -> Option<Value>
        requires { TermsOk self.now }
        ensures { LoadFound (table_of self.now) at result }
    {
        self.find(Term::Loaded { at }, self.fresh)
    }

    pub fn zip(&mut self, w: Width, a: Name, b: Name) -> Value
        requires { TermsOk self.old }
        ensures { TermsOk self.new × Zips (table_of self.old) w a b result (table_of self.new) }
    {
        match w {
            Width::W64 => Value { low: a, high: b },
            _ => self.named(Term::Zip { w, a, b }),
        }
    }

    pub fn extend(&mut self, by: Whole, a: Name) -> Value
        requires { TermsOk self.old }
        ensures {
            TermsOk self.new
            × Gets (table_of self.old) (Term.Extend by a) result (table_of self.new)
        }
    {
        self.named(Term::Extend { by, a })
    }

    pub fn fused(&mut self, f: Mix, a: Value, b: Value, c: Value) -> Value
        requires { TermsOk self.old }
        ensures {
            TermsOk self.new
            × Gets (table_of self.old) (TermOf.Fused f a b c) result (table_of self.new)
        }
    {
        self.named(Term::Fused { f, a, b, c })
    }

    pub fn whole(&mut self, by: Whole, first: Value, b: Value) -> Value
        requires { TermsOk self.old }
        ensures {
            TermsOk self.new × Makes (table_of self.old) by first b result (table_of self.new)
        }
    {
        // What reads its second operand alone goes by that operand.
        let a = if is_unary(by) { b } else { first };
        match by {
            Whole::Lanes { op, w } => match op {
                LaneOp::UnpackLow => self.zip(w, a.low, b.low),
                LaneOp::UnpackHigh => self.zip(w, a.high, b.high),
                LaneOp::Extend => self.extend(by, b.low),
                _ => self.named(Term::Whole { by, a, b }),
            },
            Whole::Packed {
                op: PackedOp::Cvtps2pd | PackedOp::Cvtdq2pd,
            } => self.extend(by, b.low),
            Whole::Packed { op } => {
                if packs(op) {
                    Value {
                        low: self.named(Term::Pack { op, a }).low,
                        high: self.named(Term::Pack { op, a: b }).low,
                    }
                } else {
                    self.named(Term::Whole { by, a, b })
                }
            }
            _ => self.named(Term::Whole { by, a, b }),
        }
    }

    pub fn shift(&mut self, op: ShiftOp, w: Width, count: u8, a: Value) -> Value
        requires { TermsOk self.old }
        ensures {
            TermsOk self.new
            × Gets (table_of self.old) (Term.Shift op w count a) result (table_of self.new)
        }
    {
        self.named(Term::Shift { op, w, count, a })
    }

    pub fn shuffle(&mut self, order: u8, a: Value) -> Value
        requires { TermsOk self.old }
        ensures {
            TermsOk self.new × Shuffles (table_of self.old) order a result (table_of self.new)
        }
    {
        if same(a, ZERO) {
            return ZERO;
        }
        if order == LOW_TWICE {
            return Value {
                low: a.low,
                high: a.low,
            };
        }
        if order == HIGH_TWICE {
            return Value {
                low: a.high,
                high: a.high,
            };
        }
        self.named(Term::Shuffle { order, a })
    }
}
