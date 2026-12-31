//! Facts read off the states of real runs: the linear relations between words, the narrow bounds on
//! their differences and sums, and their remainders, at every place of every process.
//!
//! Nothing here is known to hold. The solver keeps what it can prove.

mod spacing;

use std::collections::{BTreeMap, BTreeSet, HashSet};

use super::super::eval::Val;
use super::super::facts::{reads, view, watched, Arith, Atom, Cells, Fact, Order, Reader, Row, Shape, SlotView, Who, Word, OWN};
use super::super::saved::written::{hidden, of_network};
use super::super::solver::Halt;
use super::super::term::{signed, Memo, Value, T};
use super::Search;

/// The words of one context.
const COLUMNS: usize = 40;
/// The different states from which the facts of one context are read.
const ROWS: usize = 1500;
/// The facts of one context, and of all.
const EACH: usize = 120;
const MOST: usize = 6000;
/// The greatest factor of a word in a relation.
const FACTOR: u64 = 4;
/// The numbers up to this one count as numbers of the program.
const PLAIN: u64 = 4;
/// The cells of a process's own array that are read in each state.
const CELLS: u64 = 4;
/// The words of a context that has a cell, and the locals that may part the cells.
const BESIDE: usize = 16;
const PARTED: usize = 2;

/// Where the states of a context are taken: with a process at a place, or with a flag of one value.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Context {
    Always,
    Flag(String, bool),
    At(Who, u64),
    /// The same, at the cells of the process's own array, or at those before the index that the word is.
    Cell(Who, u64, String, Option<Word>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Column {
    word: Word,
    /// The width, or 1 for a flag, or 0 for an unbounded `Int`.
    width: u32,
    signed: bool,
    math_int: bool,
    param: bool,
}

/// A process that may play the part, and the term that each column has there.
struct Part {
    slot: Option<usize>,
    terms: Vec<T>,
    /// For a [`Context::Cell`], whether the cell counts, and the element there.
    cell: Option<(T, T)>,
}

struct Table {
    context: Context,
    columns: Vec<Column>,
    parts: Vec<Part>,
    /// The values that the element of a [`Context::Cell`] had, and whether it is a flag.
    elements: BTreeSet<u64>,
    flag: bool,
    rows: Vec<Vec<i128>>,
    seen: HashSet<Vec<i128>>,
}

fn element(array: &str) -> Word {
    Word::At(array.into(), Box::new(Word::Cell(0)))
}

impl Table {
    /// That the element always has one value.
    fn constant(&self, element: Word) -> Option<Atom> {
        let value = *self.elements.first().filter(|_| self.elements.len() == 1)?;
        Some(if self.flag { Atom::Is(element, value == 1) } else { Atom::Compare(Order::Eq, element, Word::Number(value)) })
    }
}

impl Search<'_, '_> {
    /// What holds in every state that a run reached: relations and remainders, and with `all` bounds.
    pub(super) fn measured(&mut self, all: bool) -> Result<Vec<Fact>, Halt> {
        let mut tables = self.tables();
        let mut memo = Memo::new(self.terms.len());
        let flags: Vec<Option<T>> = {
            let now = watched(&mut self.terms, self.system, &self.system.state);
            tables.iter().map(|t| if let Context::Flag(name, _) = &t.context { now.globals.get(name).map(|l| l.0) } else { None }).collect()
        };
        for state in self.reached.iter() {
            state.show(&mut memo);
            for (table, flag) in tables.iter_mut().zip(&flags) {
                if table.rows.len() >= ROWS {
                    continue;
                }
                if let (Context::Flag(_, wanted), Some(flag)) = (&table.context, flag) {
                    if (self.terms.word(*flag, &mut memo, &mut Value::zero) == 1) != *wanted {
                        continue;
                    }
                }
                for part in &table.parts {
                    if let (Some(slot), Context::At(_, at) | Context::Cell(_, at, ..)) = (part.slot, &table.context) {
                        let slot = &self.system.state.slots[slot];
                        let mut word = |t| self.terms.word(t, &mut memo, &mut Value::zero);
                        if word(slot.exists) == 0 || word(slot.pc) != *at {
                            continue;
                        }
                    }
                    if let Some((counts, element)) = part.cell {
                        if self.terms.word(counts, &mut memo, &mut Value::zero) == 0 {
                            continue;
                        }
                        table.elements.insert(self.terms.word(element, &mut memo, &mut Value::zero));
                    }
                    let row: Vec<i128> = part
                        .terms
                        .iter()
                        .zip(&table.columns)
                        .map(|(t, col)| {
                            if col.math_int {
                                self.terms.value(*t, &mut memo, &mut Value::zero).int()
                            } else {
                                i128::from(self.terms.word(*t, &mut memo, &mut Value::zero))
                            }
                        })
                        .collect();
                    if table.seen.insert(row.clone()) {
                        table.rows.push(row);
                    }
                }
            }
            self.meter.charge(memo.work())?;
        }
        let numbers = self.numbers();
        let mut out = self.spacing(&numbers)?;
        let mut always: BTreeSet<Atom> = BTreeSet::new();
        for table in &tables {
            let found = relations(&table.columns, &table.rows).into_iter().chain(bounds(&table.columns, &table.rows, all.then_some(&numbers)));
            let mut found: Vec<Atom> = found.filter(|a| !always.contains(a)).collect();
            if table.context == Context::Always {
                let prices: BTreeSet<&str> = self.goals.iter()
                    .filter(|g| g.expr.iter().any(|t| t.is("*") || t.is("wrapping_mul")))
                    .flat_map(|g| g.expr.iter().map(|t| t.text.as_str()))
                    .collect();
                let eqs = products(&table.columns, &table.rows, &prices);
                let guards = credit_bounds(&table.columns, &table.rows, &eqs);
                let mut priority = eqs;
                priority.extend(guards);
                priority.extend(found);
                found = priority;
            }
            if let Context::Cell(_, _, array, _) = &table.context {
                let element = element(array);
                found.retain(|a| matches!(a, Atom::Compare(_, a, b) if [a, b].iter().any(|w| w.any(&|w| *w == element))));
                found.extend(table.constant(element));
            }
            found.truncate(EACH);
            if table.context == Context::Always {
                always.extend(found.iter().cloned());
            }
            out.extend(found.into_iter().map(|atom| match &table.context {
                Context::Always => Fact::new(Vec::new(), Vec::new(), vec![atom]),
                Context::Flag(name, wanted) => Fact::new(Vec::new(), Vec::new(), vec![Atom::Is(Word::Global(name.clone()), !wanted), atom]),
                Context::Cell(who, at, array, before) => {
                    let away = before.iter().map(|end| Atom::Compare(Order::Le, end.clone(), Word::Cell(0)));
                    Fact::new(vec![*who], vec![array.clone()], [Atom::Here(0, *at, false)].into_iter().chain(away).chain([atom]).collect())
                }
                Context::At(who, at) => Fact::new(vec![*who], Vec::new(), vec![Atom::Here(0, *at, false), atom]),
            }));
        }
        out.truncate(MOST);
        Ok(out)
    }

    /// The numbers that the claims and the steps speak of, and those beside them.
    pub(super) fn numbers(&self) -> BTreeSet<u64> {
        let roots: Vec<T> = self.system.transitions.iter().flat_map(|s| s.when.iter().copied()).collect();
        let stepped = self.terms.numbers(&roots).into_iter().flat_map(|(w, n)| [n, signed(w, n).unsigned_abs()]);
        let claimed = self.goals.iter().flat_map(|g| g.expr).filter_map(|t| t.text.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok());
        stepped.chain(claimed).flat_map(|n: u64| [n.saturating_sub(1), n, n.saturating_add(1)]).chain(0..=PLAIN).collect()
    }

    fn tables(&mut self) -> Vec<Table> {
        let system = self.system;
        let seen = watched(&mut self.terms, system, &system.state);
        let column = |word: Word, shape: Shape, param| match shape {
            Shape::Bool => Some(Column { word, width: 1, signed: false, math_int: false, param }),
            Shape::Int(width, signed) if width <= 64 => Some(Column { word, width, signed, math_int: false, param }),
            Shape::MathInt => Some(Column { word, width: 0, signed: true, math_int: true, param }),
            Shape::Int(..) => None,
        };
        let simple = |name: &str| !name.contains(".unwrap") && !name.contains(" variant");
        let mut shared: Vec<Column> = system
            .params
            .iter()
            .filter_map(|(name, t, _)| {
                let is_signed = matches!(system.world.constants.get(name), Some(Val::Int { signed: true, .. }));
                column(Word::Param(name.clone()), Shape::Int(self.terms.width(*t), is_signed), true)
            })
            .collect();
        let globals = seen.globals.iter().filter(|(n, l)| simple(n) && !hidden(system, n) && !reads(&self.terms, l.0, &self.unknown));
        shared.extend(globals.filter_map(|(n, l)| column(Word::Global(n.clone()), l.1, false)));
        let divisors: Vec<Word> = self.divisors();
        let mut tables = vec![(Context::Always, vec![None], shared.clone())];
        for flag in shared.iter().filter(|c| c.width == 1) {
            let Word::Global(name) = &flag.word else { continue };
            let rest: Vec<Column> = shared.iter().filter(|c| *c != flag).cloned().collect();
            tables.extend([true, false].map(|wanted| (Context::Flag(name.clone(), wanted), vec![None], rest.clone())));
        }
        let mut parts: BTreeMap<Who, Vec<Option<usize>>> = BTreeMap::new();
        for (k, slot) in system.state.slots.iter().enumerate() {
            let who = if system.world.procs[slot.set].symbolic { Who::Any(slot.set) } else { Who::Slot(k) };
            parts.entry(who).or_default().push(Some(k));
        }
        for (who, slots) in parts {
            let slot = slots[0].unwrap_or(0);
            let (set, own) = (system.state.slots[slot].set, &seen.slots[slot]);
            let kept = |n: &str, t: T| simple(n) && (!n.starts_with("__") || of_network(n) || t == system.state.slots[slot].index) && !reads(&self.terms, t, &self.unknown);
            let locals: Vec<Column> = own.locals.iter().filter(|(n, l)| kept(n, l.0)).filter_map(|(n, l)| column(Word::Local(0, n.clone()), l.1, false)).collect();
            let cells = seen.arrays.iter().flat_map(|(array, row)| {
                let indexes = locals.iter().filter(|c| c.width == 64);
                indexes.filter_map(move |c| column(Word::At(array.clone(), Box::new(c.word.clone())), row.shape, false))
            });
            let named = self.named_cells(slot, own);
            let index = |c: &&Column| named.contains(&own.locals.get(match &c.word { Word::Local(_, n) => n, _ => return false }).map(|l| l.0).unwrap_or_default());
            let indexes: Vec<Word> = locals.iter().filter(|c| c.width == 64).filter(index).map(|c| c.word.clone()).take(PARTED).collect();
            let numbers: Vec<Word> = named.iter().filter_map(|t| self.terms.as_bv(*t)).map(Word::Number).collect();
            let owned: Vec<Column> = own.arrays.iter().flat_map(|(array, row)| {
                let at = numbers.iter().chain(&indexes);
                at.filter_map(move |w| column(Word::At(format!("{OWN}{array}"), Box::new(w.clone())), row.shape, false))
            }).collect();
            let mut all: Vec<Column> = shared.iter().cloned().chain(locals.iter().cloned()).chain(owned).chain(cells).collect();
            all.truncate(COLUMNS);
            let boundary = system.locations[set].iter().enumerate().filter(|(_, l)| l.boundary).map(|(k, _)| k as u64);
            for at in boundary.chain([system.world.procs[set].done]) {
                tables.push((Context::At(who, at), slots.clone(), all.clone()));
                for (array, row) in &own.arrays {
                    let array = format!("{OWN}{array}");
                    let mut beside: Vec<Column> = column(element(&array), row.shape, false).into_iter().collect();
                    beside.push(Column { word: Word::Cell(0), width: 64, signed: false, math_int: false, param: false });
                    beside.extend(locals.iter().chain(&shared).cloned());
                    beside.truncate(BESIDE);
                    let ends = [None].into_iter().chain(indexes.iter().cloned().map(Some));
                    tables.extend(ends.map(|end| (Context::Cell(who, at, array.clone(), end), slots.clone(), beside.clone())));
                }
            }
        }
        let mut out = Vec::new();
        for (context, slots, mut columns) in tables {
            for divisor in divisors.iter().filter(|_| !matches!(context, Context::Cell(..))) {
                let wide = |c: &&Column| !c.param && !c.math_int && c.width > 1 && matches!(c.word, Word::Global(_) | Word::Local(..));
                let rests: Vec<Column> = columns.iter().filter(wide).map(|c| Column { word: Word::Op(Arith::Rem, Box::new(c.word.clone()), Box::new(divisor.clone())), ..c.clone() }).collect();
                columns.extend(rests);
            }
            let mut read = |slot: Option<usize>, word: &Word, col: &Column, cell: &[T]| {
                let picked: Vec<usize> = slot.into_iter().collect();
                let shape = if col.math_int {
                    Shape::MathInt
                } else if col.width == 1 {
                    Shape::Bool
                } else {
                    Shape::Int(col.width, col.signed)
                };
                Reader { system, view: &seen, picked: &picked, cells: cell, told: None }.word(&mut self.terms, word, Some(shape)).filter(|(_, s)| *s == shape).map(|(t, _)| t)
            };
            columns.retain(|c| slots.iter().all(|s| read(*s, &c.word, c, &[0]).is_some()));
            columns.truncate(COLUMNS);
            let Context::Cell(_, _, array, end) = &context else {
                let parts = slots.iter().map(|s| Part { slot: *s, terms: columns.iter().filter_map(|c| read(*s, &c.word, c, &[])).collect(), cell: None }).collect();
                out.push(Table { context, columns, parts, elements: BTreeSet::new(), flag: false, rows: Vec::new(), seen: HashSet::new() });
                continue;
            };
            let (mut parts, mut flag) = (Vec::new(), false);
            for (slot, cell) in slots.iter().flat_map(|s| (0..CELLS).map(move |cell| (*s, cell))) {
                let cell = self.terms.bv(64, cell);
                let picked: Vec<usize> = slot.into_iter().collect();
                let reader = Reader { system, view: &seen, picked: &picked, cells: &[cell], told: None };
                let Some((element, shape)) = reader.word(&mut self.terms, &element(array), None) else { continue };
                flag = shape == Shape::Bool;
                let Some(Cells::Words { len, .. }) = seen.row(array, slot).map(|row| &row.cells) else { continue };
                let mut counts = vec![self.terms.cmp("bvult", cell, *len)];
                if let Some((end, _)) = end.as_ref().and_then(|end| reader.word(&mut self.terms, end, None)) {
                    counts.push(self.terms.cmp("bvult", cell, end));
                }
                let terms = columns.iter().filter_map(|c| Some(reader.word(&mut self.terms, &c.word, None)?.0)).collect();
                parts.push(Part { slot, terms, cell: Some((self.terms.and(&counts), element)) });
            }
            out.push(Table { context, columns, parts, elements: BTreeSet::new(), flag, rows: Vec::new(), seen: HashSet::new() });
        }
        out
    }

    /// The indexes at which the steps read or write any array, as terms of the state before.
    fn named_cells(&self, slot: usize, own: &SlotView) -> BTreeSet<T> {
        if own.arrays.is_empty() {
            return BTreeSet::new();
        }
        let steps = self.system.transitions.iter().filter(|s| s.slot == slot);
        let after = steps.flat_map(|s| {
            let next = view(&self.terms, &s.next);
            let own: Vec<T> = next.slots[slot].locals.values().map(|l| l.0).chain(next.slots[slot].arrays.values().filter_map(Row::whole)).collect();
            next.globals.into_values().map(|l| l.0).chain(own).chain(s.when.iter().copied()).collect::<Vec<T>>()
        });
        self.terms.indexes(&after.collect::<Vec<T>>()).into_iter().collect()
    }

    /// What the steps divide by for a remainder, where it never changes.
    fn divisors(&self) -> Vec<Word> {
        let word = |t: T| {
            let param = || self.system.params.iter().find(|p| p.1 == t).map(|p| Word::Param(p.0.clone()));
            self.terms.as_bv(t).map(Word::Number).or_else(param)
        };
        self.terms.divisors().into_iter().filter_map(word).collect::<BTreeSet<Word>>().into_iter().collect()
    }
}

/// Words added up less others, at the width that all of them have, or at 64 bits.
fn sum(columns: &[Column], more: &[usize], less: &[usize]) -> Word {
    if more.iter().chain(less).any(|k| columns[*k].math_int) {
        return match (more, less) {
            ([one], []) => columns[*one].word.clone(),
            _ => Word::Sum(more.iter().map(|k| columns[*k].word.clone()).collect(), less.iter().map(|k| columns[*k].word.clone()).collect()),
        };
    }
    let mut all = more.iter().chain(less).map(|k| columns[*k].width);
    let first = all.next().unwrap_or(64);
    let same = first > 1 && all.all(|w| w == first);
    let word = |k: &usize| if same || columns[*k].width == 64 { columns[*k].word.clone() } else { Word::Wide(Box::new(columns[*k].word.clone()), 64) };
    match (more, less) {
        ([one], []) => word(one),
        _ => Word::Sum(more.iter().map(word).collect(), less.iter().map(word).collect()),
    }
}

fn plus(word: Word, n: u64) -> Word {
    if n == 0 { word } else { Word::Op(Arith::Plus, Box::new(word), Box::new(Word::Number(n))) }
}

const PRIME: u64 = (1 << 61) - 1;

fn times(a: u64, b: u64) -> u64 {
    (u128::from(a) * u128::from(b) % u128::from(PRIME)) as u64
}

fn less(a: u64, b: u64) -> u64 {
    (a % PRIME + PRIME - b % PRIME) % PRIME
}

fn inverse(a: u64) -> u64 {
    let (mut out, mut base, mut left) = (1, a, PRIME - 2);
    while left > 0 {
        if left & 1 == 1 {
            out = times(out, base);
        }
        base = times(base, base);
        left >>= 1;
    }
    out
}

fn mask(width: u32, v: i64) -> u64 {
    if width == 64 { v as u64 } else { (v as u64) & ((1u64 << width) - 1) }
}

fn min_signed(width: u32) -> i64 {
    if width == 64 { i64::MIN } else { -(1i64 << (width - 1)) }
}

fn max_signed(width: u32) -> i64 {
    if width == 64 { i64::MAX } else { (1i64 << (width - 1)) - 1 }
}

fn fits_signed(width: u32, v: i128) -> bool {
    v >= i128::from(min_signed(width)) && v <= i128::from(max_signed(width))
}

fn field(c: &Column, raw: i128) -> u64 {
    if c.math_int {
        let p = i128::from(PRIME);
        ((raw % p + p) % p) as u64
    } else if c.signed {
        let v = signed(c.width, raw as u64);
        if v >= 0 { (v as u64) % PRIME } else { (PRIME - (v.unsigned_abs() % PRIME)) % PRIME }
    } else {
        (raw as u64) % PRIME
    }
}

/// A basis of the linear relations that every row meets, each as a factor for every column.
fn vanishing(columns: &[Column], rows: &[Vec<i128>]) -> Vec<Vec<u64>> {
    let Some(first) = rows.first() else { return Vec::new() };
    let first: Vec<u64> = first.iter().enumerate().map(|(k, v)| field(&columns[k], *v)).collect();
    let mut basis: Vec<(usize, Vec<u64>)> = Vec::new();
    for row in &rows[1..] {
        if basis.len() == columns.len() {
            break;
        }
        let mut row: Vec<u64> = row.iter().enumerate().map(|(k, v)| less(field(&columns[k], *v), first[k])).collect();
        for (pivot, of) in &basis {
            let by = row[*pivot];
            if by != 0 {
                row.iter_mut().zip(of).for_each(|(a, b)| *a = less(*a, times(by, *b)));
            }
        }
        let Some(pivot) = row.iter().position(|v| *v != 0) else { continue };
        let by = inverse(row[pivot]);
        row.iter_mut().for_each(|v| *v = times(*v, by));
        for (_, of) in &mut basis {
            let by = of[pivot];
            if by != 0 {
                of.iter_mut().zip(&row).for_each(|(a, b)| *a = less(*a, times(by, *b)));
            }
        }
        basis.push((pivot, row));
    }
    let free = (0..columns.len()).filter(|k| basis.iter().all(|(pivot, _)| pivot != k));
    free.map(|k| {
        let mut out = vec![0; columns.len()];
        out[k] = 1;
        basis.iter().for_each(|(pivot, row)| out[*pivot] = less(0, row[k]));
        out
    })
    .collect()
}

/// The same relation with small whole factors, those to add and those to take away.
fn small(relation: &[u64]) -> Option<(Vec<usize>, Vec<usize>)> {
    (1..=FACTOR).find_map(|by| {
        let (mut more, mut away) = (Vec::new(), Vec::new());
        for (k, v) in relation.iter().enumerate() {
            let v = times(*v, by);
            if v <= FACTOR {
                more.extend((0..v).map(|_| k));
            } else if PRIME - v <= FACTOR {
                away.extend((0..PRIME - v).map(|_| k));
            } else {
                return None;
            }
        }
        Some((more, away))
    })
}

fn row_math_diff(row: &[i128], more: &[usize], away: &[usize]) -> Option<i128> {
    let mut acc = 0i128;
    for &k in more {
        acc = acc.checked_add(row[k])?;
    }
    for &k in away {
        acc = acc.checked_sub(row[k])?;
    }
    Some(acc)
}

fn relations(columns: &[Column], rows: &[Vec<i128>]) -> Vec<Atom> {
    let Some(first) = rows.first() else { return Vec::new() };
    let mut out = Vec::new();
    for relation in vanishing(columns, rows) {
        let Some((mut more, mut away)) = small(&relation) else { continue };
        let every: BTreeSet<usize> = more.iter().chain(&away).copied().collect();
        if every.is_empty() || every.iter().all(|k| columns[*k].param) || every.len() == 1 && !columns[*every.first().unwrap()].math_int && columns[*every.first().unwrap()].width == 1 {
            continue;
        }
        let any_math = every.iter().any(|k| columns[*k].math_int);
        let all_math = every.iter().all(|k| columns[*k].math_int);
        if any_math && !all_math {
            continue;
        }
        if all_math {
            let Some(mut diff) = row_math_diff(first, &more, &away) else { continue };
            if more.is_empty() || (!away.is_empty() && diff < 0) {
                std::mem::swap(&mut more, &mut away);
                let Some(neg) = diff.checked_neg() else { continue };
                diff = neg;
            }
            if !rows.iter().all(|row| row_math_diff(row, &more, &away) == Some(diff)) {
                continue;
            }
            let Ok(apart) = u64::try_from(diff) else { continue };
            let atom = if away.is_empty() {
                Atom::Compare(Order::Eq, sum(columns, &more, &[]), Word::Number(apart))
            } else if apart == 0 {
                Atom::Compare(Order::Eq, sum(columns, &more, &[]), sum(columns, &away, &[]))
            } else if let ([a], [b]) = (&more[..], &away[..]) {
                Atom::Compare(Order::Eq, columns[*a].word.clone(), plus(columns[*b].word.clone(), apart))
            } else {
                Atom::Compare(Order::Eq, sum(columns, &more, &[]), plus(sum(columns, &away, &[]), apart))
            };
            out.push(atom);
            continue;
        }
        let any_signed = every.iter().any(|k| columns[*k].signed);
        let all_signed = every.iter().all(|k| columns[*k].signed);
        if any_signed && !all_signed {
            continue;
        }
        let apart = if all_signed {
            let width = columns[*every.first().unwrap()].width;
            if !every.iter().all(|k| columns[*k].width == width) {
                continue;
            }
            let total = |of: &[usize]| of.iter().map(|k| i128::from(signed(width, first[*k] as u64))).sum::<i128>();
            if more.is_empty() || (!away.is_empty() && total(&more) < total(&away)) {
                std::mem::swap(&mut more, &mut away);
            }
            let diff = total(&more) - total(&away);
            if !fits_signed(width, diff) {
                continue;
            }
            mask(width, diff as i64)
        } else {
            let total = |of: &[usize]| of.iter().map(|k| u128::from(first[*k] as u64)).sum::<u128>();
            if more.is_empty() || total(&more) < total(&away) {
                std::mem::swap(&mut more, &mut away);
            }
            let Ok(apart) = u64::try_from(total(&more).abs_diff(total(&away))) else { continue };
            apart
        };
        let atom = if away.is_empty() {
            let word = sum(columns, &more, &[]);
            Atom::Compare(Order::Eq, word, Word::Number(apart))
        } else {
            let whole = sum(columns, &more, &away);
            match (&more[..], &away[..]) {
                ([a], [b]) => {
                    let (a, b) = if columns[*a].width == columns[*b].width && columns[*a].width > 1 {
                        (columns[*a].word.clone(), columns[*b].word.clone())
                    } else {
                        (wide(&columns[*a]), wide(&columns[*b]))
                    };
                    Atom::Compare(Order::Eq, a, plus(b, apart))
                }
                _ => Atom::Compare(Order::Eq, whole, Word::Number(apart)),
            }
        };
        out.push(atom);
    }
    out
}

fn lift_math_word(c: &Column) -> Word {
    if c.math_int { c.word.clone() } else { Word::AsInt(Box::new(c.word.clone())) }
}

fn has_product(a: &Atom) -> bool {
    let product = |w: &Word| matches!(w, Word::Op(Arith::Times, ..));
    matches!(a, Atom::Compare(Order::Eq, x, y) if x.any(&product) || y.any(&product))
}

fn has_as_int(w: &Word) -> bool {
    w.any(&|x| matches!(x, Word::AsInt(..)))
}

fn is_math_atom(a: &Atom, columns: &[Column]) -> bool {
    let checks = |w: &Word| {
        w.any(&|x| {
            matches!(x, Word::AsInt(..)) || columns.iter().any(|c| c.math_int && c.word == *x)
        })
    };
    match a {
        Atom::Compare(_, x, y) => checks(x) || checks(y),
        _ => false,
    }
}

fn products_math_int(columns: &[Column], rows: &[Vec<i128>], prices: &BTreeSet<&str>) -> Vec<Atom> {
    let Some(first) = rows.first() else { return Vec::new() };
    let varies = |k: usize| rows.iter().any(|row| row[k] != first[k]);
    let eligible_global = |c: &Column| !c.param && matches!(c.word, Word::Global(_)) && (c.math_int || (!c.signed && c.width > 1));
    let globals: Vec<usize> = columns.iter().enumerate()
        .filter(|(k, c)| eligible_global(c) && varies(*k))
        .map(|(k, _)| k)
        .take(8)
        .collect();
    if globals.is_empty() || !globals.iter().any(|&k| columns[k].math_int) {
        return Vec::new();
    }
    let lifted_globals: Vec<Column> = globals.iter().map(|&k| Column {
        word: lift_math_word(&columns[k]),
        width: 0,
        signed: true,
        math_int: true,
        param: false,
    }).collect();
    let mut found = Vec::new();
    let has_bv_global = globals.iter().any(|&k| !columns[k].math_int);
    if has_bv_global {
        let base_rows: Vec<Vec<i128>> = rows.iter().map(|row| globals.iter().map(|&k| row[k]).collect()).collect();
        for atom in relations(&lifted_globals, &base_rows) {
            if let Atom::Compare(Order::Eq, x, y) = &atom {
                let touches_as_int = has_as_int(x) || has_as_int(y);
                let touches_math = globals.iter().filter(|&&k| columns[k].math_int).any(|&k| {
                    let w = &columns[k].word;
                    x.any(&|t| t == w) || y.any(&|t| t == w)
                });
                if touches_as_int && touches_math {
                    found.push(atom);
                }
            }
        }
    }
    if prices.is_empty() {
        return found;
    }
    let price_cols: Vec<usize> = columns.iter().enumerate()
        .filter(|(k, c)| (c.math_int || (!c.signed && c.width > 1)) && matches!(&c.word, Word::Param(name) if prices.contains(name.as_str())) && varies(*k))
        .map(|(k, _)| k)
        .take(2)
        .collect();
    let mut run_for = |selected: &[usize]| {
        let mut cols = lifted_globals.clone();
        for &p in selected {
            let p_word = lift_math_word(&columns[p]);
            for g in &lifted_globals {
                cols.push(Column {
                    word: Word::Op(Arith::Times, Box::new(p_word.clone()), Box::new(g.word.clone())),
                    width: 0,
                    signed: true,
                    math_int: true,
                    param: false,
                });
            }
        }
        let mut samples = Vec::with_capacity(rows.len());
        for row in rows {
            let mut out: Vec<i128> = globals.iter().map(|&k| row[k]).collect();
            for &p in selected {
                let pv = row[p];
                for &k in &globals {
                    let Some(prod) = row[k].checked_mul(pv) else { return };
                    out.push(prod);
                }
            }
            samples.push(out);
        }
        for atom in relations(&cols, &samples) {
            if has_product(&atom) && !found.contains(&atom) {
                found.push(atom);
            }
        }
    };
    for &p in &price_cols {
        run_for(&[p]);
    }
    if price_cols.len() == 2 && globals.len() <= 5 {
        run_for(&price_cols);
    }
    found
}

/// A parameter that changes between runs can be the cost of an operation.
/// Give the relation finder both the count and its cost. For example, if
/// a flush costs C per buffered item, the extra columns let it recover
/// ios + C * buffered == acked + C * acked. The guesses go through the
/// same refutation and inductive checks as the linear ones.
fn products(columns: &[Column], rows: &[Vec<i128>], prices: &BTreeSet<&str>) -> Vec<Atom> {
    let Some(first) = rows.first() else { return Vec::new() };
    let mut found = products_math_int(columns, rows, prices);
    if !prices.is_empty() {
        // Bound the matrix and the number of nonlinear solver questions.
        let varies = |k: usize| rows.iter().any(|row| row[k] != first[k]);
        let wide = |c: &Column| !c.math_int && c.width == 64 && !c.signed;
        let globals: Vec<usize> = columns.iter().enumerate()
            .filter(|(k, c)| wide(c) && matches!(c.word, Word::Global(_)) && varies(*k))
            .map(|(k, _)| k).take(8).collect();
        if !globals.is_empty() {
            let price_cols: Vec<usize> = columns.iter().enumerate()
                .filter(|(k, c)| wide(c) && matches!(&c.word, Word::Param(name) if prices.contains(name.as_str())) && varies(*k))
                .map(|(k, _)| k)
                .take(2)
                .collect();
            let mut run_u64 = |selected: &[usize]| {
                let mut cols: Vec<Column> = globals.iter().map(|&k| columns[k].clone()).collect();
                for &p in selected {
                    let price_word = columns[p].word.clone();
                    for &k in &globals {
                        let c = &columns[k];
                        cols.push(Column {
                            word: Word::Op(Arith::Times, Box::new(price_word.clone()), Box::new(c.word.clone())),
                            ..c.clone()
                        });
                    }
                }
                let samples: Vec<Vec<i128>> = rows.iter().map(|row| {
                    let mut out: Vec<i128> = globals.iter().map(|&k| row[k]).collect();
                    for &p in selected {
                        let pv = row[p] as u64;
                        for &k in &globals {
                            out.push(i128::from((row[k] as u64).wrapping_mul(pv)));
                        }
                    }
                    out
                }).collect();
                for atom in relations(&cols, &samples) {
                    if has_product(&atom) && !found.contains(&atom) {
                        found.push(atom);
                    }
                }
            };
            for &p in &price_cols {
                run_u64(&[p]);
            }
            if price_cols.len() == 2 && globals.len() <= 5 {
                run_u64(&price_cols);
            }
        }
    }
    found.truncate(6);
    found
}

fn eval_credit_word(w: &Word, columns: &[Column], row: &[i128]) -> Option<u128> {
    match w {
        Word::Number(n) => Some(u128::from(*n)),
        Word::Global(_) | Word::Param(_) => {
            let idx = columns.iter().position(|c| c.word == *w)?;
            Some(u128::from(row[idx] as u64))
        }
        Word::Op(Arith::Times, a, b) => {
            let x = eval_credit_word(a, columns, row)?;
            let y = eval_credit_word(b, columns, row)?;
            let p = x.checked_mul(y)?;
            (p <= u128::from(u64::MAX)).then_some(p)
        }
        _ => None,
    }
}

/// Emit no-wrap lower bounds for each side of an exact, non-wrapping credit equation.
fn credit_bounds(columns: &[Column], rows: &[Vec<i128>], equations: &[Atom]) -> Vec<Atom> {
    let mut out = Vec::new();
    if rows.is_empty() {
        return out;
    }
    for eq in equations {
        if is_math_atom(eq, columns) {
            continue;
        }
        let Atom::Compare(Order::Eq, Word::Sum(more, less), Word::Number(0)) = eq else { continue };
        let ok = rows.iter().all(|row| {
            let sum_side = |side: &[Word]| -> Option<u128> {
                let mut acc = 0u128;
                for w in side {
                    acc = acc.checked_add(eval_credit_word(w, columns, row)?)?;
                }
                (acc <= u128::from(u64::MAX)).then_some(acc)
            };
            matches!((sum_side(more), sum_side(less)), (Some(l), Some(r)) if l == r)
        });
        if !ok {
            continue;
        }
        for side in [more, less] {
            if side.len() < 2 {
                continue;
            }
            let total = Word::Sum(side.clone(), Vec::new());
            let mut seen = BTreeSet::new();
            for w in side {
                if seen.insert(w) {
                    out.push(Atom::Compare(Order::Le, w.clone(), total.clone()));
                }
            }
        }
    }
    out.truncate(12);
    out
}

fn wide(c: &Column) -> Word {
    if c.width == 64 { c.word.clone() } else { Word::Wide(Box::new(c.word.clone()), 64) }
}

fn divisor(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { divisor(b, a % b) }
}

/// The least and the greatest of `values`, what divides every distance between them, and whether
/// they are more than two.
fn spread(values: impl Iterator<Item = u64> + Clone) -> Option<(u64, u64, u64, bool)> {
    let first = values.clone().next()?;
    let (mut low, mut high, mut step) = (first, first, 0);
    let mut different = BTreeSet::new();
    for v in values {
        (low, high) = (low.min(v), high.max(v));
        step = divisor(step, v.abs_diff(first));
        if different.len() < 3 {
            different.insert(v);
        }
    }
    Some((low, high, step, different.len() > 2))
}

fn spread_signed(values: &[i64]) -> Option<(i64, i64, u64, bool)> {
    let first = *values.first()?;
    let (mut low, mut high, mut step) = (first, first, 0u64);
    let mut different = BTreeSet::new();
    for &v in values {
        (low, high) = (low.min(v), high.max(v));
        step = divisor(step, v.abs_diff(first));
        if different.len() < 3 {
            different.insert(v);
        }
    }
    Some((low, high, step, different.len() > 2))
}

fn say_signed(word: Word, width: u32, values: &[i64], numbers: Option<&BTreeSet<u64>>, out: &mut Vec<Atom>) {
    let Some((low, high, step, several)) = spread_signed(values) else { return };
    if low == high {
        return;
    }
    if several && step > 1 && fits_signed(width, i128::from(step)) {
        let step_i = step as i64;
        let rem = values[0] % step_i;
        if values.iter().all(|&v| v % step_i == rem) {
            out.push(Atom::Compare(
                Order::Eq,
                Word::Op(Arith::Rem, Box::new(word.clone()), Box::new(Word::Number(mask(width, step_i)))),
                Word::Number(mask(width, rem)),
            ));
        }
    }
    let Some(numbers) = numbers else { return };
    if high < max_signed(width) && numbers.contains(&high.unsigned_abs()) {
        out.push(Atom::Compare(Order::Le, word.clone(), Word::Number(mask(width, high))));
    }
    if low > min_signed(width) && numbers.contains(&low.unsigned_abs()) {
        out.push(Atom::Compare(Order::Ge, word, Word::Number(mask(width, low))));
    }
}

fn say_unsigned(word: Word, values: &[u64], known: bool, numbers: Option<&BTreeSet<u64>>, out: &mut Vec<Atom>) {
    let Some((low, high, step, several)) = spread(values.iter().copied()) else { return };
    if low == high {
        return;
    }
    if several && step > 1 {
        out.push(Atom::Compare(Order::Eq, Word::Op(Arith::Rem, Box::new(word.clone()), Box::new(Word::Number(step))), Word::Number(low % step)));
    }
    let Some(numbers) = numbers else { return };
    if numbers.contains(&high) {
        out.push(Atom::Compare(Order::Le, word.clone(), Word::Number(high)));
    }
    if low > u64::from(known) && numbers.contains(&low) {
        out.push(Atom::Compare(Order::Ge, word, Word::Number(low)));
    }
}

fn bounds(columns: &[Column], rows: &[Vec<i128>], numbers: Option<&BTreeSet<u64>>) -> Vec<Atom> {
    let mut out = Vec::new();
    let all = |k: usize| rows.iter().map(move |r| r[k] as u64);
    let all_int = |k: usize| rows.iter().map(move |r| r[k]);
    if !rows.is_empty() {
        for (k, c) in columns.iter().enumerate().filter(|(_, c)| c.math_int && !c.param) {
            if all_int(k).all(|v| v >= 0) && (all_int(k).any(|v| v == 0) || numbers.is_some()) {
                out.push(Atom::Compare(Order::Ge, c.word.clone(), Word::Number(0)));
            }
        }
        for (a, x) in columns.iter().enumerate().filter(|(_, c)| c.math_int && !c.param) {
            for (b, y) in columns.iter().enumerate().filter(|(b, c)| *b != a && c.math_int && !c.param) {
                if all_int(b).zip(all_int(a)).all(|(bv, av)| bv <= av) && all_int(b).zip(all_int(a)).any(|(bv, av)| bv < av) {
                    out.push(Atom::Compare(Order::Le, y.word.clone(), x.word.clone()));
                }
            }
        }
        for (g, gx) in columns.iter().enumerate().filter(|(_, c)| !c.math_int && !c.signed && c.width > 1 && !c.param) {
            for (m, mx) in columns.iter().enumerate().filter(|(_, c)| c.math_int && !c.param) {
                if all_int(g).zip(all_int(m)).all(|(gv, mv)| gv <= mv) && all_int(g).zip(all_int(m)).any(|(gv, mv)| gv < mv) {
                    out.push(Atom::Compare(Order::Le, Word::AsInt(Box::new(gx.word.clone())), mx.word.clone()));
                }
            }
        }
    }
    for (k, c) in columns.iter().enumerate().filter(|(_, c)| !c.math_int && c.width > 1 && !c.param) {
        if c.signed {
            let values: Vec<i64> = all(k).map(|v| signed(c.width, v)).collect();
            say_signed(c.word.clone(), c.width, &values, numbers, &mut out);
        } else {
            say_unsigned(c.word.clone(), &all(k).collect::<Vec<_>>(), true, numbers, &mut out);
        }
    }
    let mut under: Vec<(Word, Vec<u64>)> = Vec::new();
    for (a, x) in columns.iter().enumerate() {
        if x.math_int {
            continue;
        }
        for (b, y) in columns.iter().enumerate().filter(|(b, _)| *b != a) {
            if y.math_int || (x.param && y.param) {
                continue;
            }
            if x.signed && y.signed {
                if x.width != y.width || x.width <= 1 {
                    continue;
                }
                let fits = |v: &i64| *v >= min_signed(x.width) && *v <= max_signed(x.width);
                let of = |op: fn(i64, i64) -> Option<i64>| {
                    all(a).zip(all(b)).map(|(xv, yv)| op(signed(x.width, xv), signed(y.width, yv))).collect::<Option<Vec<i64>>>()
                };
                if let Some(values) = of(i64::checked_sub).filter(|all| all.iter().all(fits)) {
                    say_signed(sum(columns, &[a], &[b]), x.width, &values, numbers, &mut out);
                }
                if a < b && !x.param && !y.param {
                    if let Some(values) = of(i64::checked_add).filter(|all| all.iter().all(fits)) {
                        say_signed(sum(columns, &[a, b], &[]), x.width, &values, numbers, &mut out);
                    }
                }
                continue;
            }
            if x.signed || y.signed {
                continue;
            }
            let of = |op: fn(u64, u64) -> Option<u64>| all(a).zip(all(b)).map(|(x, y)| op(x, y)).collect::<Option<Vec<u64>>>();
            if x.width > 1 || y.width > 1 {
                if let Some(values) = of(u64::checked_sub) {
                    let word = sum(columns, &[a], &[b]);
                    say_unsigned(word.clone(), &values, true, numbers, &mut out);
                    if !x.param && !y.param {
                        under.push((word, values));
                    }
                }
            }
            if a < b && !x.param && !y.param {
                let fits = |v: &u64| x.width != y.width || x.width == 1 || x.width == 64 || *v >> x.width == 0;
                if let Some(values) = of(u64::checked_add).filter(|all| all.iter().all(fits)) {
                    let word = sum(columns, &[a, b], &[]);
                    say_unsigned(word.clone(), &values, true, numbers, &mut out);
                    under.push((word, values));
                }
            }
        }
    }
    for (p, param) in columns.iter().enumerate().filter(|(_, c)| numbers.is_some() && c.param && !c.math_int && c.width == 64 && !c.signed) {
        for (word, values) in &under {
            let narrow = matches!(word, Word::Sum(more, _) if more.iter().any(|w| !matches!(w, Word::Wide(..)) && columns.iter().any(|c| c.word == *w && c.width != 64)));
            let within = values.iter().zip(all(p)).all(|(v, p)| *v <= p);
            if !narrow && within && values.iter().zip(all(p)).any(|(v, p)| *v == p) {
                out.push(Atom::Compare(Order::Le, word.clone(), param.word.clone()));
            }
        }
    }
    if !rows.is_empty() {
        for (k, c) in columns.iter().enumerate().filter(|(_, c)| !c.math_int && c.width > 1 && !c.signed && !c.param) {
            for (p, param) in columns.iter().enumerate().filter(|(_, p)| p.param && !p.math_int && p.width == c.width && !p.signed) {
                if all(k).zip(all(p)).all(|(v, pv)| v < pv) && all(k).zip(all(p)).any(|(v, pv)| v.checked_add(1) == Some(pv)) {
                    out.push(Atom::Compare(Order::Lt, c.word.clone(), param.word.clone()));
                } else if all(k).zip(all(p)).all(|(v, pv)| v <= pv) && all(k).zip(all(p)).any(|(v, pv)| v == pv) {
                    out.push(Atom::Compare(Order::Le, c.word.clone(), param.word.clone()));
                }
            }
        }
        for (a, x) in columns.iter().enumerate().filter(|(_, c)| !c.math_int && c.width > 1 && !c.signed && !c.param) {
            for (b, y) in columns.iter().enumerate().filter(|(b, c)| *b != a && !c.math_int && c.width == x.width && !c.signed && !c.param) {
                if all(b).zip(all(a)).all(|(bv, av)| bv <= av) && all(b).zip(all(a)).any(|(bv, av)| bv < av) {
                    out.push(Atom::Compare(Order::Le, y.word.clone(), x.word.clone()));
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn columns(names: &[(&str, u32)]) -> Vec<Column> {
        names.iter().map(|(n, width)| Column { word: Word::Global((*n).into()), width: *width, signed: false, math_int: false, param: false }).collect()
    }

    #[test]
    fn finds_signed_remainders_relations_and_bounds() {
        let all: Vec<Column> = [("n", 32), ("a", 32), ("b", 32)]
            .iter()
            .map(|(n, width)| Column { word: Word::Global((*n).into()), width: *width, signed: true, math_int: false, param: false })
            .collect();
        let rows: Vec<Vec<i128>> = [(-6, -4), (-4, -1), (-2, 2), (0, -3), (2, 0), (4, 6), (6, 3)]
            .iter()
            .map(|(n, a)| vec![i128::from(mask(32, *n)), i128::from(mask(32, *a)), i128::from(mask(32, a - 3))])
            .collect();
        let word = |n: &str| Word::Global(n.into());
        let found_rel = relations(&all, &rows);
        assert!(found_rel.contains(&Atom::Compare(Order::Eq, word("a"), plus(word("b"), 3))), "{found_rel:?}");
        let found_bounds = bounds(&all, &rows, Some(&BTreeSet::from([6, 12])));
        let rest = Word::Op(Arith::Rem, Box::new(word("n")), Box::new(Word::Number(2)));
        assert!(found_bounds.contains(&Atom::Compare(Order::Eq, rest, Word::Number(0))), "{found_bounds:?}");
        assert!(found_bounds.contains(&Atom::Compare(Order::Ge, word("n"), Word::Number(mask(32, -6)))), "{found_bounds:?}");
        assert!(found_bounds.contains(&Atom::Compare(Order::Le, word("n"), Word::Number(6))), "{found_bounds:?}");
    }

    #[test]
    fn finds_the_linear_relations_of_some_rows() {
        let all = columns(&[("a", 64), ("b", 64), ("c", 64), ("d", 64)]);
        let rows: Vec<Vec<i128>> = [(1, 5), (2, 9), (7, 0), (4, 4), (0, 1)].iter().map(|(a, c)| vec![*a, a + 3, *c, 2 * a + c]).collect();
        let word = |n: &str| Word::Global(n.into());
        let found = relations(&all, &rows);
        assert_eq!(found.len(), 2, "{found:?}");
        assert!(found.contains(&Atom::Compare(Order::Eq, word("b"), plus(word("a"), 3))), "{found:?}");
        let whole = |x: &Word| matches!(x, Word::Sum(more, away) if more.len() + away.len() == 4);
        assert!(found.iter().any(|a| matches!(a, Atom::Compare(Order::Eq, x, Word::Number(0)) if whole(x))), "{found:?}");
    }

    #[test]
    fn finds_buffered_credit_across_prices_but_not_after_a_wrong_charge() {
        let mut all = columns(&[("C", 64), ("acked", 64), ("buf", 64), ("ios", 64)]);
        all[0].word = Word::Param("C".into());
        all[0].param = true;
        let prices = BTreeSet::from(["C"]);
        let mut rows = Vec::new();
        for c in [2i128, 3, 5] {
            for acked in 0..16i128 {
                let buf = acked % 4;
                rows.push(vec![c, acked, buf, acked + c * (acked - buf)]);
            }
        }
        assert!(products(&all, &rows[..16], &prices).is_empty());
        assert!(products(&all, &rows, &BTreeSet::from(["K"])).is_empty());
        let found = products(&all, &rows, &prices);
        assert_eq!(found.len(), 1, "{found:?}");
        let Atom::Compare(Order::Eq, Word::Sum(more, less), Word::Number(0)) = &found[0] else {
            panic!("expected a credit equation, got {found:?}");
        };
        let cost = |k: usize| Word::Op(Arith::Times, Box::new(all[0].word.clone()), Box::new(all[k].word.clone()));
        let side = |words: &[Word], k: usize, n: usize| words.len() == 2 && words.contains(&all[k].word) && words.contains(&cost(n));
        assert!(side(more, 3, 2) && side(less, 1, 1) || side(less, 3, 2) && side(more, 1, 1), "{found:?}");
        rows[21][3] += 1;
        assert!(products(&all, &rows, &prices).is_empty());
    }

    #[test]
    fn credit_bounds_emits_no_wrap_guards_and_rejects_wrapping_samples() {
        let mut all = columns(&[("C", 64), ("acked", 64), ("buf", 64), ("ios", 64)]);
        all[0].word = Word::Param("C".into());
        all[0].param = true;
        let prices = BTreeSet::from(["C"]);
        let mut rows = Vec::new();
        for c in [2i128, 3, 5] {
            for acked in 0..16i128 {
                let buf = acked % 4;
                rows.push(vec![c, acked, buf, acked + c * (acked - buf)]);
            }
        }
        let eqs = products(&all, &rows, &prices);
        assert_eq!(eqs.len(), 1, "{eqs:?}");
        let guards = credit_bounds(&all, &rows, &eqs);
        assert_eq!(guards.len(), 4, "{guards:?}");
        assert!(guards.iter().all(|a| matches!(a, Atom::Compare(Order::Le, _, Word::Sum(side, less)) if side.len() == 2 && less.is_empty())), "{guards:?}");
        let mut wrapped = rows.clone();
        let big = u64::MAX - 2;
        wrapped.push(vec![2, i128::from(big), 1, i128::from(big.wrapping_add(2u64.wrapping_mul(big - 1)))]);
        assert!(credit_bounds(&all, &wrapped, &eqs).is_empty());
    }

    fn from_runs(source: &str) -> Vec<String> {
        use crate::formal::control::{
            saved::written,
            solver::{hang_guard, Meter},
            stated,
            steps::{build, Setup},
            term::Terms,
        };
        let parsed = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
        let mut program = parsed.for_build(crate::ast::Only::Model);
        program.apply_model(None).unwrap();
        let mut terms = Terms::default();
        let setup = Setup {
            program: &program, selected: &[], unlimited: false, pinned: &[], offsets: &[], witnesses: false,
            promise: None, asked: &[], most: None, facts: Vec::new(), ordered: false,
        };
        let system = build(&setup, &mut terms).unwrap_or_else(|e| panic!("{}", e.what));
        let goals = stated(&program);
        let meter = Meter::new(40_000_000, std::time::Instant::now() + hang_guard());
        let mut search = Search::new(&system, terms, &goals, &meter);
        search.walk(1200, &mut BTreeMap::new()).unwrap();
        let mut facts = search.measured(false).unwrap();
        search.unrefuted(&mut facts).unwrap();
        facts.iter().filter_map(|f| written::fact(&search.terms, &system, &search.names, f)).collect()
    }

    #[test]
    fn distinct_workers_keep_the_observed_gap_but_a_collision_rules_it_out() {
        let source = r#"param N: usize = 3;
model { N = 2; }
shared next: u32 = 0;
shared active: u32 = 0;
proc worker[i in 0..N] {
    let start: u32 = fetch next += 2;
    label reserved;
    fetch active += 1;
    label busy;
    fetch active -= 1;
}
invariant disjoint: forall a in 0..N { forall b in 0..N {
    a == b || !worker[a].at(busy) || !worker[b].at(busy)
    || worker[a].start.wrapping_sub(worker[b].start) >= 2
} };
"#;
        for size in [2, 3] {
            let model = source.replace("N = 2;", &format!("N = {size};"));
            let written = from_runs(&model);
            let has_gap = |s: &str| s.matches("forall ").count() == 2 && s.contains("start.wrapping_sub(") && s.contains(">= 2");
            let spacing = written.iter().find(|s| has_gap(s));
            let text = spacing.unwrap_or_else(|| panic!("missing worker spacing in {written:?}"));
            crate::formal::control::saved::Fact::parse(text).unwrap();
            let broken = from_runs(&model.replace("fetch next += 2", "fetch next += 1"));
            assert!(!broken.iter().any(|s| has_gap(s)), "{broken:?}");
        }
    }

    #[test]
    fn distinct_workers_keep_parameterized_gap_and_reject_short_step() {
        let source = r#"param N: usize = 3;
param K: u32 = 2;
model { N = 2; K = 2; }
shared next: u32 = 0;
shared active: u32 = 0;
proc worker[i in 0..N] {
    let start: u32 = fetch next += K;
    label reserved;
    fetch active += 1;
    label busy;
    fetch active -= 1;
}
invariant disjoint: forall a in 0..N { forall b in 0..N {
    a == b || !worker[a].at(busy) || !worker[b].at(busy)
    || worker[a].start.wrapping_sub(worker[b].start) >= K
} };
"#;
        let written = from_runs(source);
        let has_gap = |s: &str| s.matches("forall ").count() == 2 && s.contains("start.wrapping_sub(") && s.contains(">= K");
        let text = written.iter().find(|s| has_gap(s)).unwrap_or_else(|| panic!("missing parameterized spacing in {written:?}"));
        crate::formal::control::saved::Fact::parse(text).unwrap();
        let short = source
            .replace("model { N = 2; K = 2; }", "model { N = 2; K = 2; constraint K >= 2; }")
            .replace("fetch next += K;", "fetch next += K - 1;");
        let broken = from_runs(&short);
        assert!(!broken.iter().any(|s| has_gap(s)), "{broken:?}");
    }

    #[test]
    fn a_price_times_a_count_is_mined_from_runs_and_can_be_saved() {
        let source = "param C: usize = 3;
            shared n: usize = 0; aux reads: usize = 0; aux acked: usize = 0;
            proc p[i in 0..2] {
                loop {
                    fetch n += 1;
                    aux { acked += 1; reads += C; }
                    fetch n -= 1;
                }
            }
            invariant budget: reads <= C * acked;";
        let written = from_runs(source);
        let credit = written.iter().find(|s| s.contains("C.wrapping_mul(acked)") && s.contains("reads"));
        let text = credit.unwrap_or_else(|| panic!("missing credit in {written:?}"));
        crate::formal::control::saved::Fact::parse(text).unwrap();
    }

    #[test]
    fn finds_remainders_and_narrow_differences() {
        let all = columns(&[("n", 32), ("sent", 32), ("taken", 32)]);
        let rows: Vec<Vec<i128>> = (0..40i128).map(|k| vec![3 * k + 1, k * k + k % 5, k * k]).collect();
        let found = bounds(&all, &rows, Some(&BTreeSet::from([4])));
        let word = |n: &str| Word::Global(n.into());
        let rest = Word::Op(Arith::Rem, Box::new(word("n")), Box::new(Word::Number(3)));
        assert!(found.contains(&Atom::Compare(Order::Eq, rest, Word::Number(1))), "{found:?}");
        let apart = Word::Sum(vec![word("sent")], vec![word("taken")]);
        assert!(found.contains(&Atom::Compare(Order::Le, apart, Word::Number(4))), "{found:?}");
    }

    #[test]
    fn finds_unbounded_math_int_credit_equation_and_rejects_wrong_charge() {
        use crate::formal::control::{
            saved::written,
            solver::{hang_guard, Meter},
            stated,
            steps::{build, Setup},
            term::Terms,
        };
        let math_col = |word: Word, param: bool| Column { word, width: 0, signed: true, math_int: true, param };
        let all = vec![
            Column { word: Word::Param("C".into()), width: 64, signed: false, math_int: false, param: true },
            math_col(Word::Global("acked".into()), false),
            Column { word: Word::Global("buf".into()), width: 64, signed: false, math_int: false, param: false },
            math_col(Word::Global("ios".into()), false),
        ];
        let prices = BTreeSet::from(["C"]);
        let mut rows = Vec::new();
        for c in [4i128, 5, 10_000] {
            for k in 0..8i128 {
                let acked = 10_000_000_000_000_000_000i128 + k * 7;
                let buf = k % 4;
                let ios = (acked - buf) * (c + 1);
                rows.push(vec![c, acked, buf, ios]);
            }
        }
        let eqs = products(&all, &rows, &prices);
        assert_eq!(eqs.len(), 1, "{eqs:?}");
        assert!(credit_bounds(&all, &rows, &eqs).is_empty(), "MathInt equations need no wrap guards");
        let source = r#"
use std::sync::Mutex;
param C: usize = 4;
shared buf: Mutex<usize> = 0;
aux ios: Int = 0;
aux acked: Int = 0;
proc writer {
    loop {
        lock b = buf {
            if *b < C {
                *b += 1;
                aux { acked += 1; }
            }
        }
    }
}
proc flusher {
    loop {
        lock b = buf {
            if *b > 0 {
                let n: usize = *b;
                *b = 0;
                aux { ios += n as Int * (C as Int + 1); }
            }
        }
    }
}
invariant budget: ios <= (C as Int + 1) * acked;
"#;
        let parsed = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
        let mut program = parsed.for_build(crate::ast::Only::Model);
        program.apply_model(None).unwrap();
        let mut terms = Terms::default();
        let setup = Setup {
            program: &program, selected: &[], unlimited: false, pinned: &[], offsets: &[], witnesses: false,
            promise: None, asked: &[], most: None, facts: Vec::new(), ordered: false,
        };
        let system = build(&setup, &mut terms).unwrap_or_else(|e| panic!("{}", e.what));
        let goals = stated(&program);
        let meter = Meter::new(40_000_000, std::time::Instant::now() + hang_guard());
        let mut search = Search::new(&system, terms, &goals, &meter);
        let fact = Fact::new(Vec::new(), Vec::new(), eqs);
        let text = written::fact(&search.terms, &system, &search.names, &fact).expect("format math int credit");
        assert!(text.contains("(buf as Int)") && text.contains("(C as Int)"), "{text}");
        assert!(!text.contains("wrapping_"), "{text}");
        crate::formal::control::saved::Fact::parse(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
        let mut bad = rows;
        bad[5][3] += 1;
        assert!(products(&all, &bad, &prices).is_empty());
        let _ = &mut search;
    }

    #[test]
    fn finds_two_price_credit_equation() {
        let mut all = columns(&[("C", 64), ("D", 64), ("acked", 64), ("buf", 64), ("ios", 64)]);
        all[0].word = Word::Param("C".into());
        all[0].param = true;
        all[1].word = Word::Param("D".into());
        all[1].param = true;
        let prices = BTreeSet::from(["C", "D"]);
        let mut rows = Vec::new();
        for (c, d) in [(2i128, 3i128), (3, 5), (4, 7), (5, 2)] {
            for acked in 0..8i128 {
                let buf = acked % 3;
                rows.push(vec![c, d, acked, buf, (c + d) * (acked - buf)]);
            }
        }
        let eqs = products(&all, &rows, &prices);
        assert!(eqs.iter().any(|a| {
            let Atom::Compare(Order::Eq, Word::Sum(more, less), Word::Number(0)) = a else { return false };
            let both = more.iter().chain(less);
            let names = both.cloned().collect::<Vec<_>>();
            let has_price = |p: &str| names.iter().any(|w| matches!(w, Word::Op(Arith::Times, x, _) if **x == Word::Param(p.into())));
            has_price("C") && has_price("D")
        }), "{eqs:?}");
    }

    #[test]
    fn bfs_explorer_reaches_constrained_params_and_imports_states() {
        use crate::formal::control::{
            saved::written,
            solver::{hang_guard, Meter},
            stated,
            steps::{build, Setup},
            term::{Terms, Value},
        };
        let source = r#"
use std::sync::Mutex;
param C: usize = 10;
model { constraint C >= 10; }
shared buf: Mutex<usize> = 0;
aux ios: Int = 0;
aux acked: Int = 0;
proc writer {
    loop {
        lock b = buf {
            if *b < C {
                *b += 1;
                aux { acked += 1; }
            }
        }
    }
}
proc flusher {
    loop {
        lock b = buf {
            if *b > 0 {
                let n: usize = *b;
                *b = 0;
                aux { ios += n as Int * (C as Int + 1); }
            }
        }
    }
}
invariant budget: ios <= (C as Int + 1) * acked;
"#;
        let parsed = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
        let mut program = parsed.for_build(crate::ast::Only::Model);
        program.apply_model(None).unwrap();
        let mut terms = Terms::default();
        let setup = Setup {
            program: &program, selected: &[], unlimited: false, pinned: &[], offsets: &[], witnesses: false,
            promise: None, asked: &[], most: None, facts: Vec::new(), ordered: false,
        };
        let system = build(&setup, &mut terms).unwrap_or_else(|e| panic!("{}", e.what));
        let goals = stated(&program);
        let meter = Meter::new(40_000_000, std::time::Instant::now() + hang_guard());
        let mut search = Search::new(&system, terms, &goals, &meter);
        search.explore(600, &mut BTreeMap::new()).unwrap();
        let facts = search.measured(false).unwrap();
        let texts: Vec<String> = facts.iter().filter_map(|f| written::fact(&search.terms, &system, &search.names, f)).collect();
        assert!(texts.iter().any(|t| t.contains("ios") && t.contains("(buf as Int)") && t.contains("(C as Int)")), "{texts:?}");

        let mut import_search = Search::new(&system, search.terms.clone(), &goals, &meter);
        let now = view(&import_search.terms, &system.state);
        let c_term = system.params.iter().find(|p| p.0 == "C").unwrap().1;
        let buf_term = now.globals["buf"].0;
        let ios_term = now.globals["ios"].0;
        let acked_term = now.globals["acked"].0;
        let mut snapshots = Vec::new();
        for c in [10u64, 11, 13] {
            for acked in 0..5i128 {
                let buf = acked % 3;
                let ios = (acked - buf) * (i128::from(c) + 1);
                let mut snap = BTreeMap::new();
                snap.insert(c_term, Value::Word(c));
                snap.insert(buf_term, Value::Word(buf as u64));
                snap.insert(ios_term, Value::Int(ios));
                snap.insert(acked_term, Value::Int(acked));
                snapshots.push(snap);
            }
        }
        assert_eq!(import_search.import_states(&snapshots), snapshots.len());
        assert_eq!(import_search.import_states(&snapshots), 0);
        let imported = import_search.measured(false).unwrap();
        let imported_texts: Vec<String> = imported.iter().filter_map(|f| written::fact(&import_search.terms, &system, &import_search.names, f)).collect();
        assert!(imported_texts.iter().any(|t| t.contains("ios") && t.contains("(buf as Int)") && t.contains("(C as Int)")), "{imported_texts:?}");
    }
}
