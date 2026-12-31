//! Says what terms mean in clauses over their bits.

use super::dag::{Dag, Map, Op, N};
use super::sat::{Lit, Sat};

const YES: Lit = 0;
const NO: Lit = 1;

/// The bits of each term, the lowest first. Only those of the terms that a question asks for are
/// ever made.
pub struct Bits<'d> {
    dag: &'d Dag,
    pub sat: Sat,
    /// Where the bits of each term start: `0` unvisited, `1` queued, `offset + 2` made.
    at: Vec<u32>,
    bits: Vec<Lit>,
    ands: Map<(Lit, Lit), Lit>,
    xors: Map<(Lit, Lit), Lit>,
    /// The index and the value of each read, by array.
    pub reads: Map<u128, Vec<(N, N)>>,
    /// For a variable `n`, `(known_mask, known_val)` of bits provably constant from top-level assertions.
    fixed: Map<N, (u128, u128)>,
    open: Vec<N>,
    queue: Vec<N>,
}

impl<'d> Bits<'d> {
    /// In the memory of an earlier `sat`.
    pub fn new(dag: &'d Dag, sat: Sat) -> Self {
        let mut sat = sat.anew();
        let yes = sat.var();
        sat.add(&[yes]);
        Bits {
            dag,
            sat,
            at: vec![0; dag.len()],
            bits: Vec::new(),
            ands: Map::default(),
            xors: Map::default(),
            reads: Map::default(),
            fixed: Map::default(),
            open: Vec::new(),
            queue: Vec::new(),
        }
    }

    /// Learns provably constant bits of word variables from unconditional top-level assertions
    /// (upper bounds `v < C`, `v <= C`, and finite enumerations `v = C1 \/ ... \/ v = Ck`),
    /// collapsing wide bitvector circuits before bit-blasting.
    pub fn bound(&mut self, assertions: &[N]) {
        let mut pin = |v: N, km: u128, kv: u128| -> bool {
            let entry = self.fixed.entry(v).or_insert((0, 0));
            let conflict = (entry.0 & km) & (entry.1 ^ kv);
            if conflict != 0 {
                return false;
            }
            entry.0 |= km;
            entry.1 |= kv & km;
            true
        };
        for &a in assertions {
            let node = self.dag.at(a);
            match (node.op, &node.args[..]) {
                // v < C  =>  v <= C - 1
                (Op::Less, &[v, c]) if self.dag.at(v).op == Op::Var => {
                    if let Some(val) = self.dag.num(c) {
                        if val == 0 {
                            self.sat.add(&[]);
                            return;
                        }
                        let km = upper_zero_mask(val - 1, self.dag.width(v));
                        if km != 0 && !pin(v, km, 0) {
                            self.sat.add(&[]);
                            return;
                        }
                    }
                }
                (Op::Not, &[inner]) => {
                    let inner_node = self.dag.at(inner);
                    match (inner_node.op, &inner_node.args[..]) {
                        // !(C < v)  =>  v <= C
                        (Op::Less, &[c, v]) if self.dag.at(v).op == Op::Var => {
                            if let Some(val) = self.dag.num(c) {
                                let km = upper_zero_mask(val, self.dag.width(v));
                                if km != 0 && !pin(v, km, 0) {
                                    self.sat.add(&[]);
                                    return;
                                }
                            }
                        }
                        // !(and !(v == C1) !(v == C2) ...)  =>  v in {C1, C2, ...}
                        (Op::And, args) if !args.is_empty() => {
                            let mut target: Option<N> = None;
                            let mut or_all: u128 = 0;
                            let mut and_all: u128 = u128::MAX;
                            let mut ok = true;
                            for &arg in args {
                                let an = self.dag.at(arg);
                                if an.op != Op::Not {
                                    ok = false;
                                    break;
                                }
                                let eq = self.dag.at(an.args[0]);
                                if eq.op != Op::Eq || eq.args.len() != 2 {
                                    ok = false;
                                    break;
                                }
                                let (p, q) = (eq.args[0], eq.args[1]);
                                let pair = if self.dag.at(p).op == Op::Var && self.dag.width(p) > 0 {
                                    self.dag.num(q).map(|val| (p, val))
                                } else if self.dag.at(q).op == Op::Var && self.dag.width(q) > 0 {
                                    self.dag.num(p).map(|val| (q, val))
                                } else {
                                    None
                                };
                                match pair {
                                    Some((v, val)) if target.is_none() || target == Some(v) => {
                                        target = Some(v);
                                        or_all |= val;
                                        and_all &= val;
                                    }
                                    _ => {
                                        ok = false;
                                        break;
                                    }
                                }
                            }
                            if ok {
                                if let Some(v) = target {
                                    let w = self.dag.width(v);
                                    let wmask = if w >= 128 { u128::MAX } else { (1u128 << w) - 1 };
                                    let km = ((!or_all) | and_all) & wmask;
                                    if km != 0 && !pin(v, km, and_all & wmask) {
                                        self.sat.add(&[]);
                                        return;
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
    }

    /// The bits of a term, if they were made.
    pub fn found(&self, n: N) -> Option<&[Lit]> {
        let v = self.at[n as usize];
        (v >= 2).then(|| {
            let from = (v - 2) as usize;
            &self.bits[from..from + self.dag.width(n).max(1) as usize]
        })
    }

    pub fn truth(&mut self, n: N) -> Lit {
        self.ensure(n);
        self.bits[(self.at[n as usize] - 2) as usize]
    }

    /// Says that `n` holds.
    pub fn assert(&mut self, n: N) {
        let node = self.dag.at(n);
        let all = self.dag.at(*node.args.first().unwrap_or(&n));
        if (node.op, all.op) == (Op::Not, Op::And) {
            let clause: Vec<Lit> = all.args.iter().map(|a| self.truth(*a) ^ 1).collect();
            self.sat.add(&clause);
        } else {
            let lit = self.truth(n);
            self.sat.add(&[lit]);
        }
    }

    /// Says that every array has one value at each index. False if that takes the clauses past `most` literals:
    /// they do not say all then, and nothing may be asked of them.
    #[must_use]
    pub fn agree(&mut self, most: usize) -> bool {
        let mut all: Vec<(u128, Vec<(N, N)>)> = std::mem::take(&mut self.reads).into_iter().collect();
        all.sort_unstable();
        for (_, reads) in &all {
            for (k, (i, v)) in reads.iter().enumerate() {
                for (j, w) in &reads[..k] {
                    if self.sat.literals() > most {
                        return false;
                    }
                    self.alike((*i, *v), (*j, *w));
                }
            }
        }
        self.reads = all.into_iter().collect();
        self.sat.literals() <= most
    }

    /// Says that two reads of one array have one value if they are at one index.
    fn alike(&mut self, (i, v): (N, N), (j, w): (N, N)) {
        let (i, j, v, w) = (self.of(i), self.of(j), self.of(v), self.of(w));
        let same = self.same(&i, &j);
        if same == NO {
            return;
        }
        for (&v, &w) in v.iter().zip(&w) {
            self.sat.add_3(same ^ 1, v ^ 1, w);
            self.sat.add_3(same ^ 1, v, w ^ 1);
        }
    }

    /// About how many literals [`Self::agree`] writes: it goes over all pairs of reads but those at two numbers.
    pub fn pairs(&self) -> usize {
        let two = |n: usize| n * n.saturating_sub(1) / 2;
        let each = |reads: &Vec<(N, N)>| {
            let numbers = reads.iter().filter(|(at, _)| self.dag.num(*at).is_some()).count();
            let width = reads.first().map_or(0, |(_, v)| self.dag.width(*v).max(1) as usize);
            (two(reads.len()) - two(numbers)) * 8 * width
        };
        self.reads.values().map(each).sum()
    }

    /// Looks for values with nothing said of arrays, and then says it of those reads alone that the values
    /// found have at one index with two values, until there are none. What cannot hold with less said
    /// cannot hold. None once that takes more than `most` work or `long` literals.
    pub fn agreeing(&mut self, most: u64, long: usize) -> Option<Result<(), Vec<Lit>>> {
        let mut all: Vec<(u128, Vec<(N, N)>)> = std::mem::take(&mut self.reads).into_iter().collect();
        all.sort_unstable();
        for (at, value) in all.iter().flat_map(|(_, reads)| reads) {
            self.of(*at);
            self.of(*value);
        }
        let end = self.sat.work.saturating_add(most);
        let answer = loop {
            if self.sat.literals() > long || self.sat.work > end {
                break None;
            }
            let answer = self.sat.solve(&[], end - self.sat.work);
            if !matches!(answer, Some(Ok(()))) {
                break answer;
            }
            let mut apart = Vec::new();
            for (_, reads) in &all {
                let mut first: Map<u128, (N, N)> = Map::default();
                for &read in reads {
                    let before = *first.entry(self.number(read.0)).or_insert(read);
                    if self.number(before.1) != self.number(read.1) {
                        apart.push((before, read));
                    }
                }
            }
            if apart.is_empty() {
                break answer;
            }
            apart.into_iter().for_each(|(a, b)| self.alike(a, b));
        };
        self.reads = all.into_iter().collect();
        answer
    }

    /// What a term is in the values found.
    fn number(&self, n: N) -> u128 {
        self.found(n).unwrap_or_default().iter().enumerate().map(|(k, l)| u128::from(self.sat.is_true(*l)) << k).sum()
    }

    fn ensure(&mut self, root: N) {
        if self.at[root as usize] >= 2 {
            return;
        }
        self.open.clear();
        self.queue.clear();
        self.open.push(root);
        while let Some(n) = self.open.pop() {
            if self.at[n as usize] != 0 {
                continue;
            }
            self.at[n as usize] = 1;
            self.queue.push(n);
            let node = self.dag.at(n);
            for &a in &node.args[..] {
                let child = if node.op == Op::Add && self.negative(a) { self.dag.at(a).args[0] } else { a };
                if self.at[child as usize] == 0 {
                    self.open.push(child);
                }
            }
        }
        let mut queue = std::mem::take(&mut self.queue);
        queue.sort_unstable();
        for &n in &queue {
            self.make(n);
        }
        queue.clear();
        self.queue = queue;
    }

    fn of(&mut self, n: N) -> Vec<Lit> {
        self.ensure(n);
        self.found(n).unwrap_or_default().to_vec()
    }

    #[inline]
    fn range(&self, n: N) -> (usize, usize) {
        let from = (self.at[n as usize] - 2) as usize;
        (from, from + self.dag.width(n).max(1) as usize)
    }

    fn negative(&self, n: N) -> bool {
        self.dag.at(n).op == Op::Neg
    }

    /// Makes the bits of a term whose parts have theirs.
    fn make(&mut self, n: N) {
        let node = self.dag.at(n);
        let width = node.width.max(1) as usize;
        let out: Vec<Lit> = match node.op {
            Op::Const => (0..width).map(|k| if (node.num >> k) & 1 == 1 { YES } else { NO }).collect(),
            Op::Var => {
                let (km, kv) = self.fixed.get(&n).copied().unwrap_or((0, 0));
                (0..width)
                    .map(|k| {
                        if (km >> k) & 1 == 1 {
                            if (kv >> k) & 1 == 1 { YES } else { NO }
                        } else {
                            self.sat.var()
                        }
                    })
                    .collect()
            }
            Op::Read => {
                self.reads.entry(node.num).or_default().push((node.args[0], n));
                (0..width).map(|_| self.sat.var()).collect()
            }
            Op::Not => {
                let (from, _) = self.range(node.args[0]);
                vec![self.bits[from] ^ 1]
            }
            Op::Flip => {
                let (from, to) = self.range(node.args[0]);
                self.bits[from..to].iter().map(|l| l ^ 1).collect()
            }
            Op::And => {
                let lits = node.args.iter().map(|&a| self.bits[(self.at[a as usize] - 2) as usize]).collect();
                vec![self.all(lits)]
            }
            Op::Eq => {
                let (af, at) = self.range(node.args[0]);
                let (bf, bt) = self.range(node.args[1]);
                let a = self.bits[af..at].to_vec();
                let b = self.bits[bf..bt].to_vec();
                vec![self.same(&a, &b)]
            }
            Op::Less => {
                let (af, at) = self.range(node.args[0]);
                let (bf, bt) = self.range(node.args[1]);
                let a = self.bits[af..at].to_vec();
                let b = self.bits[bf..bt].to_vec();
                vec![self.less(&a, &b)]
            }
            Op::Ite => {
                let c = self.bits[(self.at[node.args[0] as usize] - 2) as usize];
                let (af, _) = self.range(node.args[1]);
                let (bf, _) = self.range(node.args[2]);
                let mut res = Vec::with_capacity(width);
                for k in 0..width {
                    let (a, b) = (self.bits[af + k], self.bits[bf + k]);
                    res.push(self.choice(c, a, b));
                }
                res
            }
            Op::Both => {
                let (af, _) = self.range(node.args[0]);
                let (bf, _) = self.range(node.args[1]);
                let mut res = Vec::with_capacity(width);
                for k in 0..width {
                    let (a, b) = (self.bits[af + k], self.bits[bf + k]);
                    res.push(self.both(a, b));
                }
                res
            }
            Op::Xor => {
                let (af, _) = self.range(node.args[0]);
                let (bf, _) = self.range(node.args[1]);
                let mut res = Vec::with_capacity(width);
                for k in 0..width {
                    let (a, b) = (self.bits[af + k], self.bits[bf + k]);
                    res.push(self.differ(a, b));
                }
                res
            }
            Op::Widen => {
                let (af, at) = self.range(node.args[0]);
                let mut res = Vec::with_capacity(width);
                res.extend_from_slice(&self.bits[af..at]);
                res.resize(width, NO);
                res
            }
            Op::Extract => {
                let (af, _) = self.range(node.args[0]);
                self.bits[af + node.num as usize..][..width].to_vec()
            }
            Op::Concat => {
                let (af, at) = self.range(node.args[0]);
                let (bf, bt) = self.range(node.args[1]);
                let mut res = Vec::with_capacity((bt - bf) + (at - af));
                res.extend_from_slice(&self.bits[bf..bt]);
                res.extend_from_slice(&self.bits[af..at]);
                res
            }
            _ => {
                let mut args: Vec<Vec<Lit>> = Vec::with_capacity(node.args.len());
                for &a in &node.args[..] {
                    let child = if node.op == Op::Add && self.negative(a) { self.dag.at(a).args[0] } else { a };
                    let (cf, ct) = self.range(child);
                    args.push(self.bits[cf..ct].to_vec());
                }
                let flipped = |k: usize| -> Vec<Lit> { args[k].iter().map(|l| l ^ 1).collect() };
                match node.op {
                    Op::Add => {
                        let mut order: Vec<usize> = (0..args.len()).collect();
                        order.sort_by_key(|k| self.negative(node.args[*k]));
                        let mut sum = vec![NO; width];
                        for k in order {
                            sum = if self.negative(node.args[k]) { self.sum(&sum, &flipped(k), YES) } else { self.sum(&sum, &args[k], NO) };
                        }
                        sum
                    }
                    Op::Neg => self.sum(&flipped(0), &vec![NO; width], YES),
                    Op::Mul => self.product(&args[0], &args[1]),
                    Op::Div => self.divide(&args[0], &args[1]).0,
                    Op::Rem => self.divide(&args[0], &args[1]).1,
                    Op::Shl => self.shift(&args[0], &args[1], true, false),
                    Op::Lshr => self.shift(&args[0], &args[1], false, false),
                    Op::Ashr => self.shift(&args[0], &args[1], false, true),
                    _ => unreachable!(),
                }
            }
        };
        self.at[n as usize] = self.bits.len() as u32 + 2;
        self.bits.extend(&out);
    }

    fn all(&mut self, mut lits: Vec<Lit>) -> Lit {
        lits.retain(|l| *l != YES);
        lits.sort_unstable();
        lits.dedup();
        if lits.first() == Some(&NO) || lits.windows(2).any(|w| w[0] ^ 1 == w[1]) {
            return NO;
        }
        let pair = match lits[..] {
            [] => return YES,
            [l] => return l,
            [a, b] => Some((a, b)),
            _ => None,
        };
        if let Some(out) = pair.and_then(|p| self.ands.get(&p)) {
            return *out;
        }
        let out = self.sat.var();
        lits.iter().for_each(|l| self.sat.add_bin(out ^ 1, *l));
        let clause: Vec<Lit> = lits.iter().map(|l| l ^ 1).chain([out]).collect();
        self.sat.add(&clause);
        self.ands.extend(pair.map(|p| (p, out)));
        out
    }

    fn both(&mut self, a: Lit, b: Lit) -> Lit {
        if a == YES {
            return b;
        }
        if b == YES {
            return a;
        }
        if a == NO || b == NO || a == b ^ 1 {
            return NO;
        }
        if a == b {
            return a;
        }
        let pair = if a < b { (a, b) } else { (b, a) };
        if let Some(&out) = self.ands.get(&pair) {
            return out;
        }
        let out = self.sat.var();
        self.sat.add_bin(out ^ 1, pair.0);
        self.sat.add_bin(out ^ 1, pair.1);
        self.sat.add_3(pair.0 ^ 1, pair.1 ^ 1, out);
        self.ands.insert(pair, out);
        out
    }

    fn either(&mut self, a: Lit, b: Lit) -> Lit {
        self.both(a ^ 1, b ^ 1) ^ 1
    }

    fn differ(&mut self, a: Lit, b: Lit) -> Lit {
        let sign = (a ^ b) & 1;
        let (a, b) = ((a & !1).min(b & !1), (a & !1).max(b & !1));
        if a == b {
            return NO ^ sign;
        }
        if a == YES {
            return b ^ 1 ^ sign;
        }
        if let Some(out) = self.xors.get(&(a, b)) {
            return out ^ sign;
        }
        let out = self.sat.var();
        for (x, y) in [(a, b), (a ^ 1, b ^ 1)] {
            self.sat.add_3(out ^ 1, x, y);
            self.sat.add_3(out, x, y ^ 1);
        }
        self.xors.insert((a, b), out);
        out ^ sign
    }

    fn choice(&mut self, c: Lit, a: Lit, b: Lit) -> Lit {
        match (a, b) {
            _ if c == YES || a == b => a,
            _ if c == NO => b,
            _ if a == b ^ 1 => self.differ(c, b),
            (YES, _) => self.either(c, b),
            (NO, _) => self.both(c ^ 1, b),
            (_, YES) => self.either(c ^ 1, a),
            (_, NO) => self.both(c, a),
            _ => {
                let out = self.sat.var();
                for (c, x) in [(c, a), (c ^ 1, b)] {
                    self.sat.add_3(c ^ 1, x ^ 1, out);
                    self.sat.add_3(c ^ 1, x, out ^ 1);
                }
                // These follow, but only once `c` is known.
                self.sat.add_3(a ^ 1, b ^ 1, out);
                self.sat.add_3(a, b, out ^ 1);
                out
            }
        }
    }

    /// What at least two of three say.
    fn most(&mut self, a: Lit, b: Lit, c: Lit) -> Lit {
        let mut all = [a, b, c];
        all.sort_unstable();
        let [x, y, z] = all;
        match x {
            YES => return self.either(y, z),
            NO => return self.both(y, z),
            _ if x == y || y == z => return y,
            _ if x ^ 1 == y => return z,
            _ if y ^ 1 == z => return x,
            _ => {}
        }
        let out = self.sat.var();
        for (p, q) in [(x, y), (x, z), (y, z)] {
            self.sat.add_3(p ^ 1, q ^ 1, out);
            self.sat.add_3(p, q, out ^ 1);
        }
        out
    }

    fn same(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        let each = a.iter().zip(b).map(|(a, b)| self.differ(*a, *b) ^ 1).collect();
        self.all(each)
    }

    /// Whether `a` is below `b`: the higher bits decide, and where they agree the lower ones.
    fn less(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        a.iter().zip(b).fold(NO, |lower, (a, b)| self.most(a ^ 1, *b, lower))
    }

    fn sum(&mut self, a: &[Lit], b: &[Lit], mut carry: Lit) -> Vec<Lit> {
        let mut out = Vec::with_capacity(a.len());
        for (k, (&a, &b)) in a.iter().zip(b).enumerate() {
            let half = self.differ(a, b);
            out.push(self.differ(half, carry));
            if k + 1 < out.capacity() {
                carry = self.most(a, b, carry);
            }
        }
        out
    }

    fn product(&mut self, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        let open = |all: &[Lit]| all.iter().filter(|l| **l != NO).count();
        let (a, b) = if open(a) <= open(b) { (a, b) } else { (b, a) };
        let mut out = vec![NO; a.len()];
        for (k, &by) in a.iter().enumerate().filter(|(_, l)| **l != NO) {
            let part: Vec<Lit> = b[..b.len() - k].iter().map(|l| self.both(by, *l)).collect();
            let high = self.sum(&out[k..], &part, NO);
            out[k..].copy_from_slice(&high);
        }
        out
    }

    /// The quotient and the remainder, by long division. A division by zero comes out as SMT-LIB
    /// defines it: all ones, and `a`.
    fn divide(&mut self, a: &[Lit], b: &[Lit]) -> (Vec<Lit>, Vec<Lit>) {
        let wide: Vec<Lit> = b.iter().copied().chain([NO]).collect();
        let minus: Vec<Lit> = wide.iter().map(|l| l ^ 1).collect();
        let mut left = vec![NO; wide.len()];
        let mut out = vec![NO; a.len()];
        for k in (0..a.len()).rev() {
            left.rotate_right(1);
            left[0] = a[k];
            let below = self.less(&left, &wide);
            let rest = self.sum(&left, &minus, YES);
            left = left.iter().zip(&rest).map(|(l, r)| self.choice(below, *l, *r)).collect();
            out[k] = below ^ 1;
        }
        left.pop();
        (out, left)
    }

    /// Shifts `a` by unsigned `b`. Constant shift bits wire directly with zero gates; variable
    /// bits build a barrel shifter with an overflow check when `b >= w`.
    fn shift(&mut self, a: &[Lit], b: &[Lit], left: bool, arith: bool) -> Vec<Lit> {
        let w = a.len();
        let fill = if arith { a[w - 1] } else { NO };
        let mut high = Vec::new();
        for (k, &bit) in b.iter().enumerate() {
            if k >= 31 || (1usize << k) >= w {
                if bit == YES {
                    return vec![fill; w];
                }
                if bit != NO {
                    high.push(bit ^ 1);
                }
            }
        }
        let mut cur = a.to_vec();
        for (k, &bit) in b.iter().enumerate() {
            if k >= 31 || (1usize << k) >= w {
                break;
            }
            if bit == NO {
                continue;
            }
            let step = 1usize << k;
            let mut next = Vec::with_capacity(w);
            for i in 0..w {
                let shifted = if left {
                    if i >= step { cur[i - step] } else { NO }
                } else if i + step < w {
                    cur[i + step]
                } else {
                    fill
                };
                next.push(self.choice(bit, shifted, cur[i]));
            }
            cur = next;
        }
        if !high.is_empty() {
            let over = self.all(high) ^ 1;
            cur = cur.into_iter().map(|c| self.choice(over, fill, c)).collect();
        }
        cur
    }
}

fn upper_zero_mask(max_val: u128, width: u32) -> u128 {
    let used = 128 - max_val.leading_zeros();
    let low = if used >= 128 { u128::MAX } else { (1u128 << used) - 1 };
    let wmask = if width >= 128 { u128::MAX } else { (1u128 << width) - 1 };
    (!low) & wmask
}
