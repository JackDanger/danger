//! Finds an assignment that satisfies clauses, or shows that there is none, by learning from conflicts.

/// Twice a variable, and one more where it is negated.
pub type Lit = u32;

const NONE: u32 = u32::MAX;
/// How many conflicts the shortest run between restarts lasts.
const PAUSE: u64 = 100;
/// How many learned clauses to keep before the first are forgotten, and how many more each time.
const ROOM: usize = 2000;
const MORE: usize = 500;

#[derive(Clone, Copy)]
struct Watch {
    clause: u32,
    /// Another literal of the clause. While it is true the clause need not be read.
    other: Lit,
}

/// The most literals that a solver keeps the memory for. Most questions have fewer than a third of it.
const KEPT: usize = 1 << 20;

#[derive(Default)]
pub struct Sat {
    /// Each clause: its length, how many levels it spans, and its literals. The first two are watched.
    clauses: Vec<u32>,
    /// Original clauses as added, length-prefixed, for independent RUP verification of UNSAT.
    orig: Vec<u32>,
    /// Learned clauses in derivation order, length-prefixed, for independent RUP verification.
    proof: Vec<u32>,
    learned: Vec<u32>,
    watches: Vec<Vec<Watch>>,
    /// Dedicated watches for binary clauses: never move, never forgotten, no clause-array lookup.
    bin_watches: Vec<Vec<Watch>>,
    /// Of each literal: 1 if true, -1 if false, 0 if open.
    value: Vec<i8>,
    /// Of each variable: what it was last, when it was set, and the clause that set it.
    phase: Vec<bool>,
    level: Vec<u32>,
    reason: Vec<u32>,
    trail: Vec<Lit>,
    limits: Vec<usize>,
    head: usize,
    activity: Vec<f64>,
    bump: f64,
    /// The open variables, the most active first, and where each stands.
    heap: Vec<u32>,
    place: Vec<u32>,
    seen: Vec<bool>,
    /// Whether the clauses contradict each other whatever is assumed.
    broken: bool,
    /// The clause that is being added.
    adding: Vec<Lit>,
    rup: Rup,
    /// How much it did, which depends on nothing but the clauses and the order of the questions.
    pub work: u64,
}

#[inline]
fn set_lit(value: &mut [i8], level: &mut [u32], reason: &mut [u32], trail: &mut Vec<Lit>, depth: u32, l: Lit, cl: u32) {
    let v = (l >> 1) as usize;
    value[l as usize] = 1;
    value[(l ^ 1) as usize] = -1;
    level[v] = depth;
    reason[v] = cl;
    trail.push(l);
}

impl Sat {
    pub fn new() -> Self {
        Sat { bump: 1.0, ..Sat::default() }
    }

    /// This one for the next question to use the memory of, or an empty one after a long question: few are,
    /// and each thread would keep the memory of its longest.
    pub fn kept(self) -> Self {
        if self.orig.capacity().max(self.proof.capacity()) > KEPT { Sat::new() } else { self }
    }

    /// One that knows nothing, in the memory of this one. Making the lists anew took longer than most searches.
    pub fn anew(mut self) -> Self {
        let used = 2 * self.vars();
        self.watches[..used].iter_mut().chain(&mut self.bin_watches[..used]).for_each(Vec::clear);
        for all in [&mut self.clauses, &mut self.orig, &mut self.proof, &mut self.learned, &mut self.level, &mut self.reason, &mut self.trail, &mut self.heap, &mut self.place] {
            all.clear();
        }
        self.value.clear();
        self.phase.clear();
        self.limits.clear();
        self.activity.clear();
        self.seen.clear();
        (self.head, self.bump, self.broken, self.work) = (0, 1.0, false, 0);
        self
    }

    pub fn vars(&self) -> usize {
        self.level.len()
    }

    pub fn orig(&self) -> &[u32] {
        &self.orig
    }

    pub fn proof(&self) -> &[u32] {
        &self.proof
    }

    pub fn is_true(&self, l: Lit) -> bool {
        self.value[l as usize] == 1
    }

    /// A new variable, as the literal that says it is true.
    pub fn var(&mut self) -> Lit {
        let v = self.level.len() as u32;
        self.level.push(0);
        self.reason.push(NONE);
        self.phase.push(false);
        self.activity.push(0.0);
        self.seen.push(false);
        self.value.extend([0, 0]);
        // Those of an earlier question are empty by now.
        if self.watches.len() < self.value.len() {
            self.watches.extend([Vec::new(), Vec::new()]);
            self.bin_watches.extend([Vec::new(), Vec::new()]);
        }
        self.place.push(NONE);
        self.insert(v);
        2 * v
    }

    /// How many literals the clauses that were added have, with a length for each.
    pub fn literals(&self) -> usize {
        self.orig.len()
    }

    pub fn add(&mut self, lits: &[Lit]) {
        if !self.limits.is_empty() {
            self.back(0);
        }
        let mut adding = std::mem::take(&mut self.adding);
        adding.clear();
        self.added(lits, &mut adding);
        self.adding = adding;
    }

    #[inline]
    pub fn add_bin(&mut self, a: Lit, b: Lit) {
        self.add_small(&[a, b]);
    }

    #[inline]
    pub fn add_3(&mut self, a: Lit, b: Lit, c: Lit) {
        self.add_small(&[a, b, c]);
    }

    fn add_small(&mut self, lits: &[Lit]) {
        if !self.limits.is_empty() {
            self.back(0);
        }
        let mut uniq = [0u32; 3];
        let mut n = 0;
        for &l in lits {
            let mut seen = false;
            for &u in &uniq[..n] {
                if u == (l ^ 1) {
                    return;
                }
                if u == l {
                    seen = true;
                    break;
                }
            }
            if !seen {
                uniq[n] = l;
                n += 1;
            }
        }
        self.orig.push(n as u32);
        self.orig.extend_from_slice(&uniq[..n]);
        let mut open = [0u32; 3];
        let mut m = 0;
        for &l in &uniq[..n] {
            match self.value[l as usize] {
                1 => return,
                0 => {
                    open[m] = l;
                    m += 1;
                }
                _ => {}
            }
        }
        match m {
            0 => self.broken = true,
            1 => self.set(open[0], NONE),
            _ => {
                self.store(&open[..m], 0);
            }
        }
    }

    fn added(&mut self, lits: &[Lit], raw: &mut Vec<Lit>) {
        for &l in lits {
            if raw.contains(&(l ^ 1)) {
                return;
            }
            if !raw.contains(&l) {
                raw.push(l);
            }
        }
        self.orig.push(raw.len() as u32);
        self.orig.extend_from_slice(raw);
        if raw.iter().any(|l| self.value[*l as usize] == 1) {
            return;
        }
        raw.retain(|l| self.value[*l as usize] == 0);
        match raw[..] {
            [] => self.broken = true,
            [l] => self.set(l, NONE),
            _ => {
                self.store(raw, 0);
            }
        }
    }

    fn store(&mut self, clause: &[Lit], levels: u32) -> u32 {
        let at = self.clauses.len() as u32;
        self.clauses.extend([clause.len() as u32, levels]);
        self.clauses.extend_from_slice(clause);
        if clause.len() == 2 {
            self.bin_watches[clause[0] as usize].push(Watch { clause: at, other: clause[1] });
            self.bin_watches[clause[1] as usize].push(Watch { clause: at, other: clause[0] });
        } else {
            self.watches[clause[0] as usize].push(Watch { clause: at, other: clause[1] });
            self.watches[clause[1] as usize].push(Watch { clause: at, other: clause[0] });
        }
        at
    }

    fn lits(&self, clause: u32) -> std::ops::Range<usize> {
        let at = clause as usize;
        at + 2..at + 2 + self.clauses[at] as usize
    }

    /// Whether `assumed` can all hold. None once that takes more than `most` work.
    pub fn solve(&mut self, assumed: &[Lit], most: u64) -> Option<Result<(), Vec<Lit>>> {
        self.back(0);
        if self.broken {
            return Some(Err(Vec::new()));
        }
        let end = self.work.saturating_add(most);
        let (mut turn, mut since, mut room) = (0, 0, ROOM + self.learned.len());
        loop {
            let conflict = self.propagate();
            if conflict != NONE {
                if self.limits.is_empty() {
                    self.broken = true;
                    return Some(Err(Vec::new()));
                }
                since += 1;
                let (clause, back, levels) = self.learn(conflict);
                self.proof.push(clause.len() as u32);
                self.proof.extend_from_slice(&clause);
                self.back(back);
                if clause.len() == 1 {
                    self.set(clause[0], NONE);
                } else {
                    let at = self.store(&clause, levels);
                    self.learned.push(at);
                    self.set(clause[0], at);
                }
                self.bump /= 0.95;
                continue;
            }
            if self.work > end {
                return None;
            }
            if since >= PAUSE * luby(turn) {
                (turn, since) = (turn + 1, 0);
                self.back(0);
                if self.learned.len() > room {
                    self.forget();
                    room += MORE;
                }
                continue;
            }
            let mut next = None;
            while let Some(&a) = assumed.get(self.limits.len()).filter(|_| next.is_none()) {
                match self.value[a as usize] {
                    1 => self.limits.push(self.trail.len()),
                    -1 => return Some(Err(self.blamed(a))),
                    _ => next = Some(a),
                }
            }
            while next.is_none() {
                let Some(v) = self.pop() else { return Some(Ok(())) };
                if self.value[2 * v as usize] == 0 {
                    next = Some(2 * v + u32::from(!self.phase[v as usize]));
                }
            }
            self.limits.push(self.trail.len());
            next.into_iter().for_each(|l| self.set(l, NONE));
        }
    }

    /// Those of the assumptions that rule out `last`, and `last` itself.
    fn blamed(&mut self, last: Lit) -> Vec<Lit> {
        let mut out = vec![last];
        self.seen[(last >> 1) as usize] = true;
        for k in (0..self.trail.len()).rev() {
            let l = self.trail[k];
            let v = (l >> 1) as usize;
            if !std::mem::take(&mut self.seen[v]) || self.level[v] == 0 {
                continue;
            }
            if self.reason[v] == NONE {
                out.push(l);
                continue;
            }
            for i in self.lits(self.reason[v]) {
                let u = (self.clauses[i] >> 1) as usize;
                self.seen[u] |= u != v && self.level[u] > 0;
            }
        }
        self.seen[(last >> 1) as usize] = false;
        out
    }

    fn set(&mut self, l: Lit, reason: u32) {
        let depth = self.limits.len() as u32;
        set_lit(&mut self.value, &mut self.level, &mut self.reason, &mut self.trail, depth, l, reason);
    }

    fn back(&mut self, level: usize) {
        let Some(&to) = self.limits.get(level) else { return };
        for l in self.trail.split_off(to) {
            self.value[l as usize] = 0;
            self.value[(l ^ 1) as usize] = 0;
            self.phase[(l >> 1) as usize] = l & 1 == 0;
            self.insert(l >> 1);
        }
        self.limits.truncate(level);
        self.head = to;
    }

    /// Sets what follows from what is set. Returns a clause that it makes false, if there is one.
    fn propagate(&mut self) -> u32 {
        let mut conflict = NONE;
        let Sat { clauses, watches, bin_watches, value, level, reason, trail, limits, head, work, .. } = self;
        let depth = limits.len() as u32;
        while conflict == NONE && *head < trail.len() {
            let gone = trail[*head] ^ 1;
            *head += 1;
            *work += 1;
            for watch in &bin_watches[gone as usize] {
                match value[watch.other as usize] {
                    1 => {}
                    -1 => {
                        conflict = watch.clause;
                        break;
                    }
                    _ => set_lit(value, level, reason, trail, depth, watch.other, watch.clause),
                }
            }
            if conflict != NONE || watches[gone as usize].is_empty() {
                continue;
            }
            let mut all = std::mem::take(&mut watches[gone as usize]);
            let len = all.len();
            let (mut from, mut to) = (0, 0);
            'next: while from < len {
                let watch = all[from];
                from += 1;
                if value[watch.other as usize] == 1 {
                    all[to] = watch;
                    to += 1;
                    continue;
                }
                *work += 1;
                let at = watch.clause as usize;
                let cl_len = clauses[at] as usize;
                let cl = &mut clauses[at + 2..at + 2 + cl_len];
                if cl[0] == gone {
                    cl[0] = cl[1];
                    cl[1] = gone;
                }
                let first = cl[0];
                let kept = Watch { clause: watch.clause, other: first };
                if value[first as usize] == 1 {
                    all[to] = kept;
                    to += 1;
                    continue;
                }
                if cl_len == 3 {
                    let third = cl[2];
                    if value[third as usize] != -1 {
                        cl[1] = third;
                        cl[2] = gone;
                        watches[third as usize].push(kept);
                        continue 'next;
                    }
                } else {
                    for k in 2..cl_len {
                        let l = cl[k];
                        if value[l as usize] != -1 {
                            cl[1] = l;
                            cl[k] = gone;
                            watches[l as usize].push(kept);
                            continue 'next;
                        }
                    }
                }
                all[to] = kept;
                to += 1;
                if value[first as usize] == -1 {
                    conflict = watch.clause;
                    if from < len {
                        all.copy_within(from..len, to);
                        to += len - from;
                    }
                    break;
                }
                set_lit(value, level, reason, trail, depth, first, watch.clause);
            }
            all.truncate(to);
            watches[gone as usize] = all;
        }
        conflict
    }

    /// A clause that follows and that `conflict` shows to be missing, the level at which it sets its
    /// first literal, and how many levels it spans.
    fn learn(&mut self, mut conflict: u32) -> (Vec<Lit>, usize, u32) {
        let now = self.limits.len() as u32;
        let mut out = vec![0];
        let mut touched: Vec<usize> = Vec::new();
        let (mut open, mut at) = (0, self.trail.len());
        loop {
            let lits = self.lits(conflict);
            self.work += lits.len() as u64;
            for k in lits {
                let q = self.clauses[k];
                let v = (q >> 1) as usize;
                // What the clause itself set was seen already.
                if self.seen[v] || self.level[v] == 0 {
                    continue;
                }
                self.seen[v] = true;
                touched.push(v);
                self.touch(v as u32);
                if self.level[v] == now {
                    open += 1;
                } else {
                    out.push(q);
                }
            }
            loop {
                at -= 1;
                let v = (self.trail[at] >> 1) as usize;
                if self.seen[v] && self.level[v] == now {
                    break;
                }
            }
            open -= 1;
            if open == 0 {
                break;
            }
            conflict = self.reason[(self.trail[at] >> 1) as usize];
        }
        out[0] = self.trail[at] ^ 1;
        // Recursive conflict-clause minimization: drop any literal whose entire antecedent chain
        // terminates at level 0 or at literals already in `out`.
        let mut level_mask = 0u64;
        for &q in &out[1..] {
            level_mask |= 1u64 << (self.level[(q >> 1) as usize] & 63);
        }
        let mut kept: Vec<Lit> = Vec::with_capacity(out.len() - 1);
        let mut stack: Vec<usize> = Vec::new();
        let mut added: Vec<usize> = Vec::new();
        for &q in &out[1..] {
            let root = (q >> 1) as usize;
            if self.reason[root] == NONE {
                kept.push(q);
                continue;
            }
            stack.clear();
            added.clear();
            stack.push(root);
            let mut redundant = true;
            while let Some(v) = stack.pop() {
                let r = self.reason[v];
                let lits = self.lits(r);
                for k in lits {
                    let u = (self.clauses[k] >> 1) as usize;
                    if u == v || self.level[u] == 0 || self.seen[u] {
                        continue;
                    }
                    if self.reason[u] == NONE || (level_mask & (1u64 << (self.level[u] & 63))) == 0 {
                        redundant = false;
                        break;
                    }
                    self.seen[u] = true;
                    added.push(u);
                    stack.push(u);
                }
                if !redundant {
                    break;
                }
            }
            if redundant {
                touched.extend_from_slice(&added);
            } else {
                for u in added.drain(..) {
                    self.seen[u] = false;
                }
                kept.push(q);
            }
        }
        out.truncate(1);
        out.append(&mut kept);
        touched.into_iter().for_each(|v| self.seen[v] = false);
        let level = |q: &Lit| self.level[(q >> 1) as usize];
        let mut back = 0;
        if let Some(k) = (1..out.len()).max_by_key(|k| level(&out[*k])) {
            back = level(&out[k]) as usize;
            out.swap(1, k);
        }
        let mut levels: Vec<u32> = out.iter().map(level).collect();
        levels.sort_unstable();
        levels.dedup();
        (out, back, levels.len() as u32)
    }

    /// Forgets half of the learned clauses, those that span the most levels first. Only at level 0,
    /// where no clause is needed as a reason.
    fn forget(&mut self) {
        let mut gone: Vec<u32> = self.learned.iter().copied().filter(|c| self.clauses[*c as usize + 1] > 2).collect();
        gone.sort_by_key(|c| std::cmp::Reverse((self.clauses[*c as usize + 1], self.clauses[*c as usize], *c)));
        gone.truncate(gone.len() / 2);
        for c in gone {
            self.clauses[c as usize] = 0;
        }
        let clauses = &self.clauses;
        self.watches.iter_mut().for_each(|all| all.retain(|w| clauses[w.clause as usize] != 0));
        self.learned.retain(|c| clauses[*c as usize] != 0);
    }

    fn touch(&mut self, v: u32) {
        self.activity[v as usize] += self.bump;
        if self.activity[v as usize] > 1e100 {
            self.activity.iter_mut().for_each(|a| *a *= 1e-100);
            self.bump *= 1e-100;
        }
        if self.place[v as usize] != NONE {
            self.up(self.place[v as usize] as usize);
        }
    }

    fn insert(&mut self, v: u32) {
        if self.place[v as usize] == NONE {
            self.heap.push(v);
            self.up(self.heap.len() - 1);
        }
    }

    fn pop(&mut self) -> Option<u32> {
        let last = self.heap.pop()?;
        let Some(&top) = self.heap.first() else {
            self.place[last as usize] = NONE;
            return Some(last);
        };
        self.place[top as usize] = NONE;
        self.heap[0] = last;
        self.down(0);
        Some(top)
    }

    fn put(&mut self, at: usize, v: u32) {
        self.heap[at] = v;
        self.place[v as usize] = at as u32;
    }

    fn up(&mut self, mut at: usize) {
        let v = self.heap[at];
        while at > 0 {
            let above = self.heap[(at - 1) / 2];
            if self.activity[v as usize] <= self.activity[above as usize] {
                break;
            }
            self.put(at, above);
            at = (at - 1) / 2;
        }
        self.put(at, v);
    }

    fn down(&mut self, mut at: usize) {
        let v = self.heap[at];
        let activity = |s: &Self, k: usize| s.heap.get(k).map(|v| s.activity[*v as usize]);
        while let Some(left) = activity(self, 2 * at + 1) {
            let right = activity(self, 2 * at + 2).is_some_and(|r| r > left);
            let below = 2 * at + 1 + usize::from(right);
            let next = self.heap[below];
            if self.activity[next as usize] <= self.activity[v as usize] {
                break;
            }
            self.put(at, next);
            at = below;
        }
        self.put(at, v);
    }

    /// Independently checks that the original clauses imply a contradiction via Reverse Unit
    /// Propagation (RUP) over the recorded learned clauses.
    pub fn verify_unsat(&mut self) -> bool {
        let vars = self.vars();
        verify_rup(&mut self.rup, vars, &self.orig, &self.proof)
    }
}

#[derive(Clone, Copy)]
struct RupWatch {
    clause: u32,
    other: Lit,
}

/// A checker that shares nothing with the search but the clauses.
#[derive(Default)]
struct Rup {
    clauses: Vec<u32>,
    watches: Vec<Vec<RupWatch>>,
    bin_watches: Vec<Vec<RupWatch>>,
    used: usize,
    val: Vec<i8>,
    trail: Vec<Lit>,
    head: usize,
    open: Vec<Lit>,
}
impl Rup {
    fn set(&mut self, l: Lit) -> bool {
        match self.val[l as usize] {
            1 => true,
            -1 => false,
            _ => {
                self.val[l as usize] = 1;
                self.val[(l ^ 1) as usize] = -1;
                self.trail.push(l);
                true
            }
        }
    }
    fn undo(&mut self, mark: usize) {
        for l in self.trail.split_off(mark) {
            self.val[l as usize] = 0;
            self.val[(l ^ 1) as usize] = 0;
        }
        self.head = mark;
    }
    fn propagate(&mut self) -> bool {
        let Rup { clauses, watches, bin_watches, val, trail, head, .. } = self;
        while *head < trail.len() {
            let gone = trail[*head] ^ 1;
            *head += 1;
            for watch in &bin_watches[gone as usize] {
                match val[watch.other as usize] {
                    1 => {}
                    -1 => return false,
                    _ => {
                        val[watch.other as usize] = 1;
                        val[(watch.other ^ 1) as usize] = -1;
                        trail.push(watch.other);
                    }
                }
            }
            if watches[gone as usize].is_empty() {
                continue;
            }
            let mut all = std::mem::take(&mut watches[gone as usize]);
            let len = all.len();
            let (mut from, mut to, mut conflict) = (0, 0, false);
            'next: while from < len {
                let watch = all[from];
                from += 1;
                if val[watch.other as usize] == 1 {
                    all[to] = watch;
                    to += 1;
                    continue;
                }
                let at = watch.clause as usize;
                let cl_len = clauses[at] as usize;
                let cl = &mut clauses[at + 1..at + 1 + cl_len];
                if cl[0] == gone {
                    cl[0] = cl[1];
                    cl[1] = gone;
                }
                let first = cl[0];
                let kept = RupWatch { clause: watch.clause, other: first };
                if val[first as usize] == 1 {
                    all[to] = kept;
                    to += 1;
                    continue;
                }
                if cl_len == 3 {
                    let third = cl[2];
                    if val[third as usize] != -1 {
                        cl[1] = third;
                        cl[2] = gone;
                        watches[third as usize].push(kept);
                        continue 'next;
                    }
                } else {
                    for k in 2..cl_len {
                        let l = cl[k];
                        if val[l as usize] != -1 {
                            cl[1] = l;
                            cl[k] = gone;
                            watches[l as usize].push(kept);
                            continue 'next;
                        }
                    }
                }
                all[to] = kept;
                to += 1;
                if val[first as usize] == -1 {
                    conflict = true;
                    if from < len {
                        all.copy_within(from..len, to);
                        to += len - from;
                    }
                    break;
                }
                val[first as usize] = 1;
                val[(first ^ 1) as usize] = -1;
                trail.push(first);
            }
            all.truncate(to);
            watches[gone as usize] = all;
            if conflict {
                return false;
            }
        }
        true
    }
    /// Adds a clause already known to hold at level 0. Returns false on level-0 conflict.
    fn add_verified(&mut self, lits: &[Lit]) -> bool {
        let mut open = std::mem::take(&mut self.open);
        open.clear();
        let sound = self.watched(lits, &mut open);
        self.open = open;
        sound
    }

    fn watched(&mut self, lits: &[Lit], open: &mut Vec<Lit>) -> bool {
        for &l in lits {
            if self.val[l as usize] == 1 {
                return true;
            }
            if self.val[l as usize] == 0 && !open.contains(&l) {
                open.push(l);
            }
        }
        match open[..] {
            [] => false,
            [l] => self.set(l) && self.propagate(),
            [a, b] => {
                let at = self.clauses.len() as u32;
                self.clauses.push(2);
                self.clauses.extend_from_slice(&[a, b]);
                self.bin_watches[a as usize].push(RupWatch { clause: at, other: b });
                self.bin_watches[b as usize].push(RupWatch { clause: at, other: a });
                true
            }
            _ => {
                let at = self.clauses.len() as u32;
                self.clauses.push(open.len() as u32);
                self.clauses.extend_from_slice(open);
                self.watches[open[0] as usize].push(RupWatch { clause: at, other: open[1] });
                self.watches[open[1] as usize].push(RupWatch { clause: at, other: open[0] });
                true
            }
        }
    }
}

/// Validates a length-prefixed clause stream and ensures every literal is in `0..2*vars`.
fn check_clause_stream(vars: usize, stream: &[u32], what: &str, strict_clause: bool) -> Result<(), String> {
    let limit = u32::try_from(vars.checked_mul(2).ok_or_else(|| format!("{what}: variable count overflow"))?)
        .map_err(|_| format!("{what}: literal bound overflow"))?;
    let mut i = 0;
    let mut step = 0usize;
    while i < stream.len() {
        let len = stream[i] as usize;
        let end = i.checked_add(1).and_then(|s| s.checked_add(len)).ok_or_else(|| format!("{what}: truncated clause at step {step}"))?;
        if end > stream.len() {
            return Err(format!("{what}: truncated clause at step {step}"));
        }
        let lits = &stream[i + 1..end];
        for (idx, &l) in lits.iter().enumerate() {
            if l >= limit {
                return Err(format!("{what}: literal {l} out of range for {vars} vars at step {step}"));
            }
            if strict_clause {
                for &prev in &lits[..idx] {
                    if prev == l {
                        return Err(format!("{what}: duplicate literal {l} at step {step}"));
                    }
                    if prev == (l ^ 1) {
                        return Err(format!("{what}: complementary literals at step {step}"));
                    }
                }
            }
        }
        i = end;
        step += 1;
    }
    Ok(())
}

/// Strictly checks that `proof` derives a contradiction from `orig` over `vars` variables
/// using Reverse Unit Propagation (RUP) alone, rejecting malformed streams, out-of-range
/// literals, invalid steps, duplicate/complementary proof literals, and trailing clauses.
pub fn verify_rup_strict(vars: usize, orig: &[u32], proof: &[u32]) -> Result<(), String> {
    if vars == 0 {
        return Err("RUP proof has zero variables".into());
    }
    check_clause_stream(vars, orig, "orig", false)?;
    check_clause_stream(vars, proof, "proof", true)?;
    let mut rup = Rup::default();
    let need = 2 * vars;
    rup.val.resize(need, 0);
    rup.watches.resize_with(need, Vec::new);
    rup.bin_watches.resize_with(need, Vec::new);
    rup.used = need;
    let mut i = 0;
    while i < orig.len() {
        let len = orig[i] as usize;
        let lits = &orig[i + 1..i + 1 + len];
        i += 1 + len;
        if !rup.add_verified(lits) {
            return if proof.is_empty() {
                Ok(())
            } else {
                Err("extra proof clauses after contradiction".into())
            };
        }
    }
    let mut j = 0;
    let mut step = 0usize;
    while j < proof.len() {
        let len = proof[j] as usize;
        let lits = &proof[j + 1..j + 1 + len];
        j += 1 + len;
        let mark = rup.trail.len();
        let mut ok = true;
        for &l in lits {
            if !rup.set(l ^ 1) {
                ok = false;
                break;
            }
        }
        if ok {
            ok = rup.propagate();
        }
        rup.undo(mark);
        if ok {
            return Err(format!("RUP check failed at proof step {step}"));
        }
        if !rup.add_verified(lits) {
            return if j == proof.len() {
                Ok(())
            } else {
                Err("extra proof clauses after contradiction".into())
            };
        }
        step += 1;
    }
    Err("RUP proof did not derive a contradiction".into())
}

/// Whether `orig` and `proof` give the empty clause by unit propagation alone.
fn verify_rup(rup: &mut Rup, vars: usize, orig: &[u32], proof: &[u32]) -> bool {
    rup.clauses.clear();
    rup.trail.clear();
    rup.head = 0;
    rup.val.clear();
    let need = 2 * vars;
    rup.val.resize(need, 0);
    let old = rup.used.min(rup.watches.len());
    rup.watches[..old].iter_mut().chain(&mut rup.bin_watches[..old]).for_each(Vec::clear);
    rup.watches.resize_with(rup.watches.len().max(need), Vec::new);
    rup.bin_watches.resize_with(rup.bin_watches.len().max(need), Vec::new);
    rup.used = need;
    let mut i = 0;
    while i < orig.len() {
        let len = orig[i] as usize;
        let lits = &orig[i + 1..i + 1 + len];
        i += 1 + len;
        if !rup.add_verified(lits) {
            return true;
        }
    }
    let mut j = 0;
    while j < proof.len() {
        let len = proof[j] as usize;
        let lits = &proof[j + 1..j + 1 + len];
        j += 1 + len;
        if lits.iter().any(|&l| rup.val[l as usize] == 1) {
            continue;
        }
        let mark = rup.trail.len();
        let mut ok = true;
        for &l in lits {
            if !rup.set(l ^ 1) {
                ok = false;
                break;
            }
        }
        if ok {
            ok = rup.propagate();
        }
        rup.undo(mark);
        if ok {
            // Negating `lits` did not derive a conflict: not a valid RUP step.
            return false;
        }
        if !rup.add_verified(lits) {
            return true;
        }
    }
    false
}

/// 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, …
fn luby(turn: u64) -> u64 {
    let mut n = turn + 1;
    loop {
        let whole = (n + 1).next_power_of_two();
        if whole == n + 1 {
            return whole / 2;
        }
        n -= whole / 2 - 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restarts_follow_the_known_sequence() {
        let all: Vec<u64> = (0..15).map(luby).collect();
        assert_eq!(all, [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8]);
    }

    #[test]
    fn every_answer_about_random_clauses_is_right() {
        let mut seed = 7u64;
        let mut draw = |n: u64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % n
        };
        let (mut yes, mut no) = (0, 0);
        // What one question leaves behind may not change the next.
        let mut sat = Sat::new();
        for round in 0..1500 {
            let vars = 4 + round % 8;
            let clauses: Vec<Vec<Lit>> = (0..vars * 4).map(|_| (0..1 + draw(3)).map(|_| draw(2 * vars) as Lit).collect()).collect();
            sat = sat.anew();
            for _ in 0..vars {
                sat.var();
            }
            clauses.iter().filter(|c| c.len() > 1).for_each(|c| sat.add(c));
            for _ in 0..3 {
                let assumed: Vec<Lit> = (0..draw(4)).map(|_| draw(2 * vars) as Lit).collect();
                let holds = |all: u64, l: Lit| (all >> (l >> 1)) & 1 != u64::from(l & 1);
                let fits = |some: &[Lit]| (0..1u64 << vars).any(|all| some.iter().all(|l| holds(all, *l)) && clauses.iter().filter(|c| c.len() > 1).all(|c| c.iter().any(|l| holds(all, *l))));
                match sat.solve(&assumed, u64::MAX).unwrap() {
                    Ok(()) => {
                        yes += 1;
                        assert!(assumed.iter().all(|l| sat.is_true(*l)));
                        assert!(clauses.iter().filter(|c| c.len() > 1).all(|c| c.iter().any(|l| sat.is_true(*l))));
                    }
                    Err(blamed) => {
                        no += 1;
                        assert!(blamed.iter().all(|l| assumed.contains(l)) && !fits(&blamed), "{clauses:?} {assumed:?} {blamed:?}");
                    }
                }
            }
        }
        assert!(yes > 500 && no > 500, "{yes} {no}");
    }

    #[test]
    fn unsat_proofs_are_verified_by_rup_and_tampered_ones_rejected() {
        let mut seed = 42u64;
        let mut draw = |n: u64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % n
        };
        let mut verified = 0;
        let mut sat = Sat::new();
        for round in 0..400 {
            let vars = 5 + round % 6;
            sat = sat.anew();
            for _ in 0..vars {
                sat.var();
            }
            for _ in 0..vars * 5 {
                let c: Vec<Lit> = (0..1 + draw(3)).map(|_| draw(2 * vars) as Lit).collect();
                sat.add(&c);
            }
            if let Some(Err(_)) = sat.solve(&[], u64::MAX) {
                assert!(sat.verify_unsat(), "valid UNSAT failed RUP verification");
                verified += 1;
            }
        }
        assert!(verified > 100, "expected many UNSAT instances, got {verified}");

        // A satisfiable formula with a fabricated proof clause must be rejected.
        let mut sat = Sat::new();
        let a = sat.var();
        let b = sat.var();
        sat.add(&[a, b]);
        sat.proof = vec![1, a ^ 1, 1, b ^ 1];
        assert!(!sat.verify_unsat());
    }

    #[test]
    fn verify_rup_strict_validates_framing_bounds_and_completeness() {
        let mut sat = Sat::new();
        let a = sat.var();
        let b = sat.var();
        let c = sat.var();
        sat.add(&[a, b]);
        sat.add(&[a ^ 1, b]);
        sat.add(&[a, c]);
        sat.add(&[b ^ 1, c ^ 1]);
        sat.add(&[a ^ 1, c]);
        assert!(matches!(sat.solve(&[], u64::MAX), Some(Err(_))));
        verify_rup_strict(sat.vars(), sat.orig(), sat.proof()).unwrap();
        assert!(verify_rup_strict(0, sat.orig(), sat.proof()).is_err());
        assert!(verify_rup_strict(sat.vars(), &[2, 0], &[]).is_err());
        assert!(verify_rup_strict(sat.vars(), &[1, (sat.vars() * 2) as u32], &[]).is_err());
        assert!(verify_rup_strict(sat.vars(), sat.orig(), &[2, a]).is_err());
        assert!(verify_rup_strict(sat.vars(), sat.orig(), &[1, (sat.vars() * 2) as u32]).is_err());
        assert!(verify_rup_strict(sat.vars(), sat.orig(), &[2, a, a]).is_err());
        assert!(verify_rup_strict(sat.vars(), sat.orig(), &[2, a, a ^ 1]).is_err());
        let mut extra = sat.proof().to_vec();
        extra.extend([1, a]);
        assert!(verify_rup_strict(sat.vars(), sat.orig(), &extra).is_err());
        if !sat.proof().is_empty() {
            assert!(verify_rup_strict(sat.vars(), sat.orig(), &[]).is_err());
        }
        // Contradiction directly in orig rejects trailing proof clauses.
        let mut direct = Sat::new();
        let x = direct.var();
        direct.add(&[x]);
        direct.add(&[x ^ 1]);
        verify_rup_strict(direct.vars(), direct.orig(), &[]).unwrap();
        assert!(verify_rup_strict(direct.vars(), direct.orig(), &[1, x]).is_err());
        // SAT formula fails without contradiction.
        let mut ok_sat = Sat::new();
        let y = ok_sat.var();
        ok_sat.add(&[y]);
        assert!(verify_rup_strict(ok_sat.vars(), ok_sat.orig(), &[]).is_err());
    }

    #[test]
    fn add_bin_and_add_3_match_add_exactly() {
        let mut ref_sat = Sat::new();
        let mut fast_sat = Sat::new();
        let (mut rv, mut fv) = (Vec::new(), Vec::new());
        for _ in 0..5 {
            rv.push(ref_sat.var());
            fv.push(fast_sat.var());
        }
        let lits = [rv[0], rv[0] ^ 1, rv[1], rv[1] ^ 1, rv[2], rv[3]];
        let flits = [fv[0], fv[0] ^ 1, fv[1], fv[1] ^ 1, fv[2], fv[3]];
        ref_sat.add(&[rv[0]]);
        fast_sat.add(&[fv[0]]);
        for i in 0..lits.len() {
            for j in 0..lits.len() {
                ref_sat.add(&[lits[i], lits[j]]);
                fast_sat.add_bin(flits[i], flits[j]);
                assert_eq!(ref_sat.orig, fast_sat.orig);
                assert_eq!(ref_sat.clauses, fast_sat.clauses);
                assert_eq!(ref_sat.value, fast_sat.value);
                assert_eq!(ref_sat.broken, fast_sat.broken);
            }
        }
        for i in 0..lits.len() {
            for j in 0..lits.len() {
                for k in 0..lits.len() {
                    let mut r = Sat::new();
                    let mut f = Sat::new();
                    for _ in 0..4 {
                        r.var();
                        f.var();
                    }
                    r.add(&[0]);
                    f.add(&[0]);
                    r.add(&[lits[i], lits[j], lits[k]]);
                    f.add_3(flits[i], flits[j], flits[k]);
                    assert_eq!(r.orig, f.orig);
                    assert_eq!(r.clauses, f.clauses);
                    assert_eq!(r.value, f.value);
                    assert_eq!(r.broken, f.broken);
                    assert_eq!(r.solve(&[], u64::MAX), f.solve(&[], u64::MAX));
                }
            }
        }
    }
}
