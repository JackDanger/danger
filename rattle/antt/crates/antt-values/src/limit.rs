// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How work ends short of its result: a refusal is a value, a limit unwinds to whoever catches it.

/// A refusal, with its kind for people.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct No(pub &'static str);

pub type Res<T = ()> = Result<T, No>;

/// Yes if `ok`, else the refusal `kind`.
#[inline]
pub fn want(ok: bool, kind: &'static str) -> Res {
    if ok { Ok(()) } else { Err(No(kind)) }
}

/// What unwinds when a limit is met; in the order of the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Bytes = 0,
    Stack = 1,
    Steps = 2,
    Body = 4,
    Rows = 5,
    Ids = 6,
    Memory = 7,
    /// no limit of the wire: `Meter::nests_at_most`
    Nesting = 8,
    /// no limit of the wire: `Meter::for_all`
    ForAll = 9,
}

#[cold]
#[inline(never)]
pub fn limit(kind: Limit) -> ! {
    std::panic::resume_unwind(Box::new(kind))
}

/// A place in a list, which is kept in 32 bits.
#[inline(always)]
pub fn narrow(place: usize) -> u32 {
    place.try_into().unwrap_or_else(|_| limit(Limit::Rows))
}

/// For what no machine catches: its making, and the start of its task.
pub fn caught<T>(work: impl FnOnce() -> T) -> Result<T, Limit> {
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work));
    done.map_err(|it| {
        *it.downcast()
            .unwrap_or_else(|it| std::panic::resume_unwind(it))
    })
}

/// The stack that is left unused above the floor, for what runs between two probes.
const MARGIN: usize = 1 << 18;
/// So many units of work are one step of the wire.
pub(crate) const A_STEP: u64 = 5;

/// No limit is larger, in units of work. The account has to hold more: work apart, given back or forgiven is added, and shares are told in hundredths.
const MOST: u64 = 1 << 56;

/// The work between two weighings of the tables.
const WEIGH: u64 = 1 << 16;
/// The work that may go into what is made once for all tasks. It is the same for each, since any may come first.
const FOR_ALL: u64 = 1 << 24;

/// Counts a task's work and watches the thread's stack.
#[derive(Clone, Default)]
pub struct Meter {
    work: u64,
    left: u64,
    /// work that is not to be spent until a trial ends
    aside: u64,
    /// how many trials are running
    trials: u32,
    /// the limit that work for a reader has met
    pub(crate) reader_met: Option<Limit>,
    /// Work beside evaluation (rules, terms, contexts), which counts toward the limit and toward no allowance; all that may be done.
    beside: u64,
    /// of which two fifths count, since a step of evaluation is told as more than one
    charged: u64,
    /// work that turned out to be no evaluation, as far as it was counted as such
    forgiven: u64,
    /// such work since then
    walked: u64,
    /// the most that has counted toward the limit before that, or in work that was done apart
    most: u64,
    whole: u64,
    /// from so much of it on the tables are weighed again
    due: u64,
    /// the price of memory that is held, which counts toward the limit alone
    rent: u64,
    limit: u64,
    /// how many allowances are running, and the tolls that were taken from `left`, which go back when the last one ends
    narrowed: (u32, u64),
    /// by how much the nearest allowance is larger than `left`: tolls are taken from this first
    slack: u64,
    /// all tolls since the outermost allowance began
    tolled: u64,
    /// `work` as the last piece of work apart began
    apart: u64,
    floor: usize,
    /// three times the computations that are under way, one inside the other, and as may be
    nested: (u32, u32),
    /// what was left when a charge last asked for more, and that charge
    unspent: u64,
    pub(crate) unpaid: u64,
    /// the largest charge that did, and the steps before it
    largest: (u64, u64),
    /// work beside evaluation counts toward allowances too
    pub all_counts: bool,
    /// its limit is `FOR_ALL`, which is no limit of steps
    for_all: bool,
}

/// What `narrow` has kept back; and, if this allowance is the tightest that runs, the slack and the tolls as they were.
#[derive(Clone, Copy)]
pub struct Allowance {
    kept: u64,
    before: Option<[u64; 3]>,
}

#[inline]
pub fn stack_address() -> usize {
    let x = 0u8;
    // (address: of the stack, for its floor)
    std::ptr::from_ref(&x).addr()
}

impl Meter {
    /// `floor`: the lowest address of the stack that may be used; 0 if there is none.
    pub fn begin(&mut self, steps: u64, floor: usize) {
        (self.work, self.all_counts) = (steps.saturating_mul(A_STEP).min(MOST), false);
        (self.whole, self.limit) = (self.work, self.work);
        self.floor = if floor == 0 {
            0
        } else {
            floor.saturating_add(MARGIN)
        };
        (self.nested, self.largest) = ((0, u32::MAX), (0, 0));
        self.reset();
    }

    /// As `begin` was told it.
    pub fn floor(&self) -> usize {
        self.floor.saturating_sub(MARGIN)
    }

    /// One that watches the same stack, goes on from the same time, counts for no task, and has this task's limit and so much more.
    pub fn beside(&self, more: u64) -> Meter {
        self.beside_with(self.limit.saturating_add(more))
    }

    fn beside_with(&self, limit: u64) -> Meter {
        let limit = limit.min(MOST);
        let work = self.spent().saturating_add(limit);
        Meter {
            work,
            left: work - self.spent(),
            whole: work,
            limit,
            due: WEIGH,
            floor: self.floor,
            nested: (0, u32::MAX),
            ..Meter::default()
        }
    }

    /// The same, by which nothing is weighed.
    pub(crate) fn for_nothing(&self) -> Meter {
        let due = u64::MAX;
        Meter {
            due,
            ..self.beside(FOR_ALL)
        }
    }

    /// The same with a limit of its own. `part`: the bytes of a declaration that is taken in, which has more room, as in the kernel.
    pub(crate) fn for_all(&self, part: Option<usize>) -> Meter {
        let more = part.map_or(0, |bytes| FOR_ALL + 64 * bytes as u64);
        Meter {
            for_all: true,
            ..self.beside_with(FOR_ALL + more)
        }
    }

    fn kind(&self) -> Limit {
        if self.for_all {
            Limit::ForAll
        } else {
            Limit::Steps
        }
    }

    pub fn reset(&mut self) {
        (self.left, self.aside, self.unspent, self.apart) = (self.work, 0, 0, 0);
        (self.beside, self.charged) = (0, 0);
        (self.forgiven, self.walked, self.most) = (0, 0, 0);
        (self.trials, self.reader_met) = (0, None);
        (self.narrowed, self.due, self.rent) = ((0, 0), WEIGH, 0);
        (self.slack, self.tolled) = (u64::MAX, 0);
    }

    pub fn left(&self) -> u64 {
        self.left
    }

    pub fn spent(&self) -> u64 {
        self.work - self.left - self.aside
    }

    /// The same in the wire's unit.
    pub fn steps(&self) -> u64 {
        let less = self.forgiven + (3 * self.walked).div_ceil(5);
        (self.spent() + self.beside)
            .saturating_sub(less)
            .div_ceil(A_STEP)
    }

    pub fn work_beside(&self) -> u64 {
        self.beside
    }

    /// The steps before the charge that met the limit.
    pub fn steps_before_the_stop(&self) -> u64 {
        self.steps().saturating_sub(self.unspent / A_STEP)
    }

    /// The steps before one charge of more than so many steps, if there was one.
    pub fn before_a_charge_over(&self, steps: u64) -> Option<u64> {
        (self.largest.0 / A_STEP > steps.min(MOST / A_STEP)).then_some(self.largest.1)
    }

    /// What follows has the limit to itself, until `back`.
    pub fn apart(&mut self) -> [u64; 4] {
        self.apart_with(self.limit)
    }

    /// The same with another limit.
    pub(crate) fn apart_with(&mut self, limit: u64) -> [u64; 4] {
        self.most = self.most.max(self.own());
        let spent = self.spent();
        let before = [self.left, self.aside, self.whole, self.counted()];
        self.aside = 0;
        (self.work, self.whole) = (spent.saturating_add(limit), before[3].saturating_add(limit));
        (self.left, self.apart) = (self.work - spent, self.work);
        before
    }

    /// The same again, of the next such piece of work.
    pub fn anew(&mut self) {
        self.apart();
    }

    pub fn back(&mut self, [left, aside, whole, done]: [u64; 4]) {
        self.most = self.most.max(self.own().min(self.limit));
        let spent = self.spent();
        self.whole = whole.saturating_add(self.counted().saturating_sub(done));
        self.work = spent.saturating_add(left + aside);
        (self.left, self.aside) = (self.work - spent - aside, aside);
    }

    /// Without what was done apart.
    pub(crate) fn own_steps(&self) -> u64 {
        self.own().div_ceil(A_STEP)
    }

    /// It is looked at by `Machine::deeper`.
    #[inline(always)]
    pub fn charge(&mut self, n: u64) {
        match self.all_counts {
            true => self.tick(n),
            false => {
                self.charged += n;
                self.beside = self.charged / 5 * 2;
            }
        }
    }

    /// Work that is no evaluation and counts toward allowances. Toward the limit it counts as work beside does, from when no
    /// allowance is running.
    #[inline(always)]
    pub fn walk(&mut self, n: u64) {
        self.tick(n);
        self.walked += if self.all_counts { 0 } else { n };
        if self.walked >= 320 {
            self.forgive();
        }
    }

    /// That account is made now.
    #[cold]
    pub fn forgive(&mut self) {
        // (with no limit nothing is forgiven: walks of items are priced so)
        if self.limit == MOST && self.narrowed.0 == 0 {
            self.walked = 0;
        } else if self.narrowed.0 == 0 && self.trials == 0 {
            self.most = self.most.max(self.own());
            let n = (self.walked / 5 * 3).min(u64::MAX - self.work);
            self.walked %= 5;
            (self.left, self.work, self.forgiven) =
                (self.left + n, self.work + n, self.forgiven + n);
        }
    }

    /// Gives the count at which it was due.
    pub(crate) fn weighs_at(&mut self, due: u64) -> u64 {
        std::mem::replace(&mut self.due, due)
    }

    #[inline(always)]
    pub(crate) fn is_due(&mut self) -> bool {
        let done = self.spent() + self.beside;
        let due = done >= self.due;
        if due {
            self.due = done + WEIGH;
        }
        due
    }

    #[inline(always)]
    pub fn look(&self) {
        if self.is_past_the_limit() {
            limit(self.kind())
        }
    }

    fn counted(&self) -> u64 {
        self.spent() + self.beside + self.rent - self.forgiven
    }

    /// Toward the limit of the work in hand.
    fn own(&self) -> u64 {
        (self.counted()).saturating_sub(self.whole.saturating_sub(self.limit))
    }

    pub fn is_past_the_limit(&self) -> bool {
        self.counted() > self.whole
    }

    /// Charges for memory that is held. How much is free turns on the limit, so only the limit goes by this.
    pub(crate) fn rent(&mut self, n: u64) {
        self.rent += n;
        self.look();
    }

    pub(crate) fn steps_with_the_rent(&self) -> u64 {
        self.own().max(self.most).div_ceil(A_STEP)
    }

    /// Begins a trial of so much work, and gives what is set aside for it: 0 if no more than that is left anyway.
    pub fn set_aside(&mut self, work: u64) -> u64 {
        let more = self.left.saturating_sub(work);
        self.trials += 1;
        (self.left, self.aside) = (self.left - more, self.aside + more);
        more
    }

    pub fn take_back(&mut self, aside: u64) {
        self.trials -= 1;
        (self.left, self.aside) = (self.left + aside, self.aside - aside);
    }

    /// No more than so much work and tolls until `widen`.
    pub fn narrow(&mut self, work: u64) -> Allowance {
        let (kept, past) = (
            self.left.saturating_sub(work),
            work.saturating_sub(self.left),
        );
        let nearest = work != u64::MAX && (kept > 0 || self.narrowed.0 == 0 || past < self.slack);
        let before = [self.slack, self.narrowed.1, self.tolled];
        (self.left, self.work) = (self.left - kept, self.work - kept);
        if nearest {
            (self.slack, self.narrowed.0) = (past, self.narrowed.0 + 1);
        }
        Allowance {
            kept,
            before: nearest.then_some(before),
        }
    }

    /// Ends the allowance. If the work ran out: whether it met this allowance, and neither one around it nor the limit.
    pub fn widen(&mut self, it: Allowance) -> bool {
        let Some([slack, taken, tolled]) = it.before else {
            return false;
        };
        let inside = self.narrowed.1 - taken;
        self.narrowed.0 -= 1;
        let slack = slack.saturating_sub(self.tolled - tolled - inside);
        let back = if self.narrowed.0 == 0 {
            self.narrowed.1
        } else {
            inside.min(slack)
        };
        (self.slack, self.narrowed.1) = (slack.saturating_sub(back), self.narrowed.1 - back);
        if self.narrowed.0 == 0 {
            (self.slack, self.tolled) = (u64::MAX, 0);
        }
        (self.left, self.work) = (self.left + it.kept + back, self.work + it.kept + back);
        it.kept > 0 || inside > 0
    }

    /// A price for depth: it shortens the allowances that are running, and does not count toward the limit.
    #[inline(always)]
    pub(crate) fn toll(&mut self, n: u64) {
        if self.narrowed.0 > 0 {
            let free = n.min(self.slack);
            let taken = (n - free).min(self.left);
            (self.slack, self.tolled) = (self.slack - free, self.tolled + free + taken);
            (self.left, self.work) = (self.left - taken, self.work - taken);
            self.narrowed.1 += taken;
            if free + taken < n {
                self.run_out(0)
            }
        }
    }

    pub fn allowances(&self) -> u32 {
        self.narrowed.0
    }

    /// What is left goes by the limit, and by no trial or allowance.
    pub(crate) fn has_only_the_limit(&self) -> bool {
        self.aside == 0 && (self.narrowed.0 == 0 || self.slack > 0 || self.work == self.apart)
    }

    /// No trial is running, and no more allowances than these.
    pub(crate) fn ran_out_under(&self, allowances: u32) -> bool {
        self.aside == 0 && self.narrowed.0 <= allowances
    }

    /// What `toll` has taken from the allowances that are running.
    pub fn tolls(&self) -> u64 {
        self.tolled
    }

    pub fn mark(&self) -> (u64, u32) {
        (self.aside, self.nested.0)
    }

    /// No more than so much deeper from here, until the bound that comes back is set again.
    pub(crate) fn nests_no_more_than(&mut self, more: u32) -> u32 {
        let most = (self.nested.1).min(self.nested.0.saturating_add(more.saturating_mul(3)));
        std::mem::replace(&mut self.nested.1, most) / 3
    }

    /// A bound on how deep computations nest, which is met at the same place in every build.
    pub fn nests_at_most(&mut self, most: u32) {
        self.nested.1 = most.saturating_mul(3);
    }

    /// Whether so many more computations may nest.
    pub fn may_nest(&self, more: u32) -> bool {
        self.nested.0 + 3 * more <= self.nested.1
    }

    #[inline(always)]
    pub fn enters(&mut self) {
        self.nested.0 += 3;
        if self.nested.0 > self.nested.1 {
            limit(Limit::Nesting)
        }
    }

    #[inline(always)]
    pub fn leaves(&mut self) {
        self.nested.0 -= 3;
    }

    /// What the argument of an operation opens counts two thirds: so many thirds are given, and taken back.
    #[inline(always)]
    pub(crate) fn thirds(&mut self, given: i32) {
        self.nested.0 = self.nested.0.wrapping_add_signed(-given);
    }

    /// After work that was cut short: trials that began since the mark are over.
    pub fn back_to(&mut self, (aside, nested): (u64, u32)) {
        (self.left, self.aside) = (self.left + (self.aside - aside), aside);
        self.nested.0 = nested;
    }

    #[inline(always)]
    pub fn tick(&mut self, n: u64) {
        match self.left.checked_sub(n) {
            Some(left) => self.left = left,
            None => self.run_out(n),
        }
    }

    /// What was left is spent, so that no trial fails for nothing.
    #[cold]
    fn run_out(&mut self, asked: u64) -> ! {
        self.largest = self.largest.max((asked, self.steps()));
        (self.unspent, self.unpaid) = (std::mem::take(&mut self.left), asked);
        limit(self.kind())
    }

    /// A numeral or a text would be too wide to be held. A trial has failed, at the price of its allowance.
    #[cold]
    pub fn too_wide(&mut self) -> ! {
        if self.aside != 0 {
            self.run_out(0)
        }
        limit(Limit::Bytes)
    }

    /// So many in the wire's unit, toward the limit and toward no allowance.
    pub(crate) fn steps_beside(&mut self, n: u64) {
        match self.all_counts {
            true => self.beside += n.saturating_mul(A_STEP),
            false => self.charge(n.saturating_mul(A_STEP)),
        }
    }

    /// So many in the wire's unit.
    pub fn tick_steps(&mut self, n: u64) {
        self.tick(n.saturating_mul(A_STEP));
    }

    /// So many bytes of stack are left.
    pub(crate) fn has_room(&self, bytes: usize) -> bool {
        stack_address().saturating_sub(self.floor) >= bytes
    }

    /// Asked by every function that recurses.
    #[inline(always)]
    pub fn probe(&self) {
        if stack_address() < self.floor {
            limit(Limit::Stack)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn work_for_no_task_has_a_limit() {
        let mut task = Meter::default();
        task.begin(10, 0);
        task.tick(7);
        let mut beside = task.beside(3);
        assert_eq!(beside.spent(), 7);
        beside.tick(10 * A_STEP + 3);
        assert_eq!(caught(|| beside.tick(1)), Err(Limit::Steps));
        let mut for_all = task.for_all(None);
        for_all.tick(FOR_ALL);
        assert_eq!(caught(|| for_all.tick(1)), Err(Limit::ForAll));
        let mut charged = task.for_all(None);
        charged.charge(3 * FOR_ALL);
        assert_eq!(caught(|| charged.look()), Err(Limit::ForAll));
    }

    #[test]
    fn work_apart_is_counted_alike_under_the_largest_limits() {
        let account = |steps: u64, beside: bool| {
            let mut m = Meter::default();
            m.begin(steps, 0);
            if beside {
                m = m.beside(steps);
            }
            let apart = |m: &mut Meter| {
                let before = m.apart();
                m.tick(1000);
                m.back(before);
            };
            let allowance = m.narrow(100);
            apart(&mut m);
            let allowed = m.left();
            m.widen(allowance);
            let aside = m.set_aside(100);
            apart(&mut m);
            let tried = m.left();
            m.take_back(aside);
            m.walk(1000);
            [allowed, tried, m.spent()]
        };
        for beside in [false, true] {
            for steps in [u64::MAX / A_STEP - 1, u64::MAX / A_STEP + 1, u64::MAX] {
                assert_eq!(account(steps, beside), account(1 << 30, beside));
            }
        }
        let mut m = Meter::default();
        m.begin(u64::MAX, 0);
        m.walk(1000);
        assert_eq!(m.own_steps(), 1000 / A_STEP);
    }
}
