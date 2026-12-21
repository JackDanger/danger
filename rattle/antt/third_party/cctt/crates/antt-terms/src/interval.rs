// Modified by Anthropic, 2026-12-15

//! Dimensions ([`I`]), cofibrations as formulas ([`CofF`]) and as clauses of their normal form ([`Clause`]), and a consistent
//! conjunction of assumptions ([`Cof`]), which entails a formula if it entails one of its clauses (`docs/kernel/cubical.md`,
//! "Entailment and the shape of the context").

use crate::inline_buf::InlineBuf;
use crate::store::FixedState;
use crate::syntax::DefId;
use std::collections::HashSet;
use std::rc::Rc;

/// A dimension term. `I(0)` is the endpoint 0, `I(1)` the endpoint 1, `I(n+2)` the interval
/// variable of level `n`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct I(u32);

impl I {
    pub const ZERO: I = I(0);
    pub const ONE: I = I(1);

    /// The interval variable of de Bruijn level `l`.
    pub fn var(l: u32) -> I {
        I(crate::store::table::next_id(l as usize + 2))
    }

    /// `Some(l)` if this is the variable of level `l`.
    pub fn as_var(self) -> Option<u32> {
        if self.0 >= 2 { Some(self.0 - 2) } else { None }
    }

    pub fn is_endpoint(self) -> bool {
        self.0 < 2
    }
}

impl std::fmt::Display for I {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.as_var() {
            None => write!(f, "{}", self.0),
            Some(l) => write!(f, "i{l}"),
        }
    }
}

/// The number of interval variables in scope (the size of `Ψ`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ILvl(pub u32);

/// A cofibration variable.
///
/// Cofibration variables and interval variables live in separate level spaces, and a cofibration
/// variable is independent of every interval variable.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CofVar {
    /// `α`, by de Bruijn level among the cofibration binders in scope.
    Bound(u32),
    /// `Υ d`, the proposition symbol that the entry `d` of the table declares
    /// (`docs/kernel/sealed.md`): a variable that no binder binds, in scope everywhere, which
    /// nothing is ever substituted for. It is true where a hypothesis says so and nowhere else.
    Symbol(DefId),
}

/// A cofibration formula over the interval variables and cofibration variables in scope
/// (`cubical.md`: `r = s | φ ∧ ψ | φ ∨ ψ | ⊥ | ⊤ | α | Υ c`).
///
/// A formula is nested as deeply as its source wrote it, and flat source (text with no nesting of
/// its own: `stack.rs`) writes a chain `φ₁ ∧ φ₂ ∧ …` of any length. So nothing here recurses on
/// that nesting past a fixed number of levels: every pass goes through [`CofF::fold`] or has a loop
/// of its own, and so have dropping, comparing and printing a formula.
#[derive(Clone)]
pub enum CofF {
    Top,
    Bot,
    Eq(I, I),
    Var(CofVar),
    And(Rc<CofF>, Rc<CofF>),
    Or(Rc<CofF>, Rc<CofF>),
}

/// How many levels of a formula a pass reads by plain recursion before it turns to its loop. Real
/// formulas are a few levels deep, and a recursion reads them without allocating a work list. This
/// many frames are a few kilobytes, far inside the margin the stack probes keep (`stack.rs`).
pub(crate) const SHALLOW: u32 = 32;

impl Drop for CofF {
    /// The connectives this formula is the last owner of are taken apart by a loop. The drop the
    /// compiler would write recurses once per level of nesting.
    fn drop(&mut self) {
        if let CofF::And(a, b) | CofF::Or(a, b) = self
            && (CofF::frees(a, b) || CofF::frees(b, a))
        {
            CofF::take_apart(a, b);
        }
    }
}

impl CofF {
    fn is_connective(&self) -> bool {
        matches!(self, CofF::And(..) | CofF::Or(..))
    }

    /// Whether dropping a node whose operands are `f` and `other` would free `f`, a connective, and so
    /// go a level deeper. It would if nothing but that node owns `f`, which `φ ∧ φ` can hold twice.
    fn frees(f: &Rc<CofF>, other: &Rc<CofF>) -> bool {
        f.is_connective() && Rc::strong_count(f) == if Rc::ptr_eq(f, other) { 2 } else { 1 }
    }

    /// Takes the connectives out of the operands `a` and `b` of a node being dropped, and out of every
    /// node freed as a result, leaving atoms in their places. Out of line, so that its locals are in
    /// no caller's frame.
    #[inline(never)]
    fn take_apart(a: &mut Rc<CofF>, b: &mut Rc<CofF>) {
        // A placeholder left wherever a connective is taken out: an atom found near the top, of
        // which each use only raises the reference count, or failing that a new one.
        let hole = {
            let (mut x, mut y) = (&*a, &*b);
            let mut levels = 0;
            loop {
                match (&**x, &**y) {
                    (atom, _) if !atom.is_connective() => break x.clone(),
                    (_, atom) if !atom.is_connective() => break y.clone(),
                    (CofF::And(p, q) | CofF::Or(p, q), _) if levels < 4 => (x, y) = (p, q),
                    _ => break Rc::new(CofF::Top),
                }
                levels += 1;
            }
        };
        /// The connectives taken out and not yet looked at: one in hand, the rest on a list, which
        /// is not allocated until some node gives up two. No node of a chain does.
        #[derive(Default)]
        struct Out {
            in_hand: Option<Rc<CofF>>,
            later: Vec<Rc<CofF>>,
        }
        impl Out {
            /// Takes the operand `f` out of its node if it is a connective, WHATEVER its count. One
            /// left in place because it has another owner now would be freed by its node's drop,
            /// a level deeper, if that owner is freed here first. An atom stays: freeing it goes no
            /// deeper.
            fn take(&mut self, f: &mut Rc<CofF>, hole: &Rc<CofF>) {
                if f.is_connective()
                    && let Some(earlier) = self.in_hand.replace(std::mem::replace(f, hole.clone()))
                {
                    self.later.push(earlier);
                }
            }
        }
        let mut out = Out::default();
        out.take(a, &hole);
        out.take(b, &hole);
        while let Some(f) = out.in_hand.take().or_else(|| out.later.pop()) {
            // (One with another owner only has its count lowered. If its other owners all come up
            // here too, the last of them to come up frees it.)
            if let Some(mut f) = Rc::into_inner(f)
                && let CofF::And(a, b) | CofF::Or(a, b) = &mut f
            {
                out.take(a, &hole);
                out.take(b, &hole);
            }
            // (`f` is dropped here holding atoms only)
        }
    }
}

impl PartialEq for CofF {
    /// The same formula, node for node. (One node is the same as itself: without that test a
    /// formula that shares operands is compared with itself as the tree it unfolds to.)
    fn eq(&self, other: &CofF) -> bool {
        // the pairs still to compare after the one in hand, the leftmost last
        let mut work: Vec<(&CofF, &CofF)> = Vec::new();
        let mut pair = (self, other);
        loop {
            match pair {
                (f, g) if std::ptr::eq(f, g) => {}
                (CofF::Top, CofF::Top) | (CofF::Bot, CofF::Bot) => {}
                (CofF::Eq(i, j), CofF::Eq(k, l)) if i == k && j == l => {}
                (CofF::Var(v), CofF::Var(w)) if v == w => {}
                (CofF::And(a, b), CofF::And(c, d)) | (CofF::Or(a, b), CofF::Or(c, d)) => {
                    work.push((b, d));
                    pair = (a, c);
                    continue;
                }
                _ => return false,
            }
            match work.pop() {
                Some(next) => pair = next,
                None => return true,
            }
        }
    }
}

impl Eq for CofF {}

impl std::fmt::Debug for CofF {
    /// As the derived form prints it on one line, `And(Eq(I(2), I(0)), Top)`, also under `{:#?}`.
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        enum Next<'a> {
            Formula(&'a CofF),
            Text(&'static str),
        }
        let mut work = vec![Next::Formula(self)];
        while let Some(next) = work.pop() {
            match next {
                Next::Text(s) => out.write_str(s)?,
                Next::Formula(CofF::Top) => out.write_str("Top")?,
                Next::Formula(CofF::Bot) => out.write_str("Bot")?,
                Next::Formula(CofF::Eq(i, j)) => write!(out, "Eq({i:?}, {j:?})")?,
                Next::Formula(CofF::Var(v)) => write!(out, "Var({v:?})")?,
                Next::Formula(f @ (CofF::And(a, b) | CofF::Or(a, b))) => {
                    out.write_str(if matches!(f, CofF::And(..)) {
                        "And("
                    } else {
                        "Or("
                    })?;
                    work.extend([
                        Next::Text(")"),
                        Next::Formula(b),
                        Next::Text(", "),
                        Next::Formula(a),
                    ]);
                }
            }
        }
        Ok(())
    }
}

impl CofF {
    pub fn eq(i: I, j: I) -> CofF {
        CofF::Eq(i, j)
    }
    pub fn and(a: CofF, b: CofF) -> CofF {
        match (a, b) {
            (CofF::Top, b) => b,
            (a, CofF::Top) => a,
            (CofF::Bot, _) | (_, CofF::Bot) => CofF::Bot,
            (a, b) => CofF::And(Rc::new(a), Rc::new(b)),
        }
    }
    pub fn or(a: CofF, b: CofF) -> CofF {
        match (a, b) {
            (CofF::Bot, b) => b,
            (a, CofF::Bot) => a,
            (CofF::Top, _) | (_, CofF::Top) => CofF::Top,
            (a, b) => CofF::Or(Rc::new(a), Rc::new(b)),
        }
    }
    /// Computes a result for this formula bottom-up, in stack that does not grow with its nesting
    /// ([`SHALLOW`]). The calls come in the order a plain recursion would make them: `enter` on a
    /// node before anything below it, `atom` for the result of a node that is not a connective,
    /// `join` for a connective's (`true`: a conjunction) from its operands'.
    pub fn fold<T>(
        &self,
        mut enter: impl FnMut(&CofF),
        mut atom: impl FnMut(&CofF) -> T,
        mut join: impl FnMut(bool, T, T) -> T,
    ) -> T {
        self.fold_levels(SHALLOW, &mut enter, &mut atom, &mut join)
    }

    /// [`CofF::fold`]: a recursion for the first `levels` levels, the loop for what is below them.
    fn fold_levels<T>(
        &self,
        levels: u32,
        enter: &mut impl FnMut(&CofF),
        atom: &mut impl FnMut(&CofF) -> T,
        join: &mut impl FnMut(bool, T, T) -> T,
    ) -> T {
        let (CofF::And(a, b) | CofF::Or(a, b)) = self else {
            enter(self);
            return atom(self);
        };
        if levels == 0 {
            return self.fold_by_loop(enter, atom, join);
        }
        enter(self);
        let a = a.fold_levels(levels - 1, enter, atom, join);
        let b = b.fold_levels(levels - 1, enter, atom, join);
        join(matches!(self, CofF::And(..)), a, b)
    }

    /// [`CofF::fold`] with its work on the heap. Out of line, so that its lists are in no caller's
    /// frame.
    #[inline(never)]
    fn fold_by_loop<T>(
        &self,
        enter: &mut impl FnMut(&CofF),
        atom: &mut impl FnMut(&CofF) -> T,
        join: &mut impl FnMut(bool, T, T) -> T,
    ) -> T {
        // a formula to compute, or a connective whose operands' results are the top two of `done`
        enum Next<'a> {
            Formula(&'a CofF),
            Join(bool),
        }
        let mut work = vec![Next::Formula(self)];
        let mut done: Vec<T> = Vec::new();
        while let Some(next) = work.pop() {
            match next {
                Next::Formula(f) => {
                    enter(f);
                    match f {
                        CofF::And(a, b) | CofF::Or(a, b) => work.extend([
                            Next::Join(matches!(f, CofF::And(..))),
                            Next::Formula(b),
                            Next::Formula(a),
                        ]),
                        _ => done.push(atom(f)),
                    }
                }
                Next::Join(and) => {
                    let b = done.pop().expect("the right operand's result");
                    let a = done.pop().expect("the left operand's result");
                    done.push(join(and, a, b));
                }
            }
        }
        done.pop().expect("the formula's result")
    }

    /// [`CofF::and`] or [`CofF::or`]: the `join` of a [`CofF::fold`] that rebuilds a formula.
    pub fn connect(and: bool, a: CofF, b: CofF) -> CofF {
        if and { CofF::and(a, b) } else { CofF::or(a, b) }
    }

    /// Disjunctive normal form: a list of conjunctive clauses whose disjunction is equivalent to
    /// the formula. Purely syntactic (no theory); trivially true atoms are dropped and clauses
    /// with a trivially false atom are dropped.
    pub fn dnf(&self) -> Vec<Clause> {
        self.dnf_counting(&mut |_| {})
    }

    /// [`CofF::dnf`], reporting its work to `work` BEFORE doing it: one unit per node visited and,
    /// at a conjunction, the size of the product of its operands' clause lists before that
    /// product is formed — so a caller that charges the units to a step budget stops an
    /// exponential normal form where it starts to be one, and pays only for the clauses really
    /// built (pruned contradictions included), not for a syntactic bound.
    #[inline(never)] // (kept out of its callers' frames, which recurse: `stack.rs`)
    pub(crate) fn dnf_counting(&self, work: &mut dyn FnMut(u64)) -> Vec<Clause> {
        use std::collections::VecDeque;
        // Both closures call `work`, so they share it through a `RefCell`.
        let work = std::cell::RefCell::new(work);
        // (the set is `conj_in_place`'s `has`: empty unless that built the one clause)
        let no_set = |clauses: VecDeque<Clause>| (clauses, VarSet::default());
        let (clauses, _) = self.fold(
            |_| (*work.borrow_mut())(1),
            |f| match f {
                CofF::Top => no_set([Clause::default()].into()),
                CofF::Bot => no_set(VecDeque::new()),
                CofF::Eq(i, j) => no_set(Clause::default().with_eq(*i, *j).into_iter().collect()),
                CofF::Var(v) => no_set([Clause::default().with_var(*v)].into()),
                CofF::And(..) | CofF::Or(..) => unreachable!("not an atom"),
            },
            |and, (mut ca, mut has), (mut cb, _)| {
                if !and {
                    // `ca` then `cb`, moving the shorter list: a chain of n disjuncts then costs n
                    // moves whichever side it grows on, not a copy of the rest at every link
                    if ca.len() >= cb.len() {
                        ca.extend(cb);
                        return no_set(ca);
                    }
                    for c in ca.into_iter().rev() {
                        cb.push_front(c);
                    }
                    return no_set(cb);
                }
                (*work.borrow_mut())((ca.len() as u64).saturating_mul(cb.len() as u64));
                // (below some sixteen variables a set costs more than it saves)
                if (ca.len(), cb.len()) == (1, 1) && ca[0].vars.len() >= cb[0].vars.len().max(16) {
                    ca[0].conj_in_place(&cb[0], &mut has);
                    return (ca, has);
                }
                let mut out = VecDeque::new();
                for x in &ca {
                    for y in &cb {
                        out.push_back(x.conj(y));
                    }
                }
                no_set(out)
            },
        );
        clauses.into()
    }
}

/// A conjunction of atoms: equations and cofibration variables. The unit of splitting: a
/// hypothesis `φ` is assumed clause by clause.
///
/// The atoms are stored in the clause itself, up to one equation and one variable, so making or
/// copying the usual clause (one equation, no variable) allocates nothing; a longer clause holds a
/// vector. Equality and `Debug` are those of the two slices, because the same atoms can be stored
/// either way (`InlineBuf`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Clause {
    eqs: InlineBuf<(I, I), INLINE_EQS>,
    vars: InlineBuf<CofVar, INLINE_VARS>,
}

/// Equations a [`Clause`] holds in itself: one is all that fits in the 24 bytes a vector takes.
const INLINE_EQS: usize = 1;
/// Cofibration variables likewise: one fits in those 24 bytes. A clause with two, such as the face
/// `Υ a ∧ Υ b`, holds a vector.
const INLINE_VARS: usize = 1;

type VarSet = HashSet<CofVar, FixedState>;

impl Default for Clause {
    #[inline]
    fn default() -> Clause {
        Clause {
            eqs: InlineBuf::new((I::ZERO, I::ZERO)),
            vars: InlineBuf::new(CofVar::Bound(0)),
        }
    }
}

impl Clause {
    /// The equations, each oriented with the smaller dimension first, no reflexive atom, no
    /// duplicate (the invariant `with_eq` maintains).
    pub fn eqs(&self) -> &[(I, I)] {
        &self.eqs
    }

    /// The cofibration variables assumed true, none twice.
    pub fn vars(&self) -> &[CofVar] {
        &self.vars
    }

    /// This clause with the cofibration variable `v` conjoined.
    pub fn with_var(mut self, v: CofVar) -> Clause {
        if !self.vars.contains(&v) {
            self.vars.push(v);
        }
        self
    }

    /// Add an equation; `None` if it is `0 = 1` syntactically. Reflexive equations are dropped.
    pub fn with_eq(mut self, i: I, j: I) -> Option<Clause> {
        if i == j {
            return Some(self);
        }
        if i.is_endpoint() && j.is_endpoint() {
            return None;
        }
        let atom = if i <= j { (i, j) } else { (j, i) };
        if !self.eqs.contains(&atom) {
            self.eqs.push(atom);
        }
        Some(self)
    }

    /// Both clauses' atoms: `self`'s, then those of `other` that `self` lacks, in order. An atom of
    /// `other` is looked for among `self`'s alone, since `other` holds none twice, and it is pushed as it
    /// stands, since it is stored as [`Clause::with_eq`] stores one ([`Clause::eqs`]'s invariant). So to
    /// build a conjunction of n atoms by it takes on the order of n² however it is nested.
    pub(crate) fn conj(&self, other: &Clause) -> Clause {
        let mut c = self.clone();
        for atom in other.eqs.iter() {
            if !self.eqs.contains(atom) {
                c.eqs.push(*atom);
            }
        }
        for v in other.vars.iter() {
            if !self.vars.contains(v) {
                c.vars.push(*v);
            }
        }
        c
    }

    /// [`Clause::conj`] without the copy. `has` is empty or is the set of `self`'s variables, and is that
    /// set afterward: with it a chain of n variables that grows on the right is built in linear time.
    fn conj_in_place(&mut self, other: &Clause, has: &mut VarSet) {
        for atom in other.eqs.iter() {
            if !self.eqs.contains(atom) {
                self.eqs.push(*atom);
            }
        }
        if has.is_empty() {
            has.extend(self.vars.iter());
        }
        for v in other.vars.iter() {
            if has.insert(*v) {
                self.vars.push(*v);
            }
        }
    }
}

/// The result of testing an equation or a clause against the branch.
#[must_use]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Holds {
    /// Entailed by the branch.
    Yes,
    /// Inconsistent with the branch.
    No,
    /// Neither: the branch extended by it is this consistent, strictly stronger branch.
    Under(Cof),
}

/// The ambient branch `θ`: one **consistent** conjunction of equations (as a union-find mapping
/// every interval variable in scope to the least representative of its class — a variable or an
/// endpoint) and of cofibration variables assumed true. `dom()` is the number of interval
/// variables in scope; fresh variables are taken there.
///
/// Nearly every variable is its own representative, so only the others are written down
/// (`moved`). Going under a binder then costs what has been ASSUMED and not what is in scope
/// (a table with an entry per variable, copied at every binder, made a type with
/// n interval binders cost n² in time and memory that no limit saw). The form is canonical,
/// so the derived equality is that of the theory.
#[must_use]
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Cof {
    /// Interval variables in scope.
    dom: u32,
    /// The variables that are not their own representative, in increasing order.
    moved: Vec<u32>,
    /// Their representatives, in the same order. (Two vectors: assuming an equation goes over every
    /// representative, and that loop touches no variable.)
    reps: Vec<I>,
    /// Cofibration variables in scope.
    nvars: u32,
    /// Those assumed true, sorted.
    true_vars: Vec<CofVar>,
}

impl Cof {
    /// The true theory over `dom` interval variables and no cofibration variables.
    pub fn top(dom: ILvl) -> Cof {
        Cof {
            dom: dom.0,
            ..Cof::default()
        }
    }

    pub fn dom(&self) -> ILvl {
        ILvl(self.dom)
    }

    /// The representative of `i`'s class (cctt `appNCof`).
    #[inline]
    pub fn rep(&self, i: I) -> I {
        let Some(l) = i.as_var() else { return i };
        assert!(
            l < self.dom,
            "interval variable {i} not in scope of {self:?}"
        );
        if self.moved.is_empty() {
            return i;
        }
        match self.moved.binary_search(&l) {
            Ok(at) => self.reps[at],
            Err(_) => i,
        }
    }

    /// Go under a cofibration-variable binder; returns the branch and the new variable.
    pub fn bind_cof_var(&self) -> (Cof, CofVar) {
        let mut c = self.clone();
        c.nvars = crate::store::table::next_id(c.nvars as usize + 1);
        (c, CofVar::Bound(self.nvars))
    }

    /// Assume `i = j` in place: `Some(true)` if it already held (nothing changed), `Some(false)`
    /// if it is inconsistent with the branch (nothing changed), `None` if the branch was
    /// strengthened.
    fn assume_eq(&mut self, i: I, j: I) -> Option<bool> {
        let (i, j) = (self.rep(i), self.rep(j));
        if i == j {
            return Some(true);
        }
        match (i.as_var(), j.as_var()) {
            (None, None) => return Some(false),
            (Some(x), Some(y)) => {
                // orient: the larger variable's class joins the smaller's
                let (lo, hi) = if x < y { (x, y) } else { (y, x) };
                self.solve(hi, I::var(lo));
            }
            (Some(x), None) => self.solve(x, j),
            (None, Some(y)) => self.solve(y, i),
        }
        None
    }

    /// Redirect the class of representative variable `v` to `to` (an endpoint or a smaller
    /// representative variable), keeping the least-representative invariant.
    fn solve(&mut self, v: u32, to: I) {
        assert!(to.as_var().is_none_or(|w| w < v && self.rep(to) == to));
        let from = I::var(v);
        for r in self.reps.iter_mut() {
            if *r == from {
                *r = to;
            }
        }
        // (`v` was a representative, so it has no entry yet)
        let at = self.moved.partition_point(|&w| w < v);
        assert!(self.moved.get(at) != Some(&v));
        self.moved.insert(at, v);
        self.reps.insert(at, to);
    }

    pub fn var_holds(&self, v: CofVar) -> bool {
        self.assert_in_scope(v);
        self.true_vars.binary_search(&v).is_ok()
    }

    /// (A symbol is in scope everywhere.)
    fn assert_in_scope(&self, v: CofVar) {
        assert!(
            !matches!(v, CofVar::Bound(l) if l >= self.nvars),
            "cofibration variable {v:?} not in scope"
        );
    }

    /// Assume the cofibration variables `vars` in place.
    fn assume_vars(&mut self, vars: &[CofVar]) {
        vars.iter().for_each(|v| self.assert_in_scope(*v));
        if let [v] = vars {
            if let Err(at) = self.true_vars.binary_search(v) {
                self.true_vars.insert(at, *v);
            }
        } else if !vars.is_empty() {
            self.true_vars.extend(vars);
            self.true_vars.sort();
            self.true_vars.dedup();
        }
    }

    /// Whether this branch already entails every atom of a conjunctive clause — the `Yes` case
    /// of [`Cof::clause`], decided without building any extended branch.
    pub(crate) fn entails_clause(&self, cl: &Clause) -> bool {
        cl.eqs.iter().all(|&(i, j)| self.rep(i) == self.rep(j))
            && cl.vars.iter().all(|&v| self.var_holds(v))
    }

    /// Test or assume a conjunctive clause: `Yes` if every atom already holds, `No` if some
    /// equation is inconsistent with the branch extended by the atoms before it, else the
    /// extended branch (built by one copy, strengthened in place atom by atom).
    pub fn clause(&self, cl: &Clause) -> Holds {
        if self.entails_clause(cl) {
            return Holds::Yes;
        }
        let mut theta = self.clone();
        for &(i, j) in cl.eqs.iter() {
            if theta.assume_eq(i, j) == Some(false) {
                return Holds::No;
            }
        }
        theta.assume_vars(&cl.vars);
        Holds::Under(theta)
    }

    /// Decide `θ ⊢ φ` by cases on `φ`, testing atoms against the branch and a disjunction
    /// as "some disjunct is entailed" (Kado's test; equivalent to "some clause of the normal form
    /// is entailed", and complete by the disjunction property of consistent conjunctions,
    /// `cubical.md`). Linear in `φ`; never builds the normal form.
    pub fn entails(&self, phi: &CofF) -> bool {
        self.entails_levels(phi, SHALLOW)
    }

    /// [`Cof::entails`]: a recursion for the first `levels` levels, the loop for what is below them.
    fn entails_levels(&self, phi: &CofF, levels: u32) -> bool {
        match phi {
            CofF::Top => true,
            CofF::Bot => false,
            CofF::Eq(i, j) => self.rep(*i) == self.rep(*j),
            CofF::Var(v) => self.var_holds(*v),
            CofF::And(..) | CofF::Or(..) if levels == 0 => self.entails_by_loop(phi),
            CofF::And(a, b) => {
                self.entails_levels(a, levels - 1) && self.entails_levels(b, levels - 1)
            }
            CofF::Or(a, b) => {
                self.entails_levels(a, levels - 1) || self.entails_levels(b, levels - 1)
            }
        }
    }

    /// [`Cof::entails`] with its work on the heap.
    #[inline(never)]
    fn entails_by_loop(&self, phi: &CofF) -> bool {
        // The connectives being decided, innermost last: whether it is a conjunction, and its right
        // operand, which is looked at only if the left one has not settled it.
        let mut pending: Vec<(bool, &CofF)> = Vec::new();
        let mut phi = phi;
        loop {
            let holds = match phi {
                CofF::Top => true,
                CofF::Bot => false,
                CofF::Eq(i, j) => self.rep(*i) == self.rep(*j),
                CofF::Var(v) => self.var_holds(*v),
                CofF::And(a, b) | CofF::Or(a, b) => {
                    pending.push((matches!(phi, CofF::And(..)), b));
                    phi = a;
                    continue;
                }
            };
            // a false conjunct settles its conjunction, a true disjunct its disjunction, and that
            // answer then counts as the left operand's answer for the enclosing connective
            loop {
                match pending.pop() {
                    None => return holds,
                    Some((and, right)) if and == holds => {
                        // not settled: the connective holds just when its right operand does
                        phi = right;
                        break;
                    }
                    Some(_) => {}
                }
            }
        }
    }
}
