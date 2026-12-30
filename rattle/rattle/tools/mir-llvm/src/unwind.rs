use crate::mir::{Body, Function, FunctionRef, ItemId, Local, Operand, Rvalue, Statement};
use crate::program::item_id;
use crate::terms::{Concrete, Node, Terms};

/// The deepest a type's `Drop` witness is built, past which a tail leaks the value.
const MAX_WITNESS_DEPTH: u32 = 64;
use std::collections::{HashMap, HashSet};

/// Of each thread's block, what `runtime/unwind.c` keeps for itself in an unwind program, as
/// `UNWIND_THREAD_LOCAL_BYTES` there.
pub const UNWIND_THREAD_LOCAL_BYTES: u64 = 4096;

/// The functions of `core::panicking::unwind` whose meaning `mir-llvm` gives, in place of the
/// abort meaning that their bodies have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Known {
    Raise,
    Attempt,
    Caught,
    Tell,
    Unwound,
    Resume,
    Unwinding,
}

impl Known {
    pub fn of(id: ItemId) -> Option<Known> {
        let path = |name| item_id(&["core", "panicking", "unwind", name]);
        [
            (Known::Raise, "raise"),
            (Known::Attempt, "attempt"),
            (Known::Caught, "caught"),
            (Known::Tell, "tell"),
            (Known::Unwound, "unwound"),
            (Known::Resume, "resume"),
            (Known::Unwinding, "unwinding"),
        ]
        .into_iter()
        .find(|&(_, name)| id == path(name))
        .map(|(known, _)| known)
    }

    /// A call of one never unwinds, so it is never a barrier.
    pub fn never_unwinds(id: ItemId) -> bool {
        matches!(Known::of(id), Some(Known::Attempt | Known::Caught | Known::Unwound | Known::Unwinding))
    }

    pub fn is(callee: &FunctionRef, known: Known) -> bool {
        matches!(callee, FunctionRef::Function(id, _) if Known::of(*id) == Some(known))
    }
}

/// Whether a value of a type definition can be dropped, as `rattle mir --panic unwind` writes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Droppable {
    Always,
    Never,
    When(Vec<u32>),
}

/// Where an argument of a `Drop` impl comes from: the self type's argument, or its `Drop` witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Taken {
    Type(usize),
    Witness(usize),
}

impl Taken {
    fn of(word: &str) -> Option<Taken> {
        let number = word.get(1..)?.parse().ok()?;
        match word.as_bytes().first()? {
            b't' => Some(Taken::Type(number)),
            b'w' => Some(Taken::Witness(number)),
            _ => None,
        }
    }
}

/// A call that is a barrier always, or only where one of the listed type parameters is linear.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Site {
    index: usize,
    parameters: Option<Vec<u32>>,
}

/// What `rattle mir --panic unwind` wrote beside each crate's MIR, as `MIR.unwind`.
/// A function that no facts file lists, such as one of an abort crate, is a barrier.
#[derive(Debug, Default)]
pub struct Facts {
    /// Each function that a panic may leave, by its id in MIR.
    passes: HashSet<ItemId>,
    /// In a build whose crates unwind as rustc's do, the functions of its Rust crates that the facts
    /// make barriers for a reason that rustc has none of. `Module::unwind_plan` still looks at the
    /// types of their locals, since the facts list no site of theirs.
    as_rust: HashMap<ItemId, Role>,
    reads_as_rust: bool,
    /// How many calls a function's MIR has, for those whose barriers are per call.
    calls: HashMap<ItemId, usize>,
    sites: HashMap<ItemId, Vec<Site>>,
    drops: HashMap<ItemId, Droppable>,
    /// Each type's `Drop` impl and where that impl's arguments come from.
    droppers: HashMap<ItemId, (ItemId, Vec<Taken>)>,
    /// `core::panicking::unwind::InTail`'s `Drop`, whose `drop` the back end gives each instance's own.
    in_tail: Option<ItemId>,
    by_copy: Option<ItemId>,
    for_array: Option<ItemId>,
}

/// Where the calls of one instance land when they unwind.
pub enum Plan {
    /// Every call aborts a panic.
    Barrier,
    /// A call lands on a barrier only if its place among the MIR's calls is listed.
    Sites(Sites),
    /// No call is a barrier, if none of the function's locals can hold a linear value.
    AsRust(Role),
}

/// What a panic does to a frame, beside its cleanup, where Rust crates unwind as rustc's do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// It leaves the frame.
    Leaves,
    /// It leaves the `poll` of a future, which can't be polled again and has nothing left to drop.
    /// `drop` is that future's.
    LeavesPoll { drop: ItemId },
}

/// Why a function of a Rust crate is a barrier in the facts, though rustc unwinds through it: its
/// author wrote its `unsafe` for a language where any call may unwind.
const NOT_A_BARRIER_IN_RUST: [&str; 5] = ["unsafe-call", "past-safety", "guarded-pointer", "linear", CHECKED_COROUTINE];

/// A compiler from before 2026-12-30 says `coroutine`, and writes no checks in a future's `poll`. A
/// panic there would leak the future's locals, a mutex's guard among them, so it aborts.
const CHECKED_COROUTINE: &str = "checked-coroutine";

/// The functions that `compiler/lower/src/coroutine.rt` makes beside the one that makes a future.
fn roles_of_future(creator: ItemId) -> [(ItemId, Role); 3] {
    let child = |path: [&str; 3]| path.iter().fold(creator, |id, name| crate::foreign::child_id(id, name));
    let drop = child(["future", "impl-Drop", "drop"]);
    [
        (child(["future", "impl-Future", "poll"]), Role::LeavesPoll { drop }),
        (child(["future", "impl-Future", "finish"]), Role::Leaves),
        (drop, Role::Leaves),
    ]
}

#[derive(Default)]
pub struct Sites {
    indices: HashMap<*const Statement, usize>,
    barriers: HashSet<usize>,
}

impl Sites {
    pub fn index_of(&self, statement: &Statement) -> Option<usize> {
        self.indices.get(&(statement as *const Statement)).copied()
    }

    pub fn has_barriers(&self) -> bool {
        !self.barriers.is_empty()
    }

    pub fn clear_barriers(&mut self) {
        self.barriers.clear();
    }

    pub fn is_barrier(&self, index: usize) -> bool {
        self.barriers.contains(&index)
    }
}

fn hex(text: &str) -> Option<u64> {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).ok()
}

fn indices(text: &str) -> Option<Vec<u32>> {
    text.split(',').filter(|part| !part.is_empty()).map(|part| part.parse().ok()).collect()
}

impl Facts {
    /// Each line is `passes ID`, with the id in hexadecimal, `barrier ID REASON`, `mode MODE`,
    /// `calls ID N`, `site ID K`, `site ID K params I,J`, `drop TYPE always|never|params I,J`,
    /// `dropper TYPE IMPL tI|wI...`, `in-tail IMPL`, `drop-for-copy IMPL` or `drop-for-array IMPL`.
    ///
    /// With `as_rust`, the crates other than the library's unwind as rustc's do.
    pub fn read(paths: &[String], as_rust: bool) -> Result<Facts, String> {
        let mut facts = Facts { reads_as_rust: as_rust, ..Facts::default() };
        for path in paths {
            let facts_path = format!("{path}.unwind");
            let text = std::fs::read_to_string(&facts_path).map_err(|e| format!("{facts_path}: {e}"))?;
            facts.add_crate(&text, as_rust).map_err(|line| format!("{facts_path}: not a fact: {line}"))?;
        }
        Ok(facts)
    }

    fn add_crate(&mut self, text: &str, as_rust: bool) -> Result<(), String> {
        let as_rust = as_rust && text.lines().next() == Some("mode unwind");
        for line in text.lines() {
            self.add(line).ok_or(line)?;
            if as_rust
                && let ["barrier", id, reason] = line.split(' ').collect::<Vec<_>>().as_slice()
                && NOT_A_BARRIER_IN_RUST.contains(reason)
            {
                let id = hex(id).ok_or(line)?;
                self.as_rust.insert(id, Role::Leaves);
                if *reason == CHECKED_COROUTINE {
                    self.as_rust.extend(roles_of_future(id));
                }
            }
        }
        Ok(())
    }

    fn add(&mut self, line: &str) -> Option<()> {
        let words: Vec<&str> = line.split(' ').collect();
        match words.as_slice() {
            ["passes", id] => {
                self.passes.insert(hex(id)?);
            }
            ["barrier", _, ..] | ["mode", _] => {}
            ["calls", id, count] => {
                self.calls.insert(hex(id)?, count.parse().ok()?);
            }
            ["site", id, index] => {
                self.sites.entry(hex(id)?).or_default().push(Site { index: index.parse().ok()?, parameters: None });
            }
            ["site", id, index, "params", list] => {
                let site = Site { index: index.parse().ok()?, parameters: Some(indices(list)?) };
                self.sites.entry(hex(id)?).or_default().push(site);
            }
            ["drop", id, kind @ ..] => {
                let droppable = match kind {
                    ["always"] => Droppable::Always,
                    ["never"] => Droppable::Never,
                    ["params", list] => Droppable::When(indices(list)?),
                    _ => return None,
                };
                self.drops.insert(hex(id)?, droppable);
            }
            ["dropper", id, implementation, taken @ ..] => {
                let taken = taken.iter().map(|word| Taken::of(word)).collect::<Option<Vec<_>>>()?;
                self.droppers.insert(hex(id)?, (hex(implementation)?, taken));
            }
            ["in-tail", implementation] => self.in_tail = Some(hex(implementation)?),
            ["drop-for-copy", implementation] => self.by_copy = Some(hex(implementation)?),
            ["drop-for-array", implementation] => self.for_array = Some(hex(implementation)?),
            _ => return None,
        }
        Some(())
    }

    pub fn in_tail(&self) -> Option<ItemId> {
        self.in_tail
    }

    /// The `Drop` witness of a concrete type, built from the impls the facts name, if it has one
    /// they can build.
    pub fn drop_witness(&self, terms: &mut Terms, ty: Concrete, depth: u32) -> Option<Concrete> {
        if depth > MAX_WITNESS_DEPTH {
            return None;
        }
        match terms.node(ty).clone() {
            Node::Scalar(_) => Some(terms.intern(Node::Witness(self.by_copy?, vec![ty]))),
            Node::Array(element, length) => {
                let inner = self.drop_witness(terms, element, depth + 1)?;
                let length = terms.intern(Node::Const(length));
                Some(terms.intern(Node::Witness(self.for_array?, vec![element, length, inner])))
            }
            Node::Named(id, arguments) => {
                let (implementation, recipe) = self.droppers.get(&id)?;
                let mut taken = Vec::new();
                for part in recipe {
                    taken.push(match *part {
                        Taken::Type(index) => *arguments.get(index)?,
                        Taken::Witness(index) => self.drop_witness(terms, *arguments.get(index)?, depth + 1)?,
                    });
                }
                Some(terms.intern(Node::Witness(*implementation, taken)))
            }
            Node::Simd(..) | Node::MaybeUninit(_) | Node::Const(_) | Node::Witness(..) => None,
        }
    }

    pub fn is_barrier(&self, id: ItemId) -> bool {
        !self.passes.contains(&id)
    }

    /// The barriers of one instance. Facts that list sites without a count, or a count that is not
    /// the MIR's, make the whole function a barrier.
    pub fn plan(&self, terms: &Terms, id: ItemId, function: &Function, arguments: &[Concrete]) -> Plan {
        if let Some(&role) = self.as_rust.get(&id) {
            return Plan::AsRust(role);
        }
        if self.is_barrier(id) {
            return Plan::Barrier;
        }
        let mut sites = Sites::default();
        number_calls(&function.body, &mut sites.indices);
        let listed = self.sites.get(&id).map(Vec::as_slice).unwrap_or_default();
        match self.calls.get(&id) {
            Some(&count) if count != sites.indices.len() => return Plan::Barrier,
            None if !listed.is_empty() => return Plan::Barrier,
            _ => {}
        }
        for site in listed {
            let is_barrier = match &site.parameters {
                None => true,
                Some(parameters) => parameters.iter().any(|&parameter| {
                    arguments.get(parameter as usize).is_none_or(|&argument| !self.droppable(terms, argument, &mut HashSet::new()))
                }),
            };
            if is_barrier {
                sites.barriers.insert(site.index);
            }
        }
        Plan::Sites(sites)
    }


    pub fn reads_as_rust(&self) -> bool {
        self.reads_as_rust
    }

    pub fn drop_of(&self, id: ItemId) -> Option<&Droppable> {
        self.drops.get(&id)
    }

    /// Whether a value of this type has a way to be dropped, so that unwinding past it leaks it
    /// rather than pops a linear value. A named type with no `drop` line is linear.
    pub fn droppable(&self, terms: &Terms, ty: Concrete, seen: &mut HashSet<Concrete>) -> bool {
        match terms.node(ty) {
            Node::Scalar(_) | Node::MaybeUninit(_) | Node::Const(_) | Node::Witness(..) => true,
            Node::Array(element, _) | Node::Simd(element, _) => self.droppable(terms, *element, seen),
            Node::Named(id, arguments) => {
                if !seen.insert(ty) {
                    return true;
                }
                match self.drops.get(id) {
                    Some(Droppable::Always) => true,
                    Some(Droppable::When(parameters)) => parameters.iter().all(|&parameter| {
                        arguments.get(parameter as usize).is_some_and(|&argument| self.droppable(terms, argument, seen))
                    }),
                    Some(Droppable::Never) | None => false,
                }
            }
        }
    }
}

/// Numbers each `Call` by its place in the MIR: in statement order, entering a `Cond`'s arms, a
/// `Switch`'s arms and then its default, and every nested body once.
fn number_calls(body: &Body, indices: &mut HashMap<*const Statement, usize>) {
    for statement in body {
        match statement {
            Statement::Call(..) => {
                let next = indices.len();
                indices.insert(statement as *const Statement, next);
            }
            Statement::WithStorage(_, _, inner)
            | Statement::WithWitness(_, _, _, _, inner)
            | Statement::Block(inner)
            | Statement::Loop(inner) => number_calls(inner, indices),
            Statement::Cond(_, yes, no) => {
                number_calls(yes, indices);
                number_calls(no, indices);
            }
            Statement::Switch(_, arms, otherwise) => {
                for arm in arms {
                    number_calls(&arm.body, indices);
                }
                number_calls(otherwise, indices);
            }
            _ => {}
        }
    }
}

/// The check that follows a call that may unwind, if `rest` starts with one:
/// `Call(..); [Store(place, Copy(dest));] Call(u, unwound, []); [Assign(x, AddressOf(..));] Cond(Copy(u), tail, [])`,
/// with any number of those assignments. Lowering a future writes them, for its locals that live in its frame.
pub struct Check<'a> {
    pub flag: Local,
    pub deliver: Option<&'a Statement>,
    pub addresses: &'a [Statement],
    pub tail: &'a Body,
    pub len: usize,
}

pub fn check_after(rest: &[Statement]) -> Option<Check<'_>> {
    let (deliver, after) = match rest {
        [Statement::Call(dest, ..), deliver @ Statement::Store(_, Operand::Copy(src)), after @ ..] if src == dest => (Some(deliver), after),
        [Statement::Call(..), after @ ..] => (None, after),
        _ => return None,
    };
    let [Statement::Call(flag, callee, arguments), after @ ..] = after else { return None };
    if !Known::is(callee, Known::Unwound) || !arguments.is_empty() {
        return None;
    }
    let count = after.iter().take_while(|statement| matches!(statement, Statement::Assign(_, Rvalue::AddressOf(_)))).count();
    let (addresses, after) = after.split_at(count);
    match after {
        [Statement::Cond(Operand::Copy(tested), tail, otherwise), ..] if tested == flag && otherwise.is_empty() => {
            let len = 3 + count + usize::from(deliver.is_some());
            Some(Check { flag: *flag, deliver, addresses, tail, len })
        }
        _ => None,
    }
}

/// The abort MIR of a function from its unwind MIR: each check is gone, with its tail, and so is
/// each variable that only the checks read or wrote, with the writes of constants to it, and each
/// generic term that only those checks referenced.
pub fn erase(function: &mut Function) {
    let mut flags = Vec::new();
    let mut erased_terms = HashSet::new();
    erase_checks(&mut function.body, &mut flags, &mut erased_terms);
    if flags.is_empty() {
        return;
    }
    let first_variable = function.parameters.len() as Local;
    loop {
        let mut reads = HashSet::new();
        let mut writes = HashSet::new();
        visit_body(&mut function.body, &mut |local, use_| match use_ {
            Use::Read => {
                reads.insert(*local);
            }
            Use::Write => {
                writes.insert(*local);
            }
        });
        let unread = (0..function.variables.len() as Local).map(|index| first_variable + index).rev().find(|local| {
            !reads.contains(local)
                && ((flags.contains(local) && !writes.contains(local))
                    || only_written_constants(&function.body, *local))
        });
        let Some(unread) = unread else { break };
        flags.retain(|flag| *flag != unread);
        drop_writes(&mut function.body, unread);
        let mut removed_ty = function.variables.remove((unread - first_variable) as usize);
        visit_ty_terms(&mut removed_ty, &mut |index| {
            erased_terms.insert(*index);
        });
        let mut renumber = |local: &mut Local, _: Use| {
            if *local > unread {
                *local -= 1;
            }
        };
        visit_body(&mut function.body, &mut renumber);
        for flag in &mut flags {
            renumber(flag, Use::Write);
        }
        if let crate::mir::Entry::Resume(place, tag, _) = &mut function.entry {
            visit_place(place, &mut renumber);
            renumber(tag, Use::Write);
        }
    }
    erase_unused_terms(function, &mut erased_terms);
}

fn erase_checks(body: &mut Body, flags: &mut Vec<Local>, erased_terms: &mut HashSet<u32>) {
    let mut index = 0;
    while index < body.len() {
        if let Some(check) = check_after(&body[index..]) {
            let has_deliver = check.deliver.is_some();
            let start = if has_deliver { index + 2 } else { index + 1 };
            flags.push(check.flag);
            let count = check.addresses.len();
            let mut removed = vec![body.remove(start), body.remove(start + count)];
            visit_body_terms(&mut removed, &mut |term| {
                erased_terms.insert(*term);
            });
            if let Some(Statement::Cond(_, tail, _)) = removed.get_mut(1) {
                visit_body(tail, &mut |local, use_| {
                    if use_ == Use::Write {
                        flags.push(*local);
                    }
                });
            }
            if !has_deliver
                && let [
                    Statement::Call(call_dest, ..),
                    Statement::Assign(assign_dest, Rvalue::Operand(Operand::Copy(src))),
                    ..,
                ] = &body[index..]
                && src == call_dest
                && assign_dest != call_dest
            {
                let tmp = *call_dest;
                let dest = *assign_dest;
                if let Statement::Call(target, ..) = &mut body[index] {
                    *target = dest;
                }
                body.remove(index + 1);
                flags.push(tmp);
            }
        }
        for inner in nested(&mut body[index]) {
            erase_checks(inner, flags, erased_terms);
        }
        index += 1;
    }
}

fn erase_unused_terms(function: &mut Function, candidates: &mut HashSet<u32>) {
    let base = function.generics.parameter_count;
    loop {
        let mut used = HashSet::new();
        visit_function_terms(function, &mut |index| {
            used.insert(*index);
        });
        let unused = (0..function.generics.terms.len() as u32)
            .rev()
            .find(|&offset| {
                let idx = base + offset;
                candidates.contains(&idx) && !used.contains(&idx)
            });
        let Some(offset) = unused else { break };
        let removed = base + offset;
        let mut removed_term = function.generics.terms.remove(offset as usize);
        visit_term_terms(&mut removed_term, &mut |index| {
            candidates.insert(*index);
        });
        visit_function_terms(function, &mut |index| {
            if *index > removed {
                *index -= 1;
            }
        });
        let shifted: HashSet<u32> = candidates
            .iter()
            .filter_map(|&idx| {
                if idx == removed {
                    None
                } else if idx > removed {
                    Some(idx - 1)
                } else {
                    Some(idx)
                }
            })
            .collect();
        *candidates = shifted;
    }
}

fn visit_ty_terms(ty: &mut crate::mir::Ty, f: &mut impl FnMut(&mut u32)) {
    if let crate::mir::Ty::Term(index) = ty {
        f(index);
    }
}

fn visit_term_terms(term: &mut crate::mir::Term, f: &mut impl FnMut(&mut u32)) {
    use crate::mir::Term;
    match term {
        Term::Type(ty) | Term::FixedArray(ty, _) | Term::FixedSimd(ty, _) | Term::MaybeUninit(ty) => visit_ty_terms(ty, f),
        Term::Named(_, args) | Term::Impl(_, args) => args.iter_mut().for_each(&mut *f),
        Term::Array(a, b) | Term::Simd(a, b) => {
            f(a);
            f(b);
        }
        Term::Part(t, _) => f(t),
        Term::Apply(func, args) => {
            f(func);
            args.iter_mut().for_each(f);
        }
        Term::Const(_) => {}
    }
}

fn visit_operand_terms(operand: &mut Operand, f: &mut impl FnMut(&mut u32)) {
    if let Operand::Constant(ty, _) = operand {
        visit_ty_terms(ty, f);
    }
}

fn visit_place_terms(place: &mut crate::mir::Place, f: &mut impl FnMut(&mut u32)) {
    use crate::mir::Projection;
    visit_operand_terms(&mut place.pointer, f);
    visit_ty_terms(&mut place.ty, f);
    for projection in &mut place.projections {
        if let Projection::Element(operand) | Projection::Further(operand) = projection {
            visit_operand_terms(operand, f);
        }
    }
}

fn visit_arg_terms(arg: &mut crate::mir::GenericArg, f: &mut impl FnMut(&mut u32)) {
    use crate::mir::GenericArg;
    match arg {
        GenericArg::Known(index) => f(index),
        GenericArg::FromTable(operand) | GenericArg::TablePart(operand, _) => visit_operand_terms(operand, f),
    }
}

fn visit_callee_terms(callee: &mut FunctionRef, f: &mut impl FnMut(&mut u32)) {
    match callee {
        FunctionRef::Function(_, args) => args.iter_mut().for_each(|a| visit_arg_terms(a, f)),
        FunctionRef::Method(source, _, _, extra) => {
            visit_arg_terms(source, f);
            extra.iter_mut().for_each(|a| visit_arg_terms(a, f));
        }
        FunctionRef::Indirect(operand) | FunctionRef::IndirectC(operand) => visit_operand_terms(operand, f),
    }
}

fn visit_mask_terms(mask: &mut crate::mir::Mask, f: &mut impl FnMut(&mut u32)) {
    use crate::mir::Mask;
    match mask {
        Mask::TrueLanes(op) | Mask::TopBits(op) | Mask::SetBits(op) | Mask::FirstLanes(op) => visit_operand_terms(op, f),
    }
}

fn visit_intrinsic_terms(intrinsic: &mut crate::mir::Intrinsic, f: &mut impl FnMut(&mut u32)) {
    use crate::mir::Intrinsic;
    match intrinsic {
        Intrinsic::Wide(_, ty)
        | Intrinsic::Select(ty)
        | Intrinsic::Repeat(ty)
        | Intrinsic::BlackBox(ty)
        | Intrinsic::AtomicLoad(_, ty)
        | Intrinsic::AtomicStore(_, ty)
        | Intrinsic::Swap(_, ty)
        | Intrinsic::CompareExchange(_, ty)
        | Intrinsic::Fetch(_, _, ty) => visit_ty_terms(ty, f),
        Intrinsic::Transmute(a, b) => {
            visit_ty_terms(a, f);
            visit_ty_terms(b, f);
        }
        _ => {}
    }
}

fn visit_rvalue_terms(rvalue: &mut crate::mir::Rvalue, f: &mut impl FnMut(&mut u32)) {
    use crate::mir::Rvalue;
    match rvalue {
        Rvalue::Operand(a) | Rvalue::ChooseBits(_, a) | Rvalue::Extract(a, _, _) | Rvalue::VariantOf(a) => visit_operand_terms(a, f),
        Rvalue::Unary(_, ty, a) => {
            visit_ty_terms(ty, f);
            visit_operand_terms(a, f);
        }
        Rvalue::Binary(_, ty, a, b) => {
            visit_ty_terms(ty, f);
            visit_operand_terms(a, f);
            visit_operand_terms(b, f);
        }
        Rvalue::MulAdd(_, ty, a, b, c) => {
            visit_ty_terms(ty, f);
            visit_operand_terms(a, f);
            visit_operand_terms(b, f);
            visit_operand_terms(c, f);
        }
        Rvalue::Cast(s, t, a)
        | Rvalue::TruncatingCast(s, t, a)
        | Rvalue::SaturatingCast(s, t, a)
        | Rvalue::BitCast(s, t, a)
        | Rvalue::RoundingCast(_, s, t, a) => {
            visit_ty_terms(s, f);
            visit_ty_terms(t, f);
            visit_operand_terms(a, f);
        }
        Rvalue::Construct(ty, _, ops) => {
            visit_ty_terms(ty, f);
            ops.iter_mut().for_each(|o| visit_operand_terms(o, f));
        }
        Rvalue::Intrinsic(intr, ops) => {
            visit_intrinsic_terms(intr, f);
            ops.iter_mut().for_each(|o| visit_operand_terms(o, f));
        }
        Rvalue::Load(place) | Rvalue::AddressOf(place) | Rvalue::VariantAt(place) => visit_place_terms(place, f),
        Rvalue::SizeOf(ty) | Rvalue::AlignOf(ty) => visit_ty_terms(ty, f),
        Rvalue::SizeFrom(arg) | Rvalue::AlignFrom(arg) => visit_arg_terms(arg, f),
        Rvalue::ConstValue(idx) | Rvalue::TablePointer(idx) => f(idx),
        Rvalue::IsSame(a, b) => {
            visit_arg_terms(a, f);
            visit_arg_terms(b, f);
        }
        Rvalue::FunctionPointer(callee) => visit_callee_terms(callee, f),
        Rvalue::CFunctionPointer(_) | Rvalue::StaticPointer(_) | Rvalue::ThreadLocalPointer(_) => {}
    }
}

fn visit_vector_terms(op: &mut crate::mir::VectorOp, f: &mut impl FnMut(&mut u32)) {
    use crate::mir::VectorOp;
    match op {
        VectorOp::EachLane(rv) | VectorOp::AllOnesIf(rv) => visit_rvalue_terms(rv, f),
        VectorOp::LaneIndices => {}
        VectorOp::Select(m, a, b)
        | VectorOp::MaskedLoad(m, a, b)
        | VectorOp::Gather(m, a, b)
        | VectorOp::MaskedStore(m, a, b)
        | VectorOp::Scatter(m, a, b) => {
            visit_mask_terms(m, f);
            visit_operand_terms(a, f);
            visit_operand_terms(b, f);
        }
        VectorOp::Fold(_, a, b)
        | VectorOp::GetLane(a, b)
        | VectorOp::Shuffle(a, b, _)
        | VectorOp::Swizzle(_, a, b)
        | VectorOp::Sha256Rounds(a, b) => {
            visit_operand_terms(a, f);
            visit_operand_terms(b, f);
        }
        VectorOp::SetLane(a, b, c) | VectorOp::ShuffleBy(a, b, c) => {
            visit_operand_terms(a, f);
            visit_operand_terms(b, f);
            visit_operand_terms(c, f);
        }
        VectorOp::ToBools(m) => visit_mask_terms(m, f),
        VectorOp::ToBitmask(a)
        | VectorOp::FromArray(a)
        | VectorOp::ToArray(a)
        | VectorOp::Reinterpret(a)
        | VectorOp::Sha256Schedule(a) => visit_operand_terms(a, f),
    }
}

fn visit_body_terms(body: &mut Body, f: &mut impl FnMut(&mut u32)) {
    for statement in body {
        match statement {
            Statement::Assign(_, rv) => visit_rvalue_terms(rv, f),
            Statement::Store(place, op) => {
                visit_place_terms(place, f);
                visit_operand_terms(op, f);
            }
            Statement::Vector(_, vop) => visit_vector_terms(vop, f),
            Statement::Bulk(_, _, ops) => ops.iter_mut().for_each(|o| visit_operand_terms(o, f)),
            Statement::Call(_, callee, ops) => {
                visit_callee_terms(callee, f);
                ops.iter_mut().for_each(|o| visit_operand_terms(o, f));
            }
            Statement::ReadConstant(_, arg, _, _) => visit_arg_terms(arg, f),
            Statement::WithStorage(_, ty, inner) => {
                visit_ty_terms(ty, f);
                visit_body_terms(inner, f);
            }
            Statement::WithWitness(table, _, terms, tys, inner) => {
                visit_operand_terms(table, f);
                terms.iter_mut().for_each(|t| visit_term_terms(t, f));
                tys.iter_mut().for_each(|ty| visit_ty_terms(ty, f));
                visit_body_terms(inner, f);
            }
            Statement::Cond(test, yes, no) => {
                visit_operand_terms(test, f);
                visit_body_terms(yes, f);
                visit_body_terms(no, f);
            }
            Statement::Switch(test, arms, otherwise) => {
                visit_operand_terms(test, f);
                for arm in arms {
                    visit_body_terms(&mut arm.body, f);
                }
                visit_body_terms(otherwise, f);
            }
            Statement::Block(inner) | Statement::Loop(inner) => visit_body_terms(inner, f),
            Statement::Return(op) => visit_operand_terms(op, f),
            Statement::Exit(_) | Statement::Label(_) | Statement::Abort(_) | Statement::Unreachable => {}
        }
    }
}

fn visit_function_terms(function: &mut Function, f: &mut impl FnMut(&mut u32)) {
    for term in &mut function.generics.terms {
        visit_term_terms(term, f);
    }
    for ty in &mut function.parameters {
        visit_ty_terms(ty, f);
    }
    visit_ty_terms(&mut function.result, f);
    for ty in &mut function.variables {
        visit_ty_terms(ty, f);
    }
    if let crate::mir::Entry::Resume(place, _, _) = &mut function.entry {
        visit_place_terms(place, f);
    }
    visit_body_terms(&mut function.body, f);
}

fn nested(statement: &mut Statement) -> Vec<&mut Body> {
    match statement {
        Statement::WithStorage(_, _, inner)
        | Statement::WithWitness(_, _, _, _, inner)
        | Statement::Block(inner)
        | Statement::Loop(inner) => vec![inner],
        Statement::Cond(_, yes, no) => vec![yes, no],
        Statement::Switch(_, arms, otherwise) => {
            let mut bodies: Vec<&mut Body> = arms.iter_mut().map(|arm| &mut arm.body).collect();
            bodies.push(otherwise);
            bodies
        }
        _ => Vec::new(),
    }
}

fn is_constant_write(statement: &Statement, local: Local) -> bool {
    matches!(statement, Statement::Assign(target, Rvalue::Operand(Operand::Constant(..))) if *target == local)
}

fn constant_writes(body: &Body, local: Local) -> usize {
    let mut count = 0;
    for statement in body {
        if is_constant_write(statement, local) {
            count += 1;
        }
        let mut copy = statement.clone();
        for inner in nested(&mut copy) {
            count += constant_writes(inner, local);
        }
    }
    count
}

fn only_written_constants(body: &Body, local: Local) -> bool {
    let mut copy = body.clone();
    let mut uses = 0;
    visit_body(&mut copy, &mut |seen, _| {
        if *seen == local {
            uses += 1;
        }
    });
    let writes = constant_writes(body, local);
    writes > 0 && uses == writes
}

fn drop_writes(body: &mut Body, local: Local) {
    body.retain(|statement| !is_constant_write(statement, local));
    for statement in body.iter_mut() {
        for inner in nested(statement) {
            drop_writes(inner, local);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Read,
    Write,
}

fn visit_body(body: &mut Body, f: &mut impl FnMut(&mut Local, Use)) {
    for statement in body {
        visit_statement(statement, f);
    }
}

fn visit_operand(operand: &mut Operand, f: &mut impl FnMut(&mut Local, Use)) {
    if let Operand::Copy(local) = operand {
        f(local, Use::Read);
    }
}

fn visit_operands(operands: &mut [Operand], f: &mut impl FnMut(&mut Local, Use)) {
    for operand in operands {
        visit_operand(operand, f);
    }
}

fn visit_place(place: &mut crate::mir::Place, f: &mut impl FnMut(&mut Local, Use)) {
    use crate::mir::Projection;
    visit_operand(&mut place.pointer, f);
    for projection in &mut place.projections {
        if let Projection::Element(operand) | Projection::Further(operand) = projection {
            visit_operand(operand, f);
        }
    }
}

fn visit_argument(argument: &mut crate::mir::GenericArg, f: &mut impl FnMut(&mut Local, Use)) {
    use crate::mir::GenericArg;
    if let GenericArg::FromTable(operand) | GenericArg::TablePart(operand, _) = argument {
        visit_operand(operand, f);
    }
}

fn visit_callee(callee: &mut FunctionRef, f: &mut impl FnMut(&mut Local, Use)) {
    match callee {
        FunctionRef::Function(_, arguments) => arguments.iter_mut().for_each(|argument| visit_argument(argument, f)),
        FunctionRef::Method(source, _, _, extra) => {
            visit_argument(source, f);
            extra.iter_mut().for_each(|argument| visit_argument(argument, f));
        }
        FunctionRef::Indirect(operand) | FunctionRef::IndirectC(operand) => visit_operand(operand, f),
    }
}

fn visit_mask(mask: &mut crate::mir::Mask, f: &mut impl FnMut(&mut Local, Use)) {
    use crate::mir::Mask;
    match mask {
        Mask::TrueLanes(operand) | Mask::TopBits(operand) | Mask::SetBits(operand) | Mask::FirstLanes(operand) => {
            visit_operand(operand, f)
        }
    }
}

fn visit_rvalue(rvalue: &mut crate::mir::Rvalue, f: &mut impl FnMut(&mut Local, Use)) {
    use crate::mir::Rvalue;
    match rvalue {
        Rvalue::Operand(a)
        | Rvalue::Unary(_, _, a)
        | Rvalue::Cast(_, _, a)
        | Rvalue::TruncatingCast(_, _, a)
        | Rvalue::SaturatingCast(_, _, a)
        | Rvalue::BitCast(_, _, a)
        | Rvalue::RoundingCast(_, _, _, a)
        | Rvalue::ChooseBits(_, a)
        | Rvalue::Extract(a, _, _)
        | Rvalue::VariantOf(a) => visit_operand(a, f),
        Rvalue::Binary(_, _, a, b) => {
            visit_operand(a, f);
            visit_operand(b, f);
        }
        Rvalue::MulAdd(_, _, a, b, c) => {
            visit_operand(a, f);
            visit_operand(b, f);
            visit_operand(c, f);
        }
        Rvalue::Construct(_, _, operands) | Rvalue::Intrinsic(_, operands) => visit_operands(operands, f),
        Rvalue::Load(place) | Rvalue::AddressOf(place) | Rvalue::VariantAt(place) => visit_place(place, f),
        Rvalue::SizeFrom(argument) | Rvalue::AlignFrom(argument) => visit_argument(argument, f),
        Rvalue::IsSame(a, b) => {
            visit_argument(a, f);
            visit_argument(b, f);
        }
        Rvalue::FunctionPointer(callee) => visit_callee(callee, f),
        Rvalue::SizeOf(_)
        | Rvalue::AlignOf(_)
        | Rvalue::ConstValue(_)
        | Rvalue::CFunctionPointer(_)
        | Rvalue::TablePointer(_)
        | Rvalue::StaticPointer(_)
        | Rvalue::ThreadLocalPointer(_) => {}
    }
}

fn visit_vector(op: &mut crate::mir::VectorOp, f: &mut impl FnMut(&mut Local, Use)) {
    use crate::mir::VectorOp;
    match op {
        VectorOp::EachLane(rvalue) | VectorOp::AllOnesIf(rvalue) => visit_rvalue(rvalue, f),
        VectorOp::LaneIndices => {}
        VectorOp::Select(mask, a, b) | VectorOp::MaskedLoad(mask, a, b) | VectorOp::Gather(mask, a, b)
        | VectorOp::MaskedStore(mask, a, b) | VectorOp::Scatter(mask, a, b) => {
            visit_mask(mask, f);
            visit_operand(a, f);
            visit_operand(b, f);
        }
        VectorOp::Fold(_, a, b)
        | VectorOp::GetLane(a, b)
        | VectorOp::Shuffle(a, b, _)
        | VectorOp::Swizzle(_, a, b)
        | VectorOp::Sha256Rounds(a, b) => {
            visit_operand(a, f);
            visit_operand(b, f);
        }
        VectorOp::SetLane(a, b, c) | VectorOp::ShuffleBy(a, b, c) => {
            visit_operand(a, f);
            visit_operand(b, f);
            visit_operand(c, f);
        }
        VectorOp::ToBools(mask) => visit_mask(mask, f),
        VectorOp::ToBitmask(a) | VectorOp::FromArray(a) | VectorOp::ToArray(a) | VectorOp::Reinterpret(a)
        | VectorOp::Sha256Schedule(a) => visit_operand(a, f),
    }
}

fn visit_statement(statement: &mut Statement, f: &mut impl FnMut(&mut Local, Use)) {
    match statement {
        Statement::Assign(target, rvalue) => {
            visit_rvalue(rvalue, f);
            f(target, Use::Write);
        }
        Statement::Store(place, operand) => {
            visit_place(place, f);
            visit_operand(operand, f);
        }
        Statement::Vector(target, op) => {
            visit_vector(op, f);
            f(target, Use::Write);
        }
        Statement::Bulk(target, _, operands) => {
            visit_operands(operands, f);
            f(target, Use::Write);
        }
        Statement::Call(target, callee, arguments) => {
            visit_callee(callee, f);
            visit_operands(arguments, f);
            f(target, Use::Write);
        }
        Statement::ReadConstant(target, witness, _, _) => {
            visit_argument(witness, f);
            f(target, Use::Write);
        }
        Statement::WithStorage(local, _, body) => {
            f(local, Use::Write);
            visit_body(body, f);
        }
        Statement::WithWitness(table, _, _, _, body) => {
            visit_operand(table, f);
            visit_body(body, f);
        }
        Statement::Cond(test, yes, no) => {
            visit_operand(test, f);
            visit_body(yes, f);
            visit_body(no, f);
        }
        Statement::Switch(test, arms, otherwise) => {
            visit_operand(test, f);
            for arm in arms {
                visit_body(&mut arm.body, f);
            }
            visit_body(otherwise, f);
        }
        Statement::Block(body) | Statement::Loop(body) => visit_body(body, f),
        Statement::Return(operand) => visit_operand(operand, f),
        Statement::Exit(_) | Statement::Label(_) | Statement::Abort(_) | Statement::Unreachable => {}
    }
}

/// The status `rustc`'s programs exit with when `main` panics.
pub const PANIC_IN_MAIN: u8 = 101;

/// In an unwind program, what the runtime calls in place of `main`: it catches a panic that leaves
/// `main`, after every tail has run, and gives Rust's status for it, as `rustc`'s entry does.
pub fn root_text(main_name: &str) -> String {
    format!(
        "define internal i8 @rattle.root() #{attributes} personality ptr @rattle_personality {{\nstart:\n  %status = invoke i8 {main_name}() to label %returned unwind label %caught\nreturned:\n  ret i8 %status\ncaught:\n  %landed = landingpad {{ ptr, i32 }} catch ptr null\n  %exception = extractvalue {{ ptr, i32 }} %landed, 0\n  call void @rattle_caught(ptr %exception)\n  ret i8 {PANIC_IN_MAIN}\n}}\n",
        attributes = crate::emit::FUNCTION_ATTRIBUTES
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Generics, Place, Ty};

    fn call(target: Local, path: &[&str]) -> Statement {
        Statement::Call(target, FunctionRef::Function(item_id(path), Vec::new()), Vec::new())
    }

    #[test]
    fn known_functions_are_found_by_path() {
        assert_eq!(Known::of(item_id(&["core", "panicking", "unwind", "attempt"])), Some(Known::Attempt));
        assert_eq!(Known::of(item_id(&["core", "panicking", "unwind", "resume"])), Some(Known::Resume));
        assert_eq!(Known::of(item_id(&["core", "panicking", "unwind", "other"])), None);
        assert!(!Known::never_unwinds(item_id(&["core", "panicking", "unwind", "raise"])));
    }

    #[test]
    fn facts_read_sites_and_drops() {
        let mut facts = Facts::default();
        for line in ["passes 0x10", "calls 0x10 3", "site 0x10 1", "site 0x10 2 params 0,1", "drop 0x20 params 0", "drop 0x21 never"] {
            facts.add(line).unwrap();
        }
        assert!(facts.add("site 0x10").is_none());
        assert_eq!(facts.calls[&0x10], 3);
        assert_eq!(facts.sites[&0x10].len(), 2);
        assert_eq!(facts.drops[&0x20], Droppable::When(vec![0]));
    }

    #[test]
    fn a_rust_crate_passes_what_rustc_does() {
        let unsafe_fn = "barrier 0x10 unsafe-call\nbarrier 0x11 extern-c\n";
        let creator = item_id(&["app", "work"]);
        let text = format!("mode unwind\n{unsafe_fn}barrier {creator:#x} {CHECKED_COROUTINE}\n");
        let read = |text: &str, as_rust| {
            let mut facts = Facts::default();
            facts.add_crate(text, as_rust).unwrap();
            facts.as_rust
        };
        let roles = read(&text, true);
        let of_future = |path: [&str; 3]| item_id(&["app", "work", path[0], path[1], path[2]]);
        let drop = of_future(["future", "impl-Drop", "drop"]);
        assert_eq!(roles.get(&0x10), Some(&Role::Leaves));
        assert_eq!(roles.get(&0x11), None);
        assert_eq!(roles.get(&of_future(["future", "impl-Future", "poll"])), Some(&Role::LeavesPoll { drop }));
        assert_eq!(roles.get(&drop), Some(&Role::Leaves));
        assert!(!read(&text.replace(CHECKED_COROUTINE, "coroutine"), true).contains_key(&drop));
        assert!(read(&text, false).is_empty());
        assert!(read(&format!("mode library\n{unsafe_fn}"), true).is_empty());
        assert!(read(&format!("mode abort\n{unsafe_fn}"), true).is_empty());
    }

    #[test]
    fn facts_read_droppers() {
        let mut facts = Facts::default();
        for line in ["dropper 0x20 0x30 t0 w0", "dropper 0x21 0x31", "in-tail 0x40", "drop-for-copy 0x41"] {
            facts.add(line).unwrap();
        }
        assert!(facts.add("dropper 0x22 0x32 x0").is_none());
        assert_eq!(facts.droppers[&0x20], (0x30, vec![Taken::Type(0), Taken::Witness(0)]));
        assert_eq!(facts.droppers[&0x21], (0x31, Vec::new()));
        assert_eq!(facts.in_tail(), Some(0x40));
        assert_eq!(facts.by_copy, Some(0x41));
    }

    #[test]
    fn a_check_in_a_future_may_find_its_frame_first() {
        let unwound = ["core", "panicking", "unwind", "unwound"];
        let address = || Statement::Assign(4, Rvalue::AddressOf(Place { pointer: Operand::Copy(0), ty: Ty::Unit, projections: Vec::new() }));
        let stored = || Statement::Store(Place { pointer: Operand::Copy(4), ty: Ty::Unit, projections: Vec::new() }, Operand::Copy(2));
        let cond = || Statement::Cond(Operand::Copy(1), Vec::new(), Vec::new());
        let body = [call(2, &["a", "f"]), stored(), call(1, &unwound), address(), address(), cond(), address()];
        let check = check_after(&body).unwrap();
        assert_eq!((check.flag, check.deliver.is_some(), check.addresses.len(), check.len), (1, true, 2, 6));
        assert!(check_after(&[call(2, &["a", "f"]), call(1, &unwound), stored(), cond()]).is_none());
        let mut body = body.to_vec();
        erase_checks(&mut body, &mut Vec::new(), &mut HashSet::new());
        let left = [call(2, &["a", "f"]), stored(), address(), address(), address()];
        assert_eq!(format!("{body:?}"), format!("{left:?}"));
    }

    #[test]
    fn erasing_a_check_leaves_the_call() {
        let unwound = ["core", "panicking", "unwind", "unwound"];
        let resume = ["core", "panicking", "unwind", "resume"];
        let mut function = Function {
            generics: Generics::default(),
            parameters: Vec::new(),
            result: Ty::Unit,
            variables: vec![Ty::Unit, Ty::Bool, Ty::Bool],
            entry: crate::mir::Entry::Start,
            body: vec![
                Statement::Assign(2, Rvalue::Operand(Operand::Constant(Ty::Bool, 1))),
                call(0, &["a", "f"]),
                call(1, &unwound),
                Statement::Cond(Operand::Copy(1), vec![call(0, &resume), Statement::Unreachable], Vec::new()),
                Statement::Return(Operand::Copy(0)),
            ],
        };
        let mut indices = HashMap::new();
        number_calls(&function.body, &mut indices);
        assert_eq!(indices.len(), 3);
        erase(&mut function);
        assert_eq!(function.variables, vec![Ty::Unit]);
        assert_eq!(function.body.len(), 2);
    }
}
