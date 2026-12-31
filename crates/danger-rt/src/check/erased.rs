//! One explorer for every model, compiled once with this crate. A checker that uses it compiles
//! nothing but its model, so it is built in a fraction of the time. Each step then goes through a
//! table of functions, which a long search would feel.

use std::any::Any;
use std::fmt::{self, Debug};
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
use std::ops::Range;
use std::sync::OnceLock;

use super::audit::{Audited, Cell};
use super::packed::{Codec, Parts, Reader, Writer};
use super::rows::Rows;
use super::{Invariant, LeadsTo, Model, Options, Refinement, Status, Transition};
use crate::claims::Kind;
use crate::Oracle;

/// A state whose type only its model knows.
pub struct State(Box<dyn Held>);

/// SAFETY: a check moves states between threads only if the model has [`Rows`] or [`super::SendState`],
/// both of which ask that its own state is `Send`. An [`audit`] asks for that and for `Sync`.
unsafe impl Send for State {}
/// SAFETY: only an [`audit`] shares a state between threads: see above.
unsafe impl Sync for State {}

trait Held {
    fn copy(&self) -> Box<dyn Held>;
    fn same(&self, other: &dyn Held) -> bool;
    fn feed(&self, hasher: &mut dyn Hasher);
    fn show(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result;
    fn any(&self) -> &dyn Any;
    fn any_mut(&mut self) -> &mut dyn Any;
}

impl<S: Clone + Eq + Hash + Debug + 'static> Held for S {
    fn copy(&self) -> Box<dyn Held> {
        Box::new(self.clone())
    }

    fn same(&self, other: &dyn Held) -> bool {
        other.any().downcast_ref::<S>().is_some_and(|other| self == other)
    }

    fn feed(&self, mut hasher: &mut dyn Hasher) {
        self.hash(&mut hasher);
    }

    fn show(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt(f)
    }

    fn any(&self) -> &dyn Any {
        self
    }

    fn any_mut(&mut self) -> &mut dyn Any {
        self
    }
}

impl State {
    fn of<S: Clone + Eq + Hash + Debug + 'static>(state: S) -> Self {
        State(Box::new(state))
    }

    fn get<S: 'static>(&self) -> &S {
        self.0.any().downcast_ref().expect("a process checks one model")
    }
}

impl Clone for State {
    fn clone(&self) -> Self {
        State(self.0.copy())
    }
}

impl PartialEq for State {
    fn eq(&self, other: &Self) -> bool {
        self.0.same(&*other.0)
    }
}

impl Eq for State {}

impl Hash for State {
    fn hash<H: Hasher>(&self, hasher: &mut H) {
        self.0.feed(hasher);
    }
}

impl Debug for State {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.show(f)
    }
}

/// [`Model`] as a table of functions.
trait Table: Sync {
    fn init(&self) -> State;
    fn processes(&self, s: &State) -> usize;
    fn process_name(&self, pid: usize) -> String;
    fn is_daemon(&self, pid: usize) -> bool;
    fn is_fair(&self, pid: usize) -> bool;
    fn is_strong(&self, pid: usize) -> bool;
    fn is_idle(&self, pid: usize) -> bool;
    fn tick_bounds(&self) -> Vec<(String, usize)>;
    fn is_done(&self, s: &State, pid: usize) -> bool;
    fn step(&self, s: &mut State, pid: usize, oracle: &mut Oracle) -> Status;
    fn location(&self, s: &State, pid: usize) -> String;
    fn describe(&self, s: &State) -> Vec<(String, String)>;
    fn invariants(&self) -> Vec<Invariant<State>>;
    fn properties(&self) -> Vec<LeadsTo<State>>;
    fn refinements(&self) -> Vec<Box<dyn Refinement<State>>>;
    fn persistence(&self) -> Vec<Invariant<State>>;
    fn constraints(&self) -> Vec<Invariant<State>>;
    fn antecedents(&self) -> Vec<Invariant<State>>;
    fn transition_antecedents(&self) -> Vec<Transition<State>>;
    fn leaked(&self, s: &State) -> Option<String>;
    fn step_args(&self, s: &State, pid: usize, next: &State) -> Option<Vec<(String, String)>>;
    fn interchangeable(&self, s: &State) -> Vec<Range<usize>>;
    fn permute(&self, s: &State, to: &[usize]) -> State;
    fn process_key(&self, s: &State, pid: usize) -> u64;
    fn tells_apart(&self, predicate: &str) -> bool;
    fn mir_decides(&self) -> bool;
    fn stands_apart(&self, invariant: &str, pid: usize) -> bool;
    fn weak_orderings(&self) -> bool;
    fn has_normal(&self) -> bool;
    fn normalize(&self, s: State) -> State;
    fn stubborn_table(&self) -> Option<super::PorTable>;
    fn rows(&self) -> Option<Rows<State>>;
    fn can_send_state(&self) -> bool;
    fn steps(&self, s: &State, pid: usize) -> Option<Vec<State>>;
}

struct Of<M>(PhantomData<fn() -> M>);

fn predicate<S: 'static>(holds: Box<dyn Fn(&S) -> bool>) -> Box<dyn Fn(&State) -> bool> {
    Box::new(move |s| holds(s.get()))
}

fn predicates<S: 'static>(all: Vec<Invariant<S>>) -> Vec<Invariant<State>> {
    all.into_iter().map(|i| Invariant { name: i.name, holds: predicate(i.holds) }).collect()
}

struct Steps<S>(Box<dyn Refinement<S>>);

impl<S: 'static> Refinement<State> for Steps<S> {
    fn name(&self) -> &str {
        self.0.name()
    }

    fn kind(&self) -> &str {
        self.0.kind()
    }

    fn noun(&self) -> &'static str {
        self.0.noun()
    }

    fn claim(&self) -> Kind {
        self.0.claim()
    }

    fn check_init(&self, s: &State) -> Result<(), String> {
        self.0.check_init(s.get())
    }

    fn check_step(&self, from: &State, to: &State) -> Result<(), String> {
        self.0.check_step(from.get(), to.get())
    }
}

impl<M: Model<State: 'static>> Table for Of<M> {
    fn init(&self) -> State {
        State::of(M::init())
    }

    fn processes(&self, s: &State) -> usize {
        M::processes(s.get())
    }

    fn process_name(&self, pid: usize) -> String {
        M::process_name(pid)
    }

    fn is_daemon(&self, pid: usize) -> bool {
        M::is_daemon(pid)
    }

    fn is_fair(&self, pid: usize) -> bool {
        M::is_fair(pid)
    }

    fn is_strong(&self, pid: usize) -> bool {
        M::is_strong(pid)
    }

    fn is_idle(&self, pid: usize) -> bool {
        M::is_idle(pid)
    }

    fn tick_bounds(&self) -> Vec<(String, usize)> {
        M::tick_bounds()
    }

    fn is_done(&self, s: &State, pid: usize) -> bool {
        M::is_done(s.get(), pid)
    }

    fn step(&self, s: &mut State, pid: usize, oracle: &mut Oracle) -> Status {
        M::step(s.0.any_mut().downcast_mut().expect("a process checks one model"), pid, oracle)
    }

    fn location(&self, s: &State, pid: usize) -> String {
        M::location(s.get(), pid)
    }

    fn describe(&self, s: &State) -> Vec<(String, String)> {
        M::describe(s.get())
    }

    fn invariants(&self) -> Vec<Invariant<State>> {
        predicates(M::invariants())
    }

    fn properties(&self) -> Vec<LeadsTo<State>> {
        M::properties().into_iter().map(|l| LeadsTo { name: l.name, p: predicate(l.p), q: predicate(l.q), within: l.within }).collect()
    }

    fn refinements(&self) -> Vec<Box<dyn Refinement<State>>> {
        M::refinements().into_iter().map(|r| Box::new(Steps(r)) as _).collect()
    }

    fn persistence(&self) -> Vec<Invariant<State>> {
        predicates(M::persistence())
    }

    fn constraints(&self) -> Vec<Invariant<State>> {
        predicates(M::constraints())
    }

    fn antecedents(&self) -> Vec<Invariant<State>> {
        predicates(M::antecedents())
    }

    fn transition_antecedents(&self) -> Vec<Transition<State>> {
        M::transition_antecedents()
            .into_iter()
            .map(|t| Transition {
                name: t.name,
                holds: Box::new(move |from: &State, to: &State| (t.holds)(from.get(), to.get())),
            })
            .collect()
    }

    fn leaked(&self, s: &State) -> Option<String> {
        M::leaked(s.get())
    }

    fn step_args(&self, s: &State, pid: usize, next: &State) -> Option<Vec<(String, String)>> {
        M::step_args(s.get(), pid, next.get())
    }

    fn interchangeable(&self, s: &State) -> Vec<Range<usize>> {
        M::interchangeable(s.get())
    }

    fn permute(&self, s: &State, to: &[usize]) -> State {
        State::of(M::permute(s.get(), to))
    }

    fn process_key(&self, s: &State, pid: usize) -> u64 {
        M::process_key(s.get(), pid)
    }

    fn tells_apart(&self, predicate: &str) -> bool {
        M::tells_apart(predicate)
    }

    fn mir_decides(&self) -> bool {
        M::mir_decides()
    }
    fn stands_apart(&self, invariant: &str, pid: usize) -> bool {
        M::stands_apart(invariant, pid)
    }

    fn weak_orderings(&self) -> bool {
        M::weak_orderings()
    }

    fn has_normal(&self) -> bool {
        M::has_normal()
    }

    fn normalize(&self, s: State) -> State {
        State::of(M::normalize(s.get::<M::State>().clone()))
    }

    fn stubborn_table(&self) -> Option<super::PorTable> {
        M::stubborn_table()
    }

    fn steps(&self, s: &State, pid: usize) -> Option<Vec<State>> {
        Some(M::steps(s.get(), pid)?.into_iter().map(State::of).collect())
    }

    fn rows(&self) -> Option<Rows<State>> {
        M::rows()?;
        Some(Rows::through(
            |s, out| M::rows().expect("it has rows").put(s.get(), out),
            |words| M::rows()?.take(words).map(State::of),
        ))
    }

    fn can_send_state(&self) -> bool {
        M::send_state().is_some() || M::rows().is_some()
    }
}

static TABLE: OnceLock<&'static dyn Table> = OnceLock::new();

fn table() -> &'static dyn Table {
    *TABLE.get().expect("`check` names the model first")
}

/// The model that [`TABLE`] holds. It keeps no packed snapshots, whose loss costs a replay and
/// changes no answer.
struct Named;

impl Model for Named {
    type State = State;

    fn init() -> State {
        table().init()
    }

    fn processes(s: &State) -> usize {
        table().processes(s)
    }

    fn process_name(pid: usize) -> String {
        table().process_name(pid)
    }

    fn is_daemon(pid: usize) -> bool {
        table().is_daemon(pid)
    }

    fn is_fair(pid: usize) -> bool {
        table().is_fair(pid)
    }

    fn is_strong(pid: usize) -> bool {
        table().is_strong(pid)
    }

    fn is_idle(pid: usize) -> bool {
        table().is_idle(pid)
    }

    fn tick_bounds() -> Vec<(String, usize)> {
        table().tick_bounds()
    }

    fn is_done(s: &State, pid: usize) -> bool {
        table().is_done(s, pid)
    }

    fn step(s: &mut State, pid: usize, oracle: &mut Oracle) -> Status {
        table().step(s, pid, oracle)
    }

    fn location(s: &State, pid: usize) -> String {
        table().location(s, pid)
    }

    fn describe(s: &State) -> Vec<(String, String)> {
        table().describe(s)
    }

    fn invariants() -> Vec<Invariant<State>> {
        table().invariants()
    }

    fn properties() -> Vec<LeadsTo<State>> {
        table().properties()
    }

    fn refinements() -> Vec<Box<dyn Refinement<State>>> {
        table().refinements()
    }

    fn persistence() -> Vec<Invariant<State>> {
        table().persistence()
    }

    fn constraints() -> Vec<Invariant<State>> {
        table().constraints()
    }

    fn antecedents() -> Vec<Invariant<State>> {
        table().antecedents()
    }

    fn transition_antecedents() -> Vec<Transition<State>> {
        table().transition_antecedents()
    }

    fn leaked(s: &State) -> Option<String> {
        table().leaked(s)
    }

    fn step_args(s: &State, pid: usize, next: &State) -> Option<Vec<(String, String)>> {
        table().step_args(s, pid, next)
    }

    fn interchangeable(s: &State) -> Vec<Range<usize>> {
        table().interchangeable(s)
    }

    fn permute(s: &State, to: &[usize]) -> State {
        table().permute(s, to)
    }

    fn process_key(s: &State, pid: usize) -> u64 {
        table().process_key(s, pid)
    }

    fn tells_apart(predicate: &str) -> bool {
        table().tells_apart(predicate)
    }

    fn mir_decides() -> bool {
        table().mir_decides()
    }
    fn stands_apart(invariant: &str, pid: usize) -> bool {
        table().stands_apart(invariant, pid)
    }

    fn weak_orderings() -> bool {
        table().weak_orderings()
    }

    fn has_normal() -> bool {
        table().has_normal()
    }

    fn normalize(s: State) -> State {
        table().normalize(s)
    }

    fn stubborn_table() -> Option<super::PorTable> {
        table().stubborn_table()
    }

    fn steps(s: &State, pid: usize) -> Option<Vec<State>> {
        table().steps(s, pid)
    }

    fn rows() -> Option<Rows<State>> {
        table().rows()
    }

    fn send_state() -> Option<super::SendState<State>> {
        table().can_send_state().then(super::SendState::erased)
    }
}

/// [`super::check`] with the explorer that this crate already holds.
pub fn check<M: Model<State: 'static> + 'static>(name: &str, options: Options) {
    let _ = TABLE.set(Box::leak(Box::new(Of::<M>(PhantomData))));
    explore(name, options);
}

#[inline(never)]
fn explore(name: &str, options: Options) {
    super::check::<Named>(name, options);
}

/// [`Audited`] as a table of functions.
trait AuditTable: Sync {
    fn breaks(&self) -> u32;
    fn claim(&self, number: u32) -> Option<&'static str>;
    fn weaker(&self, number: u32) -> Option<u64>;
    fn view(&self, s: &State, pid: usize, h: &mut dyn Hasher) -> Option<()>;
    fn place(&self, s: &State, pid: usize, h: &mut dyn Hasher);
    fn retry(&self, s: &State, pid: usize) -> u32;
    fn memory(&self, s: &State, h: &mut dyn Hasher);
    fn mail(&self, s: &State, h: &mut dyn Hasher);
    fn labels(&self, s: &State, pid: usize) -> u64;
    fn bytes(&self, s: &State) -> usize;
    fn label_names(&self, pid: usize) -> Vec<&'static str>;
    fn cells(&self, s: &State) -> Vec<Cell>;
    fn values(&self, s: &State, out: &mut Vec<i64>);
    fn params(&self) -> Vec<(&'static str, &'static str, i64)>;
    fn parts(&self) -> Option<Box<dyn Parts<State>>>;
}

impl<M: Audited<State: 'static>> AuditTable for Of<M> {
    fn breaks(&self) -> u32 {
        M::breaks()
    }

    fn claim(&self, number: u32) -> Option<&'static str> {
        M::claim(number)
    }

    fn weaker(&self, number: u32) -> Option<u64> {
        M::weaker(number)
    }

    fn view(&self, s: &State, pid: usize, mut h: &mut dyn Hasher) -> Option<()> {
        M::view(s.get(), pid, &mut h)
    }

    fn place(&self, s: &State, pid: usize, mut h: &mut dyn Hasher) {
        M::place(s.get(), pid, &mut h);
    }

    fn retry(&self, s: &State, pid: usize) -> u32 {
        M::retry(s.get(), pid)
    }

    fn memory(&self, s: &State, mut h: &mut dyn Hasher) {
        M::memory(s.get(), &mut h);
    }

    fn mail(&self, s: &State, mut h: &mut dyn Hasher) {
        M::mail(s.get(), &mut h);
    }

    fn labels(&self, s: &State, pid: usize) -> u64 {
        M::labels(s.get(), pid)
    }

    fn bytes(&self, s: &State) -> usize {
        M::bytes(s.get())
    }

    fn label_names(&self, pid: usize) -> Vec<&'static str> {
        M::label_names(pid)
    }

    fn cells(&self, s: &State) -> Vec<Cell> {
        M::cells(s.get())
    }

    fn values(&self, s: &State, out: &mut Vec<i64>) {
        M::values(s.get(), out);
    }

    fn params(&self) -> Vec<(&'static str, &'static str, i64)> {
        M::params()
    }

    fn parts(&self) -> Option<Box<dyn Parts<State>>> {
        Some(Box::new(Within(M::parts()?)))
    }
}

/// The components of the state that a [`State`] holds.
struct Within<S>(Box<dyn Parts<S>>);

impl<S> Clone for Within<S> {
    fn clone(&self) -> Self {
        Within(self.0.over())
    }
}

impl<S: Clone + Eq + Hash + Debug + 'static> Codec<State> for Within<S> {
    fn pack(&mut self, state: &State, out: &mut Writer<'_>) -> Option<()> {
        self.0.pack(state.get(), out)
    }

    fn unpack(&self, input: &mut Reader<'_>) -> Option<State> {
        self.0.unpack(input).map(State::of)
    }

    fn matches(&self, input: &mut Reader<'_>, state: &State) -> Option<bool> {
        self.0.matches(input, state.get())
    }

    fn settle(&mut self) {
        self.0.settle();
    }
}

static AUDIT: OnceLock<&'static dyn AuditTable> = OnceLock::new();

fn audited() -> &'static dyn AuditTable {
    *AUDIT.get().expect("`audit` names the model first")
}

impl Audited for Named {
    fn breaks() -> u32 {
        audited().breaks()
    }

    fn claim(number: u32) -> Option<&'static str> {
        audited().claim(number)
    }

    fn weaker(number: u32) -> Option<u64> {
        audited().weaker(number)
    }

    fn view<H: Hasher>(s: &State, pid: usize, h: &mut H) -> Option<()> {
        audited().view(s, pid, h)
    }

    fn place<H: Hasher>(s: &State, pid: usize, h: &mut H) {
        audited().place(s, pid, h);
    }

    fn retry(s: &State, pid: usize) -> u32 {
        audited().retry(s, pid)
    }

    fn memory<H: Hasher>(s: &State, h: &mut H) {
        audited().memory(s, h);
    }

    fn mail<H: Hasher>(s: &State, h: &mut H) {
        audited().mail(s, h);
    }

    fn labels(s: &State, pid: usize) -> u64 {
        audited().labels(s, pid)
    }

    fn bytes(s: &State) -> usize {
        audited().bytes(s)
    }

    fn label_names(pid: usize) -> Vec<&'static str> {
        audited().label_names(pid)
    }

    fn cells(s: &State) -> Vec<Cell> {
        audited().cells(s)
    }

    fn values(s: &State, out: &mut Vec<i64>) {
        audited().values(s, out);
    }

    fn params() -> Vec<(&'static str, &'static str, i64)> {
        audited().params()
    }

    fn parts() -> Option<Box<dyn Parts<State>>> {
        audited().parts()
    }
}

/// [`super::audit::run`] with the explorer that this crate already holds.
pub fn audit<M: Audited<State: Send + Sync + 'static> + 'static>() {
    let _ = TABLE.set(Box::leak(Box::new(Of::<M>(PhantomData))));
    let _ = AUDIT.set(Box::leak(Box::new(Of::<M>(PhantomData))));
    explore_breaks();
}

#[inline(never)]
fn explore_breaks() {
    super::audit::run::<Named>();
}
