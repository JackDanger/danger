//! One explorer for every model, compiled once with this crate. A checker that uses it compiles
//! nothing but its model, so it is built in a fraction of the time. Each step then goes through a
//! table of functions, which a long search would feel.

use std::any::Any;
use std::fmt::{self, Debug};
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
use std::ops::Range;
use std::sync::OnceLock;

use super::{Invariant, LeadsTo, Model, Options, Refinement, Status};
use crate::claims::Kind;
use crate::Oracle;

/// A state whose type only its model knows.
pub struct State(Box<dyn Held>);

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
    fn leaked(&self, s: &State) -> Option<String>;
    fn interchangeable(&self, s: &State) -> Vec<Range<usize>>;
    fn permute(&self, s: &State, to: &[usize]) -> State;
    fn process_key(&self, s: &State, pid: usize) -> u64;
    fn tells_apart(&self, predicate: &str) -> bool;
    fn mir_decides(&self) -> bool;
    fn stands_apart(&self, invariant: &str, pid: usize) -> bool;
    fn weak_orderings(&self) -> bool;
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

    fn leaked(&self, s: &State) -> Option<String> {
        M::leaked(s.get())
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

    fn leaked(s: &State) -> Option<String> {
        table().leaked(s)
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
}

/// [`super::check`] with the explorer that this crate already holds.
pub fn check<M: Model<State: 'static> + 'static>(name: &str, options: Options) {
    let _ = TABLE.set(&Of::<M>(PhantomData));
    explore(name, options);
}

#[inline(never)]
fn explore(name: &str, options: Options) {
    super::check::<Named>(name, options);
}
