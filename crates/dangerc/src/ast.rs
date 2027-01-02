use crate::diag::{Error, Result};
use crate::lexer::Token;
use crate::rename::{leaves, Leaves};

pub type Tokens = Vec<Token>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Only {
    Model,
    Native,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Deprecation {
    pub line: u32,
    pub old: String,
    pub replacement: String,
    pub message: String,
}

#[derive(Debug, Clone, Default)]
pub struct Program {
    pub rust_items: Vec<RustItem>,
    /// Calls the local explorer and the native build cannot follow; the MIR explorer still can.
    pub not_inlined: Vec<Error>,
    pub shared: Vec<Shared>,
    pub auxes: Vec<AuxGlobal>,
    pub params: Vec<Param>,
    /// Params that a proof holds at the model's value, since they choose which dormant processes
    /// start (src/formal/dormant.rs). Empty but for a proof.
    pub held: Vec<String>,
    /// For a proof, each dormant process that a `start` of a single process runs at the model's values, and
    /// that process: the started one takes its first step only after its starter has run the `start`, whose
    /// place is kept as an empty block with the source `start NAME` (src/formal/dormant.rs).
    pub gated: std::collections::BTreeMap<String, String>,
    pub variants: Vec<Variant>,
    pub procs: Vec<Proc>,
    pub invariants: Vec<Invariant>,
    pub transitions: Vec<Invariant>,
    /// Named helper predicates (`lemma NAME: <pred>;`) the induction reads as
    /// assumptions, proved first in declaration order.
    pub lemmas: Vec<Invariant>,
    pub properties: Vec<Property>,
    /// The `leads_to` guarantees of the components the file uses, named `__dgc_rely_COMPONENT_NAME`
    /// (src/component.rs): the search takes them of every run, and no command checks, proves or lists them.
    pub relied: Vec<Property>,
    /// `property NAME: W overtaken by E at most Y until D;`, lowered to the aux words of [`Overtake`] and
    /// the invariant `NAME`, which the explorer checks and the prover proves as any other.
    pub overtakes: Vec<Overtake>,
    pub fairness: Vec<FairItem>,
    pub specs: Vec<Spec>,
    /// `effect NAME(..) -> R by SPEC.ACTION;`, already written as items and statements (src/parser/effects.rs).
    pub effects: Vec<Effect>,
    pub refinements: Vec<Refines>,
    /// `refines TARGET from SOURCE { .. }`: a spec that refines another spec, checked with `--spec SOURCE`.
    pub spec_refinements: Vec<Refines>,
    /// `abstract SPEC(param: Type) { var: expr, .. }`: concrete-to-model mapping for `danger replay`.
    pub abstractions: Vec<Abstraction>,
    pub monitors: Vec<Monitor>,
    pub models: Vec<ModelConfig>,
    pub expectations: Vec<Expectation>,
    pub acceptances: Vec<Acceptance>,
    /// `#![panic(unwind)]`: a panic unwinds, and only the fork's explorer judges what a caught one does.
    pub unwinds: bool,
    /// [`crate::moments::place`] has decided where each `send` stands. What is proved of a program
    /// before that says nothing of its runs.
    pub placed: bool,
    /// What `--try` says of the program. The steps show it as they show what a claim asks about.
    pub told: Vec<Tokens>,
    /// [`crate::moments::defer`] has made each release of a lock and each message a step of its own.
    pub fine: bool,
    /// [`crate::moments::part`] has made steps of what a promise to an answer must not miss.
    pub fair: bool,
    /// Each word is read and written in one order, whatever ordering an access names. Only the prover
    /// sets this, on a copy with a claim that no two such accesses race.
    pub in_order: bool,
    /// Rely-guarantee contracts (`requires` / `guarantees`).
    pub contracts: Vec<Contract>,
    /// Drift-resistant model-to-Rust bindings (`binds "path::item";`).
    pub bindings: Vec<RustBinding>,
    /// `restarts N [keeps NAME, ..];` (src/parser/restarts.rs).
    pub restarts: Option<Restarts>,
    /// `cell`, `anchor` and `captures`, for `danger host --header` (src/parser/cells.rs).
    pub emitted: crate::parser::cells::Emitted,
    /// The `idle` procs, such as the model clock: each moves only when no fair process that is not
    /// idle can (src/parser/host.rs, docs/host.md).
    pub idle: std::collections::BTreeSet<String>,
    /// Recovery blocks for crash-consistency analysis (`recovery { .. }`).
    pub recoveries: Vec<RecoveryBlock>,
    /// Explicit stratification of invariants (`local` vs `assumed`).
    pub invariant_scopes: Vec<(String, InvariantScope)>,
    /// `record NAME packs TYPE { .. }` layouts. Their functions are among `rust_items` already.
    pub records: Vec<crate::records::Record>,
    /// `codes NAME: TYPE { A = 0, .. }`: families of unique integer codes.
    pub codes: Vec<crate::codes::Codes>,
    /// `names NAME: TYPE as PREFIX { a, b }`: ordered string tables. Their constants are among `rust_items`.
    pub names: Vec<crate::names::Names>,
    /// `shape NAME: T = MODEL prod PROD;`: each name, with the tokens of its production bound. The
    /// constant itself is among `rust_items`.
    pub shapes: Vec<(String, Tokens)>,
    /// `cover NAME: EXPR;`: states that some run should reach. A check reports which it reached.
    pub covers: Vec<Invariant>,
    /// `coverage NAME for p in A..B { .. }`: which `cover` goals each kind of model must reach.
    pub coverages: Vec<crate::coverage::Matrix>,
    /// `covers "ID"` on a claim: the requirements of a Markdown file it stands for (src/requirements.rs).
    pub requirements: Vec<crate::requirements::Covers>,
    /// Deprecated constructs encountered while parsing this file.
    pub deprecations: Vec<Deprecation>,
    /// What the `shared` locks say of their discipline beyond a level: `ascending`, `held across`,
    /// `Semaphore`, `#[host(..)]` (src/discipline.rs).
    pub discipline: crate::discipline::Discipline,
}

impl Program {
    /// The program as one build sees it: items and processes marked for the other build are gone.
    pub fn for_build(&self, build: Only) -> Program {
        let mut program = self.only(build);
        if build == Only::Model {
            crate::moments::place(&mut program, crate::moments::Lemmas::Seen);
        }
        program
    }

    /// The program with `facts` that its steps must show too. It says so before the steps are decided.
    pub fn told<'f>(&self, facts: impl IntoIterator<Item = &'f Tokens>) -> Program {
        Program { told: facts.into_iter().cloned().collect(), ..self.clone() }
    }

    /// The model program with the steps that a search of it takes, which judges no lemma.
    pub fn for_search(&self) -> Program {
        let mut program = self.only(Only::Model);
        crate::moments::place(&mut program, crate::moments::Lemmas::Unread);
        program
    }

    /// What of the program a model build has, before its steps are decided.
    pub fn for_model(&self) -> Program {
        self.only(Only::Model)
    }

    fn only(&self, build: Only) -> Program {
        let mut program = self.clone();
        program.rust_items.retain(|i| i.only.is_none_or(|only| only == build));
        program.procs.retain(|p| p.only.is_none_or(|only| only == build));
        program
    }

    /// Sets each `param` that the `model` block `name` names (the unnamed block when `None`) to the
    /// block's value, and returns the block's constraints. Only the model build calls this.
    pub fn apply_model(&mut self, name: Option<&str>) -> Result<Vec<Tokens>> {
        let config = match name {
            Some(name) => Some(
                self.models
                    .iter()
                    .find(|m| m.name.as_deref() == Some(name))
                    .ok_or_else(|| Error::at(0, format!("no `model {name} {{ .. }}` block")))?,
            ),
            None => self.models.iter().find(|m| m.name.is_none()),
        };
        let Some(config) = config.cloned() else { return Ok(Vec::new()) };
        for (name, value) in &config.values {
            let param = self.params.iter_mut().find(|p| p.name == *name).ok_or_else(|| {
                Error::at(config.line, format!("`model` sets `{name}`, which is not a `param`: only a param may differ in a model"))
            })?;
            param.value = value.clone();
        }
        Ok(config.constraints)
    }

    /// Refuses a program that calls a function with operations in it that could not be inlined.
    pub fn check_inlined(&self) -> Result<()> {
        self.not_inlined.first().map_or(Ok(()), |e| Err(e.clone()))
    }

    /// Returns an iterator over ordinary Rust `fn` items that carry at least one functional
    /// contract attribute (`#[requires]`, `#[ensures]`, or `#[decreases]`).
    pub fn contracted_fns(&self) -> impl Iterator<Item = &RustItem> {
        self.rust_items.iter().filter(|i| i.keyword == "fn" && !i.contract.is_empty())
    }

    /// Returns the name of an ordinary Rust `fn` in this `.dg` file that uses Danger
    /// operations (`load`/`store`/`fetch`/`cas`/`lock` on a `shared` item, or an `aux { ... }`
    /// block). The Rattle fork's MIR pipeline lowers and checks the function itself, for every
    /// caller; the local explorer checks only the calls that a process makes.
    pub fn requires_mir_explorer(&self) -> Option<String> {
        let shared_names: std::collections::HashSet<&str> =
            self.shared.iter().map(|s| s.name.as_str()).collect();
        for item in &self.rust_items {
            if item.keyword != "fn" {
                continue;
            }
            let body = &item.body;
            for i in 0..body.len() {
                let text = body[i].text.as_str();
                if text == "aux" && body.get(i + 1).is_some_and(|t| t.is("{")) {
                    return Some(item.name.clone().unwrap_or_else(|| "<fn>".to_owned()));
                }
                if matches!(text, "load" | "store" | "fetch" | "cas" | "lock") {
                    let mut j = i + 1;
                    if body.get(j).is_some_and(|t| t.is("@")) {
                        j += 2;
                    }
                    if body.get(j).is_some_and(|t| shared_names.contains(t.text.as_str())) {
                        return Some(item.name.clone().unwrap_or_else(|| "<fn>".to_owned()));
                    }
                }
            }
        }
        None
    }
}

/// A single `#[requires(EXPR)]` or `#[decreases(EXPR)]` clause on a function.
#[derive(Debug, Clone)]
pub struct ContractClause {
    pub expr: Tokens,
    pub line: u32,
}

/// A single `#[ensures(EXPR)]` or `#[ensures(|ret| EXPR)]` clause on a function.
#[derive(Debug, Clone)]
pub struct EnsuresClause {
    /// Binder name for the return value (`"result"` by default, or `ret` from `|ret| EXPR`).
    pub ret: String,
    pub expr: Tokens,
    pub line: u32,
}

/// A `#[antt_proof("path/to/File.antt::theorem_name")]` fallback proof certificate
/// attached to a contracted function whose body cannot be lowered to SMT (e.g. `unsafe`,
/// raw pointers, or `Vec`/`Box` heap operations).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AnttProofRef {
    pub path: String,
    pub theorem: String,
    pub line: u32,
}

/// Automated SMT-backed functional contract attached to an ordinary Rust/Danger `fn` item.
#[derive(Debug, Clone, Default)]
pub struct FnContract {
    pub requires: Vec<ContractClause>,
    pub ensures: Vec<EnsuresClause>,
    pub decreases: Vec<ContractClause>,
    pub fresh: Vec<(String, u32)>,
    pub antt_proof: Option<AnttProofRef>,
}

impl FnContract {
    pub fn is_empty(&self) -> bool {
        self.requires.is_empty()
            && self.ensures.is_empty()
            && self.decreases.is_empty()
            && self.fresh.is_empty()
            && self.antt_proof.is_none()
    }
}

#[derive(Debug, Clone)]
pub struct RustItem {
    pub module_source: Option<String>,
    pub attrs: Tokens,
    pub body: Tokens,
    pub only: Option<Only>,
    pub keyword: String,
    pub name: Option<String>,
    /// Whether each call is inlined into its process, so the generated Rust omits the function.
    pub inlined: bool,
    /// Per-function functional contract (`#[requires]` / `#[ensures]` / `#[decreases]`), stripped
    /// from emitted Rust so native/release builds pay zero runtime cost.
    pub contract: FnContract,
}

#[derive(Debug, Clone)]
pub enum SharedKind {
    Atomic { prim: String },
    AtomicArray { prim: String, len: Tokens },
    /// A lock around a value, or with `len` an array of them.
    Mutex { inner: Tokens, len: Option<Tokens> },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvariantScope {
    Local,
    Assumed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractKind {
    Requires,
    Guarantees,
}

/// Top-level rely-guarantee contract (`requires NAME: EXPR;` / `guarantees NAME: EXPR;`).
#[derive(Debug, Clone)]
pub struct Contract {
    pub kind: ContractKind,
    pub name: String,
    pub expr: Tokens,
    pub line: u32,
}

/// Drift-resistant binding from a `.dg` model to a Rust item (`binds "src/file.rs::Item";`).
#[derive(Debug, Clone)]
pub struct RustBinding {
    pub target: String,
    pub line: u32,
}

/// Crash-recovery block (`recovery { .. }`) for durability analysis.
#[derive(Debug, Clone)]
pub struct RecoveryBlock {
    pub body: Tokens,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub struct Shared {
    pub name: String,
    pub ty: Tokens,
    pub kind: SharedKind,
    pub init: Tokens,
    pub level: Option<u32>,
    pub align: Option<u32>,
    pub havoc: bool,
    pub durable: bool,
    pub line: u32,
}

impl Shared {
    /// Whether `init` is a closure from index to element, `|k| ..`, rather than an array value.
    pub fn init_by_index(&self) -> bool {
        self.init.first().is_some_and(|t| t.is("|"))
    }
}

/// `aux NAME: T = INIT;`: state that only the model runs.
#[derive(Debug, Clone)]
pub struct AuxGlobal {
    pub name: String,
    pub ty: Tokens,
    pub init: Tokens,
    pub line: u32,
}

/// `param NAME: T = V;`: a constant natively, and a value a `model` block may override.
#[derive(Debug, Clone)]
pub struct Param {
    pub name: String,
    pub ty: Tokens,
    pub value: Tokens,
    pub line: u32,
}

/// `variant NAME;`: a `bool` that is `false` unless an `expect` or `--variant` selects it.
#[derive(Debug, Clone)]
pub struct Variant {
    pub name: String,
    pub line: u32,
}

/// GPU execution domain placement for a process (`#[cta(N)]`, `#[workgroup(N)]`,
/// `#[queue_family(N)]`, `#[gpu(N)]`, `#[device(N)]`), matching `PtxScopes.antt`
/// (`cta_of`, `gpu_of`) and `SpirvMemory.antt` (`wg_of`, `qf_of`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct GpuDomain {
    pub cta_or_wg: Option<u32>,
    pub queue_family: Option<u32>,
    pub gpu_or_device: Option<u32>,
}

/// GPU memory synchronization scope (`PtxScopes.antt` / `SpirvMemory.antt`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MemScope {
    Cta,
    Workgroup,
    QueueFamily,
    Gpu,
    Device,
    Sys,
}

impl MemScope {
    pub fn parse(word: &str) -> Option<Self> {
        Some(match word {
            "cta" => Self::Cta,
            "workgroup" | "wg" => Self::Workgroup,
            "queue_family" | "qf" => Self::QueueFamily,
            "gpu" | "gl" => Self::Gpu,
            "device" | "dev" => Self::Device,
            "sys" | "system" => Self::Sys,
            _ => return None,
        })
    }

    pub fn word(self) -> &'static str {
        match self {
            Self::Cta => "cta",
            Self::Workgroup => "workgroup",
            Self::QueueFamily => "queue_family",
            Self::Gpu => "gpu",
            Self::Device => "device",
            Self::Sys => "sys",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Proc {
    pub name: String,
    pub index: Option<(String, Tokens, Tokens)>,
    pub daemon: bool,
    pub unfair: bool,
    pub dormant: bool,
    pub total: bool,
    /// `#[may_panic]`: a panic that reaches its root ends it in `panicked`, not in a violation.
    pub may_panic: bool,
    /// `#[environment]` on an `unfair` proc: the world outside, which may stop between its steps but
    /// not inside one, so each lock it takes it releases in the same step.
    pub environment: bool,
    /// Optional GPU scope domain placement (`#[cta(N)]`, `#[workgroup(N)]`, `#[gpu(N)]`, etc.).
    pub gpu_domain: Option<GpuDomain>,
    pub mailbox: Option<Mailbox>,
    pub only: Option<Only>,
    pub body: Vec<Stmt>,
    pub hot_states: Vec<u32>,
    pub line: u32,
}

/// `mailbox<M, reply R>(disciplines)`: what a process receives, and how its network behaves.
#[derive(Debug, Clone, Default)]
pub struct Mailbox {
    pub message: Tokens,
    pub reply: Option<Tokens>,
    pub unordered: bool,
    pub lossy: bool,
    pub duplicating: bool,
}

#[derive(Debug, Clone)]
pub struct Invariant {
    pub name: String,
    pub expr: Tokens,
    /// `invariant [a, !b] NAME: ..;`: the variants that must be on, or off, for the claim to be made.
    /// `expr` says so too, so an engine that does not look here judges no more than is claimed.
    pub when: Vec<(String, bool)>,
    /// `lemma NAME by a, b: ..;`: the only claims that its proof may use beside itself, and none for
    /// `by ()`. The claim says the same without them.
    pub by: Option<Vec<String>>,
    /// `lemma NAME self: pre all: ..;`: how much of the invariant set the pre-state of the claim's
    /// consecution carries, said explicitly.
    pub pre: PreScope,
}

/// The pre-state scope of a claim's consecution. `Declared` (the default): the claim's own
/// conjuncts and the claims its proof declares (the lemmas above it, or those its `by` names).
/// `All` (`self: pre all`): the whole invariant and lemma set, which `--only` assumes at both
/// endpoints in any case (F6.10); the pragma says so in the source, for a lemma that may not
/// silently rest on the lemmas declared after it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PreScope {
    #[default]
    Declared,
    All,
}

impl Invariant {
    /// Whether the claim is made when these variants are on.
    pub fn claimed(&self, on: &[String]) -> bool {
        self.when.iter().all(|(variant, wanted)| on.contains(variant) == *wanted)
    }
}

#[derive(Debug, Clone)]
pub enum Temporal {
    LeadsTo { p: Tokens, q: Tokens },
    AlwaysEventually { p: Tokens },
    Eventually { p: Tokens },
    EventuallyAlways { p: Tokens },
    /// `FORMULA within STEPS`, for a formula that promises one state.
    Within { formula: Box<Temporal>, steps: Tokens },
    /// `FORMULA within TICKS ticks`: at most so many steps of the `idle` procs, the clock's ticks,
    /// pass before the goal holds. Checked by `danger check` only (docs/host.md).
    WithinTicks { formula: Box<Temporal>, ticks: Tokens },
}

impl Temporal {
    /// The predicates over states, with the goal last.
    pub fn parts(&self) -> Vec<&Tokens> {
        match self {
            Temporal::LeadsTo { p, q } => vec![p, q],
            Temporal::AlwaysEventually { p } | Temporal::Eventually { p } | Temporal::EventuallyAlways { p } => vec![p],
            Temporal::Within { formula, .. } | Temporal::WithinTicks { formula, .. } => formula.parts(),
        }
    }

    pub fn parts_mut(&mut self) -> Vec<&mut Tokens> {
        match self {
            Temporal::LeadsTo { p, q } => vec![p, q],
            Temporal::AlwaysEventually { p } | Temporal::Eventually { p } | Temporal::EventuallyAlways { p } => vec![p],
            Temporal::Within { formula, .. } | Temporal::WithinTicks { formula, .. } => formula.parts_mut(),
        }
    }

    pub fn goal(&self) -> &Tokens {
        self.parts().pop().expect("every formula has a goal")
    }
}

#[derive(Debug, Clone)]
pub struct Property {
    pub name: String,
    pub forall: Option<(String, Tokens)>,
    pub formula: Temporal,
    /// `decreases E1, E2, ..`: a lexicographic measure of what is left to do, unsigned integers over the state,
    /// that the prover checks before it looks for one of its own.
    pub decreases: Vec<Tokens>,
}

impl Property {
    /// The expressions over states that it says: the predicates of its formula, then its measure.
    pub fn exprs_mut(&mut self) -> Vec<&mut Tokens> {
        let mut all = self.formula.parts_mut();
        all.extend(self.decreases.iter_mut());
        all
    }

    pub fn exprs(&self) -> Vec<&Tokens> {
        let mut all = self.formula.parts();
        all.extend(self.decreases.iter());
        all
    }
}

/// `property NAME: W overtaken by E at most Y until D;`: while a waiter waits, from a state where `W` holds
/// until one where `D` does, `E` becomes true at most `Y` times.
///
/// The count is kept in the aux words [`Overtake::count`] and [`Overtake::on`], which every step of every
/// process updates from the states before and after it, `s` and `t`:
///
/// ```text
/// waiting(s) = on(s) || (W(s) && !D(s))
/// on(t)      = !D(t) && (waiting(s) || W(t))
/// count(t)   = D(t) ? 0 : !waiting(s) ? 0 : count(s) + (waiting(s) && !E(s) && E(t) && count(s) <= Y)
/// ```
///
/// and the claim is `invariant NAME: count <= Y`. The count stops at `Y + 1`, which is already a
/// violation, so a search of a model whose runs overtake for ever still ends.
#[derive(Debug, Clone)]
pub struct Overtake {
    pub name: String,
    pub waits: Tokens,
    pub by: Tokens,
    pub most: Tokens,
    pub until: Tokens,
    pub line: u32,
}

impl Overtake {
    /// The aux word that counts how often `E` became true while the waiter waits.
    pub fn count(&self) -> String {
        format!("__dg_over_{}", self.name)
    }

    /// The aux flag that says the waiter waits.
    pub fn on(&self) -> String {
        format!("__dg_over_{}_on", self.name)
    }

    /// The predicates that the steps read, and the bound.
    pub fn parts(&self) -> [&Tokens; 4] {
        [&self.waits, &self.by, &self.until, &self.most]
    }

    pub fn parts_mut(&mut self) -> [&mut Tokens; 4] {
        [&mut self.waits, &mut self.by, &mut self.until, &mut self.most]
    }
}

/// `fair weak|strong PROC[k];`: fairness on a process set or one member.
#[derive(Debug, Clone)]
pub struct FairItem {
    pub strength: Fairness,
    pub proc: String,
    pub member: Option<Tokens>,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub struct Var {
    pub name: String,
    pub ty: Tokens,
    pub init: Tokens,
}

#[derive(Debug, Clone)]
pub struct Action {
    pub name: String,
    pub fair: Option<Fairness>,
    pub params: Vec<(String, Tokens)>,
    /// The type written for each parameter, as in `action take(k: u64 in 0..N)`.
    pub types: Vec<Option<Tokens>>,
    pub guard: Option<Tokens>,
    /// `split on EXPR in DOMAIN, ..`: a hint for `danger prove`, which proves the action's step once
    /// for each value of each EXPR, and that the guard keeps each EXPR in its DOMAIN.
    pub split: Vec<(Tokens, Tokens)>,
    pub body: Tokens,
    pub line: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fairness {
    Weak,
    Strong,
}

/// `effect NAME(a: T, ..) [-> R] by SPEC.ACTION [returns VAR];`: what the host does, bound to an
/// action of a spec (src/parser/effects.rs).
#[derive(Debug, Clone)]
pub struct Effect {
    pub name: String,
    pub params: Vec<(String, Tokens)>,
    pub ret: Option<Tokens>,
    pub spec: String,
    pub action: String,
    pub returns: Option<String>,
    /// The action's parameters that take the arguments, with their domains.
    pub action_params: Vec<(String, Tokens)>,
    /// The action's other parameters, which choose: name, domain and type.
    pub choices: Vec<(String, Tokens, Option<Tokens>)>,
    /// Whether each argument has a domain to be in (one without was given an empty domain).
    pub checked: Vec<bool>,
    /// `waits`: a call waits until the action allows an answer, instead of failing the check.
    pub waits: bool,
    /// `blocking`: the host's call may take unbounded time (a network request, a pool's wait). A
    /// leveled lock is not held across it unless the lock says `held across` it (src/discipline.rs).
    pub blocking: bool,
    /// `blocking for D`: in the model a call takes up to `D` ticks of the clock, chosen by the
    /// explorer, before its action; `blocking for exactly D` takes `D` ticks without branching.
    pub ticks: Option<Tokens>,
    pub exact_ticks: bool,
    /// `faults`: a call may fail, which its `bool` result says (`true` when the reply came). `lost`: the
    /// request never took effect (a session lost before it committed); `unknown`: it took effect and
    /// its reply was lost. The caller cannot tell the two apart, as a client of Keeper or S3 cannot.
    pub faults: Faults,
    pub line: u32,
}

/// Which failures a `faults` effect may have (see [`Effect::faults`]).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Faults {
    pub lost: bool,
    pub unknown: bool,
}

impl Faults {
    pub fn any(self) -> bool {
        self.lost || self.unknown
    }
}

/// `spec NAME { .. }`: an abstract transition system, TLA+-style.
/// `restarts N [keeps NAME, ..];`: up to N restarts of the whole program, keeping spec state, aux
/// state and the `shared` items named.
#[derive(Debug, Clone)]
pub struct Restarts {
    pub count: Tokens,
    pub keeps: Vec<String>,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub struct Spec {
    pub name: String,
    pub vars: Vec<Var>,
    pub actions: Vec<Action>,
    pub invariants: Vec<Invariant>,
    /// Helper invariants for `danger prove --spec`, which proves them with the invariants.
    pub lemmas: Vec<Invariant>,
    pub properties: Vec<Property>,
    /// `cover NAME: EXPR;` in the spec. See [`Program::covers`].
    pub covers: Vec<Invariant>,
    /// `normal FN;`: canonical state normalizer applied when comparing states.
    pub normal: Option<String>,
    pub line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinearResponse {
    pub local: String,
    pub spec_var: Option<String>,
}

/// One or repeated calls per process instance. A named point is the edge entering a label.
/// Without a label the operation must take effect at process completion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinearizationPoint {
    pub proc: String,
    pub label: Option<String>,
    pub action: String,
    /// Immutable process index and/or hoisted local names bound to leading action parameters.
    pub arguments: Vec<String>,
    /// Optional local variable checked against the trailing action parameter or `spec_var`.
    pub response: Option<LinearResponse>,
    /// `each`: the process may visit `label` any number of times across a loop.
    pub repeated: bool,
}

/// `abstract SPEC(param: Type) { var: EXPR, .. }`: maps a concrete snapshot to the spec's variables.
#[derive(Debug, Clone)]
pub struct Abstraction {
    pub spec: String,
    pub param: String,
    pub input_ty: Tokens,
    pub fields: Vec<(String, Tokens)>,
    pub line: u32,
}

/// `refines SPEC { var: EXPR, .. }`: maps the program's state to each of the spec's variables.
#[derive(Debug, Clone)]
pub struct Refines {
    pub linearizable: Vec<LinearizationPoint>,
    pub spec: String,
    /// `from SOURCE`: the spec whose states are mapped, where the program's are without it.
    pub from: Option<String>,
    pub fields: Vec<(String, Tokens)>,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub struct Handler {
    pub pattern: Tokens,
    pub guard: Option<Tokens>,
    pub body: Tokens,
}

#[derive(Debug, Clone)]
pub struct MonitorState {
    pub name: String,
    pub hot: bool,
    pub handlers: Vec<Handler>,
}

/// `monitor NAME observes TYPE { .. }`: a P-style specification machine, fed by `announce(e)`.
#[derive(Debug, Clone)]
pub struct Monitor {
    pub name: String,
    pub observes: Tokens,
    pub vars: Vec<Var>,
    pub start: usize,
    pub states: Vec<MonitorState>,
    pub line: u32,
}

/// `model [NAME] { PARAM = EXPR; constraint EXPR; .. }`: the params' values for checking, and the
/// state constraints that bound the search.
#[derive(Debug, Clone)]
pub struct ModelConfig {
    pub name: Option<String>,
    pub values: Vec<(String, Tokens)>,
    pub constraints: Vec<Tokens>,
    pub line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Pass,
    /// A failure of one of these claims, and a run that breaks each of the others.
    Violates(Vec<String>),
    Assertion,
    Overflow,
    Deadlock,
    Leak,
    Barrier,
    /// A proof of one claim that rests on the claims `given` and no other. With `every_size`, for every value of the
    /// params that the model's constraints on them allow, and not only for the model's own.
    Proved { claim: String, every_size: bool, given: Vec<String> },
    /// `unproved CLAIM`: the prover does not prove the claim, as a variant with a bug in it must not.
    Unproved(String),
}

impl Verdict {
    /// Whether the prover, not a search, decides this verdict.
    pub fn proves(&self) -> bool {
        matches!(self, Verdict::Proved { .. } | Verdict::Unproved(_))
    }

    /// Every claim the verdict names.
    pub fn named(&self) -> Vec<&String> {
        match self {
            Verdict::Violates(names) => names.iter().collect(),
            Verdict::Proved { claim, .. } | Verdict::Unproved(claim) => vec![claim],
            _ => Vec::new(),
        }
    }

    /// The claims that a `violates` names.
    pub fn violated(&self) -> impl Iterator<Item = &String> {
        let names: &[String] = if let Verdict::Violates(names) = self { names } else { &[] };
        names.iter()
    }
}

impl std::fmt::Display for Verdict {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Verdict::Pass => write!(f, "pass"),
            Verdict::Violates(claims) => write!(f, "violates {}", claims.join(", ")),
            Verdict::Assertion => write!(f, "assertion"),
            Verdict::Overflow => write!(f, "overflow"),
            Verdict::Deadlock => write!(f, "deadlock"),
            Verdict::Leak => write!(f, "leak"),
            Verdict::Barrier => write!(f, "barrier"),
            Verdict::Proved { claim, every_size, given } => {
                let size = if *every_size { " for every size" } else { "" };
                let on = if given.is_empty() { String::new() } else { format!(" given {}", given.join(", ")) };
                write!(f, "proved {claim}{size}{on}")
            }
            Verdict::Unproved(claim) => write!(f, "unproved {claim}"),
        }
    }
}

/// `accept CLAIM: "REASON";`: the source lives with not knowing whether the claim holds.
#[derive(Debug, Clone)]
pub struct Acceptance {
    pub claim: String,
    pub reason: String,
    pub line: u32,
}

/// `expect [VARIANTS] [model NAME] => VERDICT;`
#[derive(Debug, Clone)]
pub struct Expectation {
    pub variants: Vec<String>,
    pub model: Option<String>,
    /// The spec whose claims the verdict names: `violates Engine.acked`, or a name that only one
    /// spec declares. None for the program's own claims.
    pub spec: Option<String>,
    pub verdict: Verdict,
    pub local_verdict: Option<Verdict>,
    pub slow: bool,
    pub line: u32,
}

impl Expectation {
    /// Choose one exact verdict before running the case. The plain verdict
    /// is also the one Rattle embeds in the MIR model's trace.
    pub fn expected(&self, local: bool) -> &Verdict {
        if local { self.local_verdict.as_ref().unwrap_or(&self.verdict) } else { &self.verdict }
    }
}

/// The five memory orderings, written `@relaxed` and so on. No `@` means `seqcst`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ordering {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl Ordering {
    pub fn parse(word: &str) -> Option<Ordering> {
        Some(match word {
            "relaxed" => Ordering::Relaxed,
            "acquire" => Ordering::Acquire,
            "release" => Ordering::Release,
            "acqrel" => Ordering::AcqRel,
            "seqcst" => Ordering::SeqCst,
            _ => return None,
        })
    }

    pub fn word(self) -> &'static str {
        match self {
            Ordering::Relaxed => "relaxed",
            Ordering::Acquire => "acquire",
            Ordering::Release => "release",
            Ordering::AcqRel => "acqrel",
            Ordering::SeqCst => "seqcst",
        }
    }

    /// The Rust ordering the native build emits for this one, exactly.
    pub fn rust(self) -> &'static str {
        match self {
            Ordering::Relaxed => "std::sync::atomic::Ordering::Relaxed",
            Ordering::Acquire => "std::sync::atomic::Ordering::Acquire",
            Ordering::Release => "std::sync::atomic::Ordering::Release",
            Ordering::AcqRel => "std::sync::atomic::Ordering::AcqRel",
            Ordering::SeqCst => "std::sync::atomic::Ordering::SeqCst",
        }
    }

    /// The failure ordering of a `cas` written with one ordering: the strongest load ordering it
    /// implies.
    pub fn implied_failure(self) -> Ordering {
        match self {
            Ordering::Relaxed | Ordering::Release => Ordering::Relaxed,
            Ordering::Acquire | Ordering::AcqRel => Ordering::Acquire,
            Ordering::SeqCst => Ordering::SeqCst,
        }
    }

    pub fn acquires(self) -> bool {
        matches!(self, Ordering::Acquire | Ordering::AcqRel | Ordering::SeqCst)
    }

    pub fn releases(self) -> bool {
        matches!(self, Ordering::Release | Ordering::AcqRel | Ordering::SeqCst)
    }
}

#[derive(Debug, Clone)]
pub struct Place {
    pub name: String,
    pub index: Option<Tokens>,
}

/// The read-modify-write of `fetch x OP= v`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FetchOp {
    Add,
    Sub,
    And,
    Or,
    Xor,
}

impl FetchOp {
    pub fn parse(token: &str) -> Option<FetchOp> {
        Some(match token {
            "+=" => FetchOp::Add,
            "-=" => FetchOp::Sub,
            "&=" => FetchOp::And,
            "|=" => FetchOp::Or,
            "^=" => FetchOp::Xor,
            _ => return None,
        })
    }

    pub fn method(self) -> &'static str {
        match self {
            FetchOp::Add => "fetch_add",
            FetchOp::Sub => "fetch_sub",
            FetchOp::And => "fetch_and",
            FetchOp::Or => "fetch_or",
            FetchOp::Xor => "fetch_xor",
        }
    }

    /// The new value from `__previous` and `__value`; `+=` and `-=` fault on overflow, as the
    /// panic a build that unwinds would raise, and go on with the wrapped value: nothing the
    /// step does past a fault is read, so the message alone carries the overflow.
    pub fn update(self) -> &'static str {
        match self {
            FetchOp::Add => "match __previous.checked_add(__value) { Some(__next) => __next, None => { ::danger_rt::check::fault(format_args!(\"fetch += overflowed\")); __previous.wrapping_add(__value) } }",
            FetchOp::Sub => "match __previous.checked_sub(__value) { Some(__next) => __next, None => { ::danger_rt::check::fault(format_args!(\"fetch -= overflowed\")); __previous.wrapping_sub(__value) } }",
            FetchOp::And => "__previous & __value",
            FetchOp::Or => "__previous | __value",
            FetchOp::Xor => "__previous ^ __value",
        }
    }

    pub fn checked(self) -> Option<&'static str> {
        match self {
            FetchOp::Add => Some("checked_add"),
            FetchOp::Sub => Some("checked_sub"),
            _ => None,
        }
    }
}

/// An operation on shared state, or the `choose` that a `choose { .. }` desugars to. Every one but
/// `Choose` is an interleaving point.
#[derive(Debug, Clone)]
pub enum Op {
    Load { place: Place, order: Ordering, scope: Option<MemScope>, until: Option<(String, Tokens)> },
    Store { place: Place, order: Ordering, scope: Option<MemScope>, value: Tokens },
    Swap { place: Place, order: Ordering, scope: Option<MemScope>, value: Tokens },
    Fetch { place: Place, order: Ordering, scope: Option<MemScope>, kind: FetchOp, value: Tokens },
    Cas { place: Place, success: Ordering, failure: Ordering, scope: Option<MemScope>, weak: bool, old: Tokens, new: Tokens },
    Fence { order: Ordering, scope: Option<MemScope> },
    Choose(Tokens),
}

impl Op {
    pub fn is_interleaving_point(&self) -> bool {
        !matches!(self, Op::Choose(_))
    }

    pub fn scope(&self) -> Option<MemScope> {
        match self {
            Op::Load { scope, .. }
            | Op::Store { scope, .. }
            | Op::Swap { scope, .. }
            | Op::Fetch { scope, .. }
            | Op::Cas { scope, .. } => *scope,
            Op::Fence { scope, .. } => *scope,
            Op::Choose(_) => None,
        }
    }

    pub fn place(&self) -> Option<&Place> {
        match self {
            Op::Load { place, .. }
            | Op::Store { place, .. }
            | Op::Swap { place, .. }
            | Op::Fetch { place, .. }
            | Op::Cas { place, .. } => Some(place),
            Op::Fence { .. } | Op::Choose(_) => None,
        }
    }

    pub fn tokens(&self) -> Vec<&Tokens> {
        let mut v: Vec<&Tokens> = self.place().and_then(|p| p.index.as_ref()).into_iter().collect();
        match self {
            Op::Load { until, .. } => v.extend(until.iter().map(|(_, cond)| cond)),
            Op::Store { value, .. } | Op::Swap { value, .. } | Op::Fetch { value, .. } => v.push(value),
            Op::Cas { old, new, .. } => v.extend([old, new]),
            Op::Fence { .. } => {}
            Op::Choose(range) => v.push(range),
        }
        v
    }

    pub fn tokens_mut(&mut self) -> Vec<&mut Tokens> {
        match self {
            Op::Load { place, until, .. } => place.index.iter_mut().chain(until.iter_mut().map(|(_, cond)| cond)).collect(),
            Op::Store { place, value, .. } | Op::Swap { place, value, .. } | Op::Fetch { place, value, .. } => {
                place.index.iter_mut().chain([value]).collect()
            }
            Op::Cas { place, old, new, .. } => place.index.iter_mut().chain([old, new]).collect(),
            Op::Fence { .. } => Vec::new(),
            Op::Choose(range) => vec![range],
        }
    }

    /// The orderings the operation is written with, for the robustness test.
    pub fn orderings(&self) -> Vec<Ordering> {
        match self {
            Op::Load { order, .. } | Op::Store { order, .. } | Op::Swap { order, .. } | Op::Fetch { order, .. } => {
                vec![*order]
            }
            Op::Cas { success, failure, .. } => vec![*success, *failure],
            Op::Fence { order, .. } => vec![*order],
            Op::Choose(_) => Vec::new(),
        }
    }

    pub fn is_weak(&self) -> bool {
        self.orderings().iter().any(|o| *o != Ordering::SeqCst)
    }
}

#[derive(Debug, Clone)]
pub enum Rhs {
    Expr(Tokens),
    Op(Op),
}

#[derive(Debug, Clone)]
pub struct ReceiveArm {
    pub pattern: Tokens,
    pub from: Option<String>,
    pub guard: Option<Tokens>,
    pub body: Vec<Stmt>,
    pub total: bool,
    pub line: u32,
}

/// `else [after DURATION] => { .. }` in a `receive`: the timeout.
#[derive(Debug, Clone)]
pub struct Timeout {
    pub duration: Option<Tokens>,
    pub body: Vec<Stmt>,
}

#[derive(Debug, Clone)]
pub struct Stmt {
    pub line: u32,
    pub source: String,
    pub kind: StmtKind,
}

/// When a `send` happens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sending {
    /// In the step that comes to it.
    Joined,
    /// It starts a step.
    Apart,
    /// After the step that comes to it, as `--fine` has it.
    Deferred,
}

#[derive(Debug, Clone)]
pub enum StmtKind {
    Let { name: String, ty: Option<Tokens>, mutable: bool, aux: bool, rhs: Rhs },
    Assign { name: String, op: Op },
    OpStmt(Op),
    Lock { guard: String, lock: String, index: Option<Tokens>, until: Option<Tokens>, body: Vec<Stmt> },
    Send { target: Tokens, message: Tokens, when: Sending },
    Receive { id: usize, arms: Vec<ReceiveArm>, defers: Vec<Tokens>, timeout: Option<Timeout> },
    Goto(String),
    Aux(Tokens),
    Label(String),
    /// A step boundary that the compiler places, so that claims are judged there.
    Pause,
    Start { proc: String, member: Option<Tokens> },
    If { cond: Tokens, then: Vec<Stmt>, otherwise: Option<Vec<Stmt>> },
    While { cond: Tokens, body: Vec<Stmt> },
    Loop { body: Vec<Stmt> },
    For { var: String, iter: Tokens, body: Vec<Stmt> },
    Match { id: usize, scrutinee: Tokens, arms: Vec<(Tokens, Vec<Stmt>)> },
    Block(Vec<Stmt>),
    Break,
    Continue,
    Return,
    Rust(Tokens),
}

impl Stmt {
    /// Whether a `receive` must be lowered arm by arm, because some arm interleaves or leaves the
    /// loop around it. Otherwise the whole receive runs as one structured statement in its step.
    pub fn receive_needs_arm_lowering(&self) -> bool {
        matches!(self.kind, StmtKind::Receive { .. })
            && self.children().iter().any(|b| b.iter().any(|s| s.needs_lowering()))
    }

    pub fn children(&self) -> Vec<&Vec<Stmt>> {
        match &self.kind {
            StmtKind::Lock { body, .. }
            | StmtKind::While { body, .. }
            | StmtKind::Loop { body }
            | StmtKind::For { body, .. }
            | StmtKind::Block(body) => vec![body],
            StmtKind::If { then, otherwise, .. } => {
                let mut v = vec![then];
                if let Some(o) = otherwise {
                    v.push(o);
                }
                v
            }
            StmtKind::Match { arms, .. } => arms.iter().map(|(_, b)| b).collect(),
            StmtKind::Receive { arms, timeout, .. } => {
                let mut v: Vec<&Vec<Stmt>> = arms.iter().map(|a| &a.body).collect();
                if let Some(timeout) = timeout {
                    v.push(&timeout.body);
                }
                v
            }
            _ => Vec::new(),
        }
    }

    pub fn children_mut(&mut self) -> Vec<&mut Vec<Stmt>> {
        match &mut self.kind {
            StmtKind::Lock { body, .. }
            | StmtKind::While { body, .. }
            | StmtKind::Loop { body }
            | StmtKind::For { body, .. }
            | StmtKind::Block(body) => vec![body],
            StmtKind::If { then, otherwise, .. } => {
                let mut v = vec![then];
                if let Some(o) = otherwise {
                    v.push(o);
                }
                v
            }
            StmtKind::Match { arms, .. } => arms.iter_mut().map(|(_, b)| b).collect(),
            StmtKind::Receive { arms, timeout, .. } => {
                let mut v: Vec<&mut Vec<Stmt>> = arms.iter_mut().map(|a| &mut a.body).collect();
                if let Some(timeout) = timeout {
                    v.push(&mut timeout.body);
                }
                v
            }
            _ => Vec::new(),
        }
    }

    /// The Rust code of this statement itself, without its children's.
    pub fn tokens(&self) -> Vec<&Tokens> {
        match &self.kind {
            StmtKind::Let { rhs: Rhs::Expr(e), .. } | StmtKind::Aux(e) | StmtKind::Rust(e) => vec![e],
            StmtKind::Let { rhs: Rhs::Op(op), .. } | StmtKind::Assign { op, .. } | StmtKind::OpStmt(op) => op.tokens(),
            StmtKind::Lock { index, until, .. } => index.iter().chain(until).collect(),
            StmtKind::Send { target, message, .. } => vec![target, message],
            StmtKind::Receive { arms, defers, timeout, .. } => {
                let mut v: Vec<&Tokens> = arms.iter().flat_map(|a| std::iter::once(&a.pattern).chain(&a.guard)).collect();
                v.extend(defers);
                v.extend(timeout.iter().filter_map(|t| t.duration.as_ref()));
                v
            }
            StmtKind::Start { member, .. } => member.iter().collect(),
            StmtKind::If { cond, .. } | StmtKind::While { cond, .. } => vec![cond],
            StmtKind::For { iter, .. } => vec![iter],
            StmtKind::Match { scrutinee, arms, .. } => std::iter::once(scrutinee).chain(arms.iter().map(|(p, _)| p)).collect(),
            _ => Vec::new(),
        }
    }

    pub fn tokens_mut(&mut self) -> Vec<&mut Tokens> {
        match &mut self.kind {
            StmtKind::Let { rhs: Rhs::Expr(e), .. } | StmtKind::Aux(e) | StmtKind::Rust(e) => vec![e],
            StmtKind::Let { rhs: Rhs::Op(op), .. } | StmtKind::Assign { op, .. } | StmtKind::OpStmt(op) => op.tokens_mut(),
            StmtKind::Lock { index, until, .. } => index.iter_mut().chain(until).collect(),
            StmtKind::Send { target, message, .. } => vec![target, message],
            StmtKind::Receive { arms, defers, timeout, .. } => {
                let mut v: Vec<&mut Tokens> = arms.iter_mut().flat_map(|a| std::iter::once(&mut a.pattern).chain(&mut a.guard)).collect();
                v.extend(defers);
                v.extend(timeout.iter_mut().filter_map(|t| t.duration.as_mut()));
                v
            }
            StmtKind::Start { member, .. } => member.iter_mut().collect(),
            StmtKind::If { cond, .. } | StmtKind::While { cond, .. } => vec![cond],
            StmtKind::For { iter, .. } => vec![iter],
            StmtKind::Match { scrutinee, arms, .. } => std::iter::once(scrutinee).chain(arms.iter_mut().map(|(p, _)| p)).collect(),
            _ => Vec::new(),
        }
    }

    pub fn op_mut(&mut self) -> Option<&mut Op> {
        match &mut self.kind {
            StmtKind::Let { rhs: Rhs::Op(op), .. } | StmtKind::Assign { op, .. } | StmtKind::OpStmt(op) => Some(op),
            _ => None,
        }
    }

    /// How this statement's own Rust code leaves it, when the model cannot follow.
    pub fn leaves(&self) -> Option<(Leaves, &Token)> {
        match &self.kind {
            StmtKind::Aux(_) | StmtKind::Let { aux: true, .. } => None,
            _ => self.tokens().into_iter().find_map(|e| leaves(e)),
        }
    }

    pub fn op(&self) -> Option<&Op> {
        match &self.kind {
            StmtKind::Let { rhs: Rhs::Op(op), .. } | StmtKind::Assign { op, .. } | StmtKind::OpStmt(op) => Some(op),
            _ => None,
        }
    }

    pub fn is_loop(&self) -> bool {
        matches!(self.kind, StmtKind::While { .. } | StmtKind::Loop { .. } | StmtKind::For { .. })
    }

    pub fn is_interleaving_point(&self) -> bool {
        match &self.kind {
            StmtKind::Lock { .. } | StmtKind::Label(_) | StmtKind::Pause | StmtKind::Receive { .. } => true,
            _ => self.op().is_some_and(Op::is_interleaving_point),
        }
    }

    pub fn contains_interleaving_point(&self) -> bool {
        self.is_interleaving_point() || self.children().iter().any(|b| b.iter().any(|s| s.contains_interleaving_point()))
    }

    pub fn escapes(&self, loop_depth: usize) -> bool {
        match &self.kind {
            StmtKind::Break | StmtKind::Continue => loop_depth == 0,
            StmtKind::Return => true,
            _ => {
                if self.leaves().is_some_and(|(how, _)| how == Leaves::Process || loop_depth == 0) {
                    return true;
                }
                let depth = if self.is_loop() { loop_depth + 1 } else { loop_depth };
                self.children().iter().any(|b| b.iter().any(|s| s.escapes(depth)))
            }
        }
    }

    pub fn needs_lowering(&self) -> bool {
        self.contains_interleaving_point() || self.escapes(0) || self.defers()
    }

    /// Whether a message that it sends waits until the step is over.
    fn defers(&self) -> bool {
        matches!(self.kind, StmtKind::Send { when: Sending::Deferred, .. }) || self.children().iter().any(|b| b.iter().any(Stmt::defers))
    }
}

/// Calls `visit` on every statement in `stmts`, depth first.
pub fn walk(stmts: &[Stmt], visit: &mut dyn FnMut(&Stmt)) {
    for s in stmts {
        visit(s);
        for child in s.children() {
            walk(child, visit);
        }
    }
}

/// Calls `visit` on every statement in `stmts`, depth first, allowing it to rewrite each.
pub fn walk_mut(stmts: &mut [Stmt], visit: &mut dyn FnMut(&mut Stmt) -> Result<()>) -> Result<()> {
    for s in stmts {
        visit(s)?;
        for child in s.children_mut() {
            walk_mut(child, visit)?;
        }
    }
    Ok(())
}
