use crate::lexer::Token;

pub type Tokens = Vec<Token>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Only {
    Model,
    Native,
}

#[derive(Debug, Clone)]
#[derive(Default)]
pub struct Program {
    pub rust_items: Vec<RustItem>,
    pub shared: Vec<Shared>,
    pub ghosts: Vec<GhostGlobal>,
    pub procs: Vec<Proc>,
    pub invariants: Vec<Invariant>,
    pub transitions: Vec<Invariant>,
    pub properties: Vec<Property>,
    pub specs: Vec<Spec>,
    pub refinements: Vec<Refines>,
    pub monitors: Vec<Monitor>,
    pub models: Vec<ModelConfig>,
    pub expectations: Vec<Expectation>,
}

impl Program {
    /// The program as one build sees it: items and processes marked for the other build are gone.
    pub fn for_build(&self, build: Only) -> Program {
        let mut program = self.clone();
        program.rust_items.retain(|i| i.only.is_none_or(|only| only == build));
        program.procs.retain(|p| p.only.is_none_or(|only| only == build));
        program
    }

    /// Replaces each constant that the `model` block `name` sets (the unnamed block when `None`)
    /// with the block's value. Only the model build calls this.
    pub fn apply_model(&mut self, name: Option<&str>) -> crate::diag::Result<()> {
        let config = match name {
            Some(name) => Some(
                self.models
                    .iter()
                    .find(|m| m.name.as_deref() == Some(name))
                    .ok_or_else(|| crate::diag::Error::at(0, format!("no `model {name} {{ .. }}` block")))?,
            ),
            None => self.models.iter().find(|m| m.name.is_none()),
        };
        let Some(config) = config.cloned() else { return Ok(()) };
        for (constant, value) in &config.values {
            let item = self
                .rust_items
                .iter_mut()
                .find(|i| i.keyword == "const" && i.name.as_deref() == Some(constant.as_str()))
                .ok_or_else(|| crate::diag::Error::at(config.line, format!("`model` sets `{constant}`, which is not a `const`")))?;
            let equals = item.body.iter().position(|t| t.is("=")).expect("a const has an initializer");
            let semicolon = item.body.len() - 1;
            item.body.splice(equals + 1..semicolon, value.iter().cloned());
        }
        Ok(())
    }
}

#[derive(Debug, Clone)]
pub struct RustItem {
    pub attrs: Tokens,
    pub body: Tokens,
    pub only: Option<Only>,
    pub keyword: String,
    pub name: Option<String>,
}

#[derive(Debug, Clone)]
pub enum SharedKind {
    Atomic { prim: String },
    AtomicArray { prim: String, len: Tokens },
    Mutex { inner: Tokens },
}

#[derive(Debug, Clone)]
pub struct Shared {
    pub name: String,
    pub ty: Tokens,
    pub kind: SharedKind,
    pub init: Tokens,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub struct GhostGlobal {
    pub name: String,
    pub ty: Tokens,
    pub init: Tokens,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub struct Proc {
    pub name: String,
    pub index: Option<(String, Tokens, Tokens)>,
    pub daemon: bool,
    pub unfair: bool,
    pub strong: bool,
    pub mailbox: Mailbox,
    pub only: Option<Only>,
    pub body: Vec<Stmt>,
    pub line: u32,
}

/// The delivery discipline of a process's mailbox, from `mailbox(..)`.
#[derive(Debug, Clone, Copy, Default)]
pub struct Mailbox {
    pub unordered: bool,
    pub lossy: bool,
    pub duplicating: bool,
}

#[derive(Debug, Clone)]
pub struct Invariant {
    pub name: String,
    pub expr: Tokens,
}

#[derive(Debug, Clone)]
pub enum Temporal {
    LeadsTo { p: Tokens, q: Tokens },
    AlwaysEventually { p: Tokens },
    Eventually { p: Tokens },
}

#[derive(Debug, Clone)]
pub struct Property {
    pub name: String,
    pub forall: Option<(String, Tokens)>,
    pub formula: Temporal,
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
    pub guard: Option<Tokens>,
    pub body: Tokens,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fairness {
    Weak,
    Strong,
}

/// `spec NAME { .. }`: an abstract transition system, TLA+-style.
#[derive(Debug, Clone)]
pub struct Spec {
    pub name: String,
    pub vars: Vec<Var>,
    pub actions: Vec<Action>,
    pub invariants: Vec<Invariant>,
    pub properties: Vec<Property>,
}

/// `refines SPEC { var: EXPR, .. }`: maps the program's state to each of the spec's variables.
#[derive(Debug, Clone)]
pub struct Refines {
    pub spec: String,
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

/// `monitor NAME observes TYPE { .. }`: a P-style specification machine, fed by `announce`.
#[derive(Debug, Clone)]
pub struct Monitor {
    pub name: String,
    pub observes: Tokens,
    pub vars: Vec<Var>,
    pub start: usize,
    pub states: Vec<MonitorState>,
    pub line: u32,
}

/// `model [NAME] { CONST = EXPR; .. }`: the constants' values for checking.
#[derive(Debug, Clone)]
pub struct ModelConfig {
    pub name: Option<String>,
    pub values: Vec<(String, Tokens)>,
    pub line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Pass,
    Violates(String),
    Assertion,
    Deadlock,
}

impl std::fmt::Display for Verdict {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Verdict::Pass => write!(f, "pass"),
            Verdict::Violates(name) => write!(f, "violates {name}"),
            Verdict::Assertion => write!(f, "assertion"),
            Verdict::Deadlock => write!(f, "deadlock"),
        }
    }
}

/// `expect [FEATURES] => VERDICT;`
#[derive(Debug, Clone)]
pub struct Expectation {
    pub features: Vec<String>,
    pub model: Option<String>,
    pub verdict: Verdict,
    pub slow: bool,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub struct Place {
    pub name: String,
    pub index: Option<Tokens>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rmw {
    FetchAdd,
    FetchSub,
    FetchOr,
    FetchAnd,
    Swap,
}

impl Rmw {
    pub fn method(self) -> &'static str {
        match self {
            Rmw::FetchAdd => "fetch_add",
            Rmw::FetchSub => "fetch_sub",
            Rmw::FetchOr => "fetch_or",
            Rmw::FetchAnd => "fetch_and",
            Rmw::Swap => "swap",
        }
    }
}

#[derive(Debug, Clone)]
pub enum Op {
    Load(Place),
    LoadUntil(Place, Tokens),
    Cas(Place, Tokens, Tokens),
    Rmw(Rmw, Place, Tokens),
    Choose(Tokens),
}

impl Op {
    pub fn is_interleaving_point(&self) -> bool {
        !matches!(self, Op::Choose(_))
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
}

/// `else [after(DURATION)] => { .. }` in a `receive`: the timeout.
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

#[derive(Debug, Clone)]
pub enum StmtKind {
    Let { name: String, ty: Option<Tokens>, ghost: bool, rhs: Rhs },
    Assign { name: String, op: Op },
    OpStmt(Op),
    Store { place: Place, value: Tokens },
    Lock { name: String, until: Option<Tokens>, body: Vec<Stmt> },
    Send { message: Tokens, target: Tokens },
    Receive { id: usize, arms: Vec<ReceiveArm>, defers: Vec<Tokens>, timeout: Option<Timeout> },
    Announce(Tokens),
    Goto(String),
    Ghost(Tokens),
    Assert(Tokens),
    Label(String),
    If { cond: Tokens, then: Vec<Stmt>, otherwise: Option<Vec<Stmt>> },
    While { cond: Tokens, body: Vec<Stmt> },
    Loop { body: Vec<Stmt> },
    For { var: String, ty: Option<Tokens>, iter: Tokens, body: Vec<Stmt> },
    Match { scrutinee: Tokens, arms: Vec<(Tokens, Vec<Stmt>)> },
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
            && self.children().iter().any(|b| b.iter().any(|s| s.contains_interleaving_point() || s.escapes(0)))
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

    pub fn is_loop(&self) -> bool {
        matches!(self.kind, StmtKind::While { .. } | StmtKind::Loop { .. } | StmtKind::For { .. })
    }

    pub fn is_interleaving_point(&self) -> bool {
        match &self.kind {
            StmtKind::Let { rhs: Rhs::Op(op), .. } | StmtKind::Assign { op, .. } | StmtKind::OpStmt(op) => {
                op.is_interleaving_point()
            }
            StmtKind::Store { .. } | StmtKind::Lock { .. } | StmtKind::Label(_) | StmtKind::Receive { .. } => true,
            _ => false,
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
                let depth = if self.is_loop() { loop_depth + 1 } else { loop_depth };
                self.children().iter().any(|b| b.iter().any(|s| s.escapes(depth)))
            }
        }
    }

    pub fn needs_lowering(&self) -> bool {
        self.contains_interleaving_point() || self.escapes(0)
    }
}
