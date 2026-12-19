use crate::lexer::Token;

pub type Tokens = Vec<Token>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Only {
    Model,
    Native,
}

#[derive(Debug, Clone)]
pub struct Program {
    pub rust_items: Vec<RustItem>,
    pub shared: Vec<Shared>,
    pub ghosts: Vec<GhostGlobal>,
    pub procs: Vec<Proc>,
    pub invariants: Vec<Invariant>,
    pub properties: Vec<Property>,
    pub refinements: Vec<Refines>,
}

impl Program {
    /// The program as one build sees it: items and processes marked for the other build are gone.
    pub fn for_build(&self, build: Only) -> Program {
        let mut program = self.clone();
        program.rust_items.retain(|i| i.only.is_none_or(|only| only == build));
        program.procs.retain(|p| p.only.is_none_or(|only| only == build));
        program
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
    pub unordered: bool,
    pub only: Option<Only>,
    pub body: Vec<Stmt>,
    pub line: u32,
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
}

#[derive(Debug, Clone)]
pub struct Property {
    pub name: String,
    pub forall: Option<(String, Tokens)>,
    pub formula: Temporal,
}

#[derive(Debug, Clone)]
pub struct Refines {
    pub name: String,
    pub abstract_type: Tokens,
    pub map: Tokens,
    pub init_param: String,
    pub init: Tokens,
    pub next_params: (String, String),
    pub next: Tokens,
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
    Cas(Place, Tokens, Tokens),
    Rmw(Rmw, Place, Tokens),
    Recv,
    RecvTimeout,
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
    Lock { name: String, body: Vec<Stmt> },
    Send { lossy: bool, dest: Tokens, message: Tokens },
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
            StmtKind::Store { .. } | StmtKind::Lock { .. } | StmtKind::Label(_) => true,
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
