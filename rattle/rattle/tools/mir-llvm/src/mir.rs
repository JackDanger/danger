pub type Local = u32;
pub type TermIndex = u32;
pub type ItemId = u64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntTy {
    U8,
    U16,
    U32,
    U64,
    U128,
    I8,
    I16,
    I32,
    I64,
    I128,
}

impl IntTy {
    pub fn bits(self) -> u32 {
        match self {
            IntTy::U8 | IntTy::I8 => 8,
            IntTy::U16 | IntTy::I16 => 16,
            IntTy::U32 | IntTy::I32 => 32,
            IntTy::U64 | IntTy::I64 => 64,
            IntTy::U128 | IntTy::I128 => 128,
        }
    }

    pub fn signed(self) -> bool {
        matches!(self, IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Format {
    Binary32,
    Binary64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Unit,
    Bool,
    Usize,
    Isize,
    RawPointer,
    NonNull,
    Int(IntTy),
    Float(Format),
    MaybeNan(Format),
    Term(TermIndex),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    Type(Ty),
    FixedArray(Ty, u64),
    FixedSimd(Ty, u32),
    MaybeUninit(Ty),
    Named(ItemId, Vec<TermIndex>),
    Const(u64),
    Array(TermIndex, TermIndex),
    Simd(TermIndex, TermIndex),
    Impl(ItemId, Vec<TermIndex>),
    Part(TermIndex, u32),
    Apply(TermIndex, Vec<TermIndex>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Strict,
    Wrapping,
    Saturating,
    AnyNan,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rounding {
    TowardZero,
    TowardNegative,
    TowardPositive,
    TiesAway,
    TiesEven,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
    Abs(Mode),
    LeadingZeros,
    TrailingZeros,
    CountOnes,
    SwapBytes,
    ReverseBits,
    IsNan,
    Canonical,
    Sqrt(Mode),
    ToWhole(Mode, Rounding),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Add(Mode),
    Sub(Mode),
    Mul(Mode),
    Div(Mode),
    Rem(Mode),
    Min(Mode),
    Max(Mode),
    Minimum(Mode),
    Maximum(Mode),
    CopySign,
    BitAnd,
    BitOr,
    BitXor,
    BitNand,
    Shl(Mode),
    Shr(Mode),
    RotateLeft,
    RotateRight,
    BitDeposit,
    BitExtract,
    CarrylessMul,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    ThreeWay,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WideOp {
    OverflowingAdd,
    OverflowingSub,
    OverflowingMul,
    WideningMul,
    WideningCarrylessMul,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BulkOp {
    CopyBytes,
    CopyNonoverlapping,
    FillBytes,
    CompareBytes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ordering {
    AcquireRelease,
    SeqCst,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Intrinsic {
    Wide(WideOp, Ty),
    FunnelShl,
    FunnelShr,
    Select(Ty),
    Repeat(Ty),
    BlackBox(Ty),
    Transmute(Ty, Ty),
    Prefetch,
    SpinLoop,
    Offset,
    Distance,
    Addr,
    WithAddr,
    ExposeProvenance,
    WithExposedProvenance,
    MapPages,
    UnmapPages,
    AtomicLoad(Ordering, Ty),
    AtomicStore(Ordering, Ty),
    Swap(Ordering, Ty),
    CompareExchange(Ordering, Ty),
    Fetch(BinaryOp, Ordering, Ty),
    Fence,
    Spawn,
    Wait,
    Wake,
    SystemCall(String),
    RemapPages,
    MapFile,
    AdviseFile,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    Copy(Local),
    Constant(Ty, u128),
}

#[derive(Clone, Debug)]
pub enum Projection {
    Field(u32, u32),
    Element(Operand),
    Further(Operand),
    Unaligned,
}

#[derive(Clone, Debug)]
pub struct Place {
    pub pointer: Operand,
    pub ty: Ty,
    pub projections: Vec<Projection>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenericArg {
    Known(TermIndex),
    FromTable(Operand),
    TablePart(Operand, u32),
}

#[derive(Clone, Debug)]
pub enum FunctionRef {
    Function(ItemId, Vec<GenericArg>),
    Method(GenericArg, ItemId, u32, Vec<GenericArg>),
    Indirect(Operand),
    IndirectC(Operand),
}

#[derive(Clone, Debug)]
pub enum Mask {
    TrueLanes(Operand),
    TopBits(Operand),
    SetBits(Operand),
    FirstLanes(Operand),
}

#[derive(Clone, Debug)]
pub enum VectorOp {
    EachLane(Rvalue),
    AllOnesIf(Rvalue),
    LaneIndices,
    Select(Mask, Operand, Operand),
    Fold(BinaryOp, Operand, Operand),
    GetLane(Operand, Operand),
    SetLane(Operand, Operand, Operand),
    Shuffle(Operand, Operand, Vec<u32>),
    ShuffleBy(Operand, Operand, Operand),
    Swizzle(Option<u32>, Operand, Operand),
    ToBools(Mask),
    ToBitmask(Operand),
    FromArray(Operand),
    ToArray(Operand),
    Reinterpret(Operand),
    MaskedLoad(Mask, Operand, Operand),
    Gather(Mask, Operand, Operand),
    MaskedStore(Mask, Operand, Operand),
    Scatter(Mask, Operand, Operand),
    Sha256Rounds(Operand, Operand),
    Sha256Schedule(Operand),
}

#[derive(Clone, Debug)]
pub enum Rvalue {
    Operand(Operand),
    Unary(UnaryOp, Ty, Operand),
    Binary(BinaryOp, Ty, Operand, Operand),
    MulAdd(Mode, Ty, Operand, Operand, Operand),
    Cast(Ty, Ty, Operand),
    TruncatingCast(Ty, Ty, Operand),
    SaturatingCast(Ty, Ty, Operand),
    BitCast(Ty, Ty, Operand),
    RoundingCast(Mode, Ty, Ty, Operand),
    ChooseBits(Format, Operand),
    Construct(Ty, u32, Vec<Operand>),
    Extract(Operand, u32, u32),
    VariantOf(Operand),
    Load(Place),
    AddressOf(Place),
    VariantAt(Place),
    SizeOf(Ty),
    AlignOf(Ty),
    SizeFrom(GenericArg),
    AlignFrom(GenericArg),
    ConstValue(TermIndex),
    IsSame(GenericArg, GenericArg),
    FunctionPointer(FunctionRef),
    CFunctionPointer(ItemId),
    TablePointer(TermIndex),
    StaticPointer(ItemId),
    ThreadLocalPointer(ItemId),
    Intrinsic(Intrinsic, Vec<Operand>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbortKind {
    UserAbort,
    StackOverflow,
    HeapOverflow,
    TypeOverflow,
    TableOverflow,
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub keys: Vec<u128>,
    pub body: Body,
}

pub type Body = Vec<Statement>;

#[derive(Clone, Debug)]
pub enum Statement {
    Assign(Local, Rvalue),
    Store(Place, Operand),
    Vector(Local, VectorOp),
    Bulk(Local, BulkOp, Vec<Operand>),
    Call(Local, FunctionRef, Vec<Operand>),
    ReadConstant(Local, GenericArg, ItemId, u32),
    WithStorage(Local, Ty, Body),
    WithWitness(Operand, ItemId, Vec<Term>, Vec<Ty>, Body),
    Cond(Operand, Body, Body),
    Switch(Operand, Vec<Arm>, Body),
    Block(Body),
    Loop(Body),
    Exit(u32),
    Return(Operand),
    Label(u32),
    Abort(AbortKind),
    Unreachable,
}

#[derive(Clone, Debug, Default)]
pub struct Generics {
    pub parameter_count: u32,
    pub terms: Vec<Term>,
}

#[derive(Clone, Debug)]
pub enum Entry {
    Start,
    Resume(Place, Local, u32),
}

#[derive(Clone, Debug)]
pub struct Function {
    pub generics: Generics,
    pub parameters: Vec<Ty>,
    pub result: Ty,
    pub variables: Vec<Ty>,
    pub entry: Entry,
    pub body: Body,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    Rust,
    CPayloads,
    Overlaid,
}

#[derive(Clone, Debug)]
pub struct Repr {
    pub orders: Vec<Vec<u32>>,
    pub discriminants: Vec<i64>,
    pub tag: Option<IntTy>,
    pub align: u64,
    pub valid: Option<(u64, u64)>,
    pub pack: Option<u64>,
    pub form: Form,
}

#[derive(Clone, Debug)]
pub struct TypeDefinition {
    pub generics: Generics,
    pub variants: Vec<Vec<Ty>>,
    pub repr: Repr,
    pub hides_niche: bool,
}

#[derive(Clone, Debug)]
pub struct Method {
    pub function: ItemId,
    pub arguments: Vec<TermIndex>,
}

#[derive(Clone, Debug)]
pub enum ImplConstant {
    InStatic(ItemId),
    Forwarded(TermIndex, ItemId, u32),
    ConstParameter(TermIndex),
}

#[derive(Clone, Debug)]
pub struct Impl {
    pub trait_id: ItemId,
    pub generics: Generics,
    pub parts: Vec<TermIndex>,
    pub constants: Vec<ImplConstant>,
    pub methods: Vec<Method>,
}

#[derive(Clone, Debug)]
pub struct ThreadLocal {
    pub terms: Vec<Term>,
    pub ty: Ty,
}

#[derive(Clone, Debug)]
pub enum Constant {
    Scalar(Ty, u128),
    Aggregate(Ty, u32, Vec<Constant>),
    Function(ItemId, Vec<TermIndex>),
    Table(TermIndex),
    Static(ItemId, u64),
    Repeat(Ty, u64, Box<Constant>),
}

#[derive(Clone, Debug)]
pub struct Static {
    pub id: ItemId,
    pub terms: Vec<Term>,
    pub ty: Ty,
    pub initial: Constant,
    pub writable: bool,
}

#[derive(Clone, Debug)]
pub enum Declaration {
    Type(TypeDefinition),
    Impl(Impl),
    ThreadLocal(ThreadLocal),
    Static(Static),
}

#[derive(Debug, Default)]
pub struct Unit {
    pub functions: Vec<(ItemId, String, Function)>,
    pub declarations: Vec<(ItemId, String, Declaration)>,
    pub foreign: Vec<String>,
}
