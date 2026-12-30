//! Independent evaluator for the structured Rattle MIR read by mir-llvm.
//! Unsupported instructions never give a successful edge. In particular,
//! a panic helper in a compiler-generated bounds test must be unreachable.
//! The helper implementing the test itself is interpreted from the input
//! program, just like any other direct call.
use super::contract::{Contracts, Spec};
use super::sym::{self, Bv, Edge, End, Exit, Param, Plan, Segments, State};
use crate::mir::{
    BinaryOp as Op, Entry, Function, FunctionRef, IntTy, Intrinsic, ItemId, Local, Mode, Operand,
    Place, Projection, Rvalue, Statement, Ty, UnaryOp, WideOp,
};
use crate::program::Program;

type Result<T> = std::result::Result<T, String>;
mod induction;
mod storage;
pub(super) use induction::segments;

fn scalar(t: Ty) -> Result<(u32, bool)> {
    match t {
        Ty::Usize => Ok((64, false)),
        Ty::Isize => Ok((64, true)),
        Ty::Bool => Ok((1, false)),
        Ty::Int(i) => Ok((i.bits(), i.signed())),
        _ => Err(format!("noninteger MIR type {t:?}")),
    }
}

fn cast(x: &Bv, w: u32, signed: bool) -> Bv {
    if w <= x.bits() {
        x.trunc(w)
    } else if signed {
        x.sext(w)
    } else {
        x.zext(w)
    }
}

fn arithmetic(op: WideOp, x: &Bv, y: &Bv, signed: bool) -> Result<(Bv, Bv)> {
    let w = x.bits();
    // Signed byte products fit in either a halfword or a word. Use a
    // full 32-bit temporary for them, as with the native widening multiply.
    let product = matches!(op, WideOp::OverflowingMul);
    let wide = if signed && product {
        (w * 2).max(32)
    } else {
        w * 2
    };
    let a = cast(x, wide, signed);
    let b = cast(y, wide, signed);
    let full = match op {
        WideOp::OverflowingAdd => a.add(&b),
        WideOp::OverflowingSub => a.sub(&b),
        WideOp::OverflowingMul => a.mul(&b),
        _ => return Err("unsupported wide MIR operator".into()),
    };
    let r = full.trunc(w);
    let overflow = if signed && product && w == 64 {
        // All upper bits must be equal to the low word's sign bit.
        let sign = x.mul(y).extract(63, 63);
        full.extract(127, 64).ne(&sign.sext(64))
    } else {
        cast(&r, wide, signed).ne(&full)
    };
    Ok((r, overflow))
}

fn binary(state: &mut State, op: Op, ty: Ty, x: &Bv, y: &Bv) -> Result<Bv> {
    let (w, signed) = scalar(ty)?;
    if x.bits() != w || (y.bits() != w && !matches!(op, Op::Shl(_) | Op::Shr(_))) {
        return Err("MIR operand width mismatch".into());
    }
    use Op::*;
    Ok(match op {
        Add(mode) | Sub(mode) | Mul(mode) if matches!(mode, Mode::Wrapping | Mode::Strict) => {
            let wide = match op {
                Add(_) => WideOp::OverflowingAdd,
                Sub(_) => WideOp::OverflowingSub,
                _ => WideOp::OverflowingMul,
            };
            let (r, overflow) = arithmetic(wide, x, y, signed)?;
            if mode == Mode::Strict {
                state.require(&overflow.not());
            }
            r
        }
        Shl(Mode::Strict) | Shr(Mode::Strict) => {
            let width = w.max(y.bits());
            state.require(&y.zext(width).ult(&Bv::lit(width, w.into())));
            let y = cast(y, w, false);
            if matches!(op, Shl(_)) {
                x.shl(&y)
            } else if signed {
                x.ashr(&y)
            } else {
                x.lshr(&y)
            }
        }
        Div(Mode::Strict) | Rem(Mode::Strict) => {
            state.require(&y.ne(&Bv::lit(w, 0)));
            if signed {
                let min = Bv::lit(w, 1u128 << (w - 1));
                state.require(&x.ne(&min).or(&y.ne(&Bv::lit(w, u128::MAX))));
            }
            match (op, signed) {
                (Div(_), true) => x.sdiv(y),
                (Div(_), false) => x.udiv(y),
                (_, true) => x.srem(y),
                (_, false) => x.urem(y),
            }
        }
        BitAnd => x.and(y),
        BitOr => x.or(y),
        BitXor => x.xor(y),
        BitNand => x.and(y).not(),
        Eq => x.eqv(y),
        Ne => x.ne(y),
        Lt if signed => x.slt(y),
        Le if signed => x.sle(y),
        Gt if signed => x.sgt(y),
        Ge if signed => x.sge(y),
        Lt => x.ult(y),
        Le => x.ule(y),
        Gt => x.ugt(y),
        Ge => x.uge(y),
        _ => return Err(format!("unsupported MIR operation {op:?}")),
    })
}

#[derive(Clone)]
enum Value {
    Word(Ty, Bv),
    Aggregate(u32, Vec<Value>),
    Pointer { base: usize, offset: Bv },
    Array(Ty, Vec<Bv>),
    Private(usize, Option<Bv>),
    Static(ItemId),
    Unit,
}

impl Value {
    fn word(&self) -> Result<&Bv> {
        if let Self::Word(_, x) = self {
            Ok(x)
        } else {
            Err("expected a MIR scalar".into())
        }
    }

    fn check(&self, ty: Ty) -> Result<()> {
        match self {
            Self::Word(actual, x) if *actual == ty && scalar(ty)?.0 == x.bits() => Ok(()),
            Self::Unit if ty == Ty::Unit => Ok(()),
            Self::Pointer { .. } | Self::Private(..) | Self::Static(_)
                if matches!(ty, Ty::RawPointer | Ty::NonNull) =>
            {
                Ok(())
            }
            Self::Array(actual, _) if *actual == ty => Ok(()),
            Self::Aggregate(..) if matches!(ty, Ty::Term(_)) => Ok(()),
            _ => Err(format!("MIR value does not match {ty:?}")),
        }
    }
}

#[derive(Clone)]
enum Flow {
    Run,
    Break(u32),
    Return(Value),
    Fault,
}

#[derive(Clone)]
struct Frame {
    locals: Vec<Option<Value>>,
    types: std::rc::Rc<[Ty]>,
    flow: Flow,
    state: State,
    accessed: bool,
    slots: Vec<Option<storage::Slot>>,
}

impl Frame {
    fn new(f: &Function, params: Vec<Value>, state: State) -> Result<Self> {
        if params.len() != f.parameters.len() || !matches!(f.entry, Entry::Start) {
            return Err("unsupported MIR entry".into());
        }
        for (value, &ty) in params.iter().zip(&f.parameters) {
            if value.frame_bound() {
                return Err("MIR local storage crosses a call".into());
            }
            value.check(ty)?;
        }
        let types = f.parameters.iter().chain(&f.variables).copied().collect();
        let mut locals: Vec<_> = params.into_iter().map(Some).collect();
        locals.resize(locals.len() + f.variables.len(), None);
        Ok(Self {
            locals,
            types,
            flow: Flow::Run,
            state,
            accessed: false,
            slots: vec![],
        })
    }
    fn set(&mut self, i: Local, v: Value) -> Result<()> {
        v.check(
            *self
                .types
                .get(i as usize)
                .ok_or("invalid MIR destination")?,
        )?;
        *self
            .locals
            .get_mut(i as usize)
            .ok_or("invalid MIR destination")? = Some(v);
        Ok(())
    }
    fn get(&self, x: Operand) -> Result<Value> {
        match x {
            Operand::Copy(i) => self
                .locals
                .get(i as usize)
                .and_then(|v| v.clone())
                .ok_or_else(|| format!("uninitialized MIR local {i}")),
            Operand::Constant(Ty::Unit, 0) => Ok(Value::Unit),
            Operand::Constant(ty, n) => {
                let (bits, _) = scalar(ty)?;
                if n.checked_shr(bits).unwrap_or(0) != 0 {
                    return Err(format!("constant does not fit MIR type {ty:?}"));
                }
                Ok(Value::Word(ty, Bv::lit(bits, n)))
            }
        }
    }
    fn word(&self, x: Operand) -> Result<Bv> {
        Ok(self.get(x)?.word()?.clone())
    }
    fn typed(&self, x: Operand, ty: Ty) -> Result<Bv> {
        let v = self.get(x)?;
        v.check(ty)?;
        Ok(v.word()?.clone())
    }
    fn fault(&mut self) {
        self.state.require(&Bv::bool(false));
        self.flow = Flow::Fault;
    }
    fn exit(self, width: u32) -> Result<Exit> {
        let value = match self.flow {
            Flow::Return(Value::Unit) if width == 0 => Bv::bool(false),
            Flow::Return(Value::Word(_, x)) if x.bits() == width => x,
            Flow::Fault => Bv::lit(width.max(1), 0),
            _ => return Err("MIR fell off a function or returned the wrong type".into()),
        };
        Ok(Exit {
            state: self.state,
            value,
        })
    }
}

struct Machine<'a> {
    program: &'a Program,
    contracts: &'a Contracts,
    spec: &'a Spec,
    args: &'a [Bv],
    budget: usize,
    backedge_limit: u32,
}

impl<'a> Machine<'a> {
    fn new(program: &'a Program, contracts: &'a Contracts, spec: &'a Spec, args: &'a [Bv]) -> Self {
        Self {
            program,
            contracts,
            spec,
            args,
            budget: 100_000,
            backedge_limit: super::MAX_BACKEDGES,
        }
    }

    fn start(&self, f: &Function) -> Result<Frame> {
        let mut values = Vec::new();
        let mut i = 0;
        while i < self.args.len() {
            match self.spec.sig.params[i] {
                Param::Ptr { len, .. } => {
                    values.push(Value::Aggregate(
                        0,
                        vec![
                            Value::Pointer {
                                base: i,
                                offset: Bv::lit(64, 0),
                            },
                            Value::Word(Ty::Usize, self.args[len].clone()),
                        ],
                    ));
                    i += 2;
                }
                Param::Int { .. } => {
                    let ty = *f.parameters.get(values.len()).ok_or("invalid signature")?;
                    values.push(Value::Word(ty, self.args[i].clone()));
                    i += 1;
                }
            }
        }
        Frame::new(f, values, State::new())
    }

    fn pointer(&self, f: &mut Frame, p: &Place, access: Option<bool>) -> Result<Value> {
        if p.ty != Ty::Int(IntTy::U8) {
            return Err("expected byte projection".into());
        }
        let Value::Pointer { base, mut offset } = f.get(p.pointer)? else {
            return Err("unproven MIR provenance".into());
        };
        let Param::Ptr { len, writable } = self.spec.sig.params[base] else {
            return Err("expected slice".into());
        };
        let n = &self.args[len];
        for projection in &p.projections {
            let Projection::Further(v) = projection else {
                return Err("unsupported MIR projection".into());
            };
            let delta = f.typed(*v, Ty::Usize)?;
            if delta.bits() != 64 {
                return Err("MIR pointer index must be usize".into());
            }
            f.state.require(&delta.ule(&n.sub(&offset)));
            offset = offset.add(&delta);
        }
        if let Some(store) = access {
            f.accessed = true;
            if store && !writable {
                return Err("MIR write through a shared reference".into());
            }
            f.state.require(&offset.ult(n));
            return Ok(Value::Word(Ty::Usize, self.args[base].add(&offset)));
        }
        Ok(Value::Pointer { base, offset })
    }

    fn private_byte(&self, f: &mut Frame, args: &[Operand], store: bool) -> Result<Value> {
        let Some(&pointer) = args.first() else {
            return Err("missing atomic address".into());
        };
        if self.spec.facts.atomic_order != Some(crate::proofs::ProvedAtomicOrder::Monotonic)
            || args.len() != 1 + usize::from(store)
        {
            return Err("invalid private atomic operation".into());
        }
        // Even a load requires the mutable borrow. The access is checked
        // for exclusive provenance and bounds before reducing to a byte.
        let byte = Ty::Int(IntTy::U8);
        let place = Place {
            pointer,
            ty: byte,
            projections: vec![],
        };
        let addr = self.pointer(f, &place, Some(true))?;
        if store {
            let value = f.typed(args[1], byte)?;
            f.state.mem.store(addr.word()?, &value);
            Ok(Value::Unit)
        } else {
            Ok(Value::Word(byte, f.state.mem.load(addr.word()?, 8)))
        }
    }

    fn eval(&self, owner: &Function, f: &mut Frame, r: &Rvalue, ty: Ty) -> Result<Value> {
        use Rvalue::*;
        Ok(match r {
            Operand(x) => f.get(*x)?,
            StaticPointer(id) if self.program.statics.contains_key(id) => Value::Static(*id),
            // A Boolean cast to any integer preserves the values 0 and 1.
            // Wider exact casts on other types have their own obligations.
            Cast(Ty::Bool, dst, x) if *dst != Ty::Bool => {
                let x = f.typed(*x, Ty::Bool)?;
                Value::Word(*dst, x.zext(scalar(*dst)?.0))
            }
            TruncatingCast(src, dst, x) => {
                let (bits, signed) = scalar(*src)?;
                let x = f.typed(*x, *src)?;
                if bits != x.bits() || *dst == Ty::Bool {
                    return Err("invalid MIR cast".into());
                }
                Value::Word(*dst, cast(&x, scalar(*dst)?.0, signed))
            }
            Unary(UnaryOp::Not, t, x) => Value::Word(*t, f.typed(*x, *t)?.not()),
            Unary(UnaryOp::Neg, t, x) if *t != Ty::Bool => Value::Word(*t, f.typed(*x, *t)?.neg()),
            Binary(op, t, a, b) => {
                let x = f.typed(*a, *t)?;
                let y = if matches!(op, Op::Shl(_) | Op::Shr(_)) {
                    let y = f.word(*b)?;
                    if y.bits() == 1 {
                        return Err("boolean shift count".into());
                    }
                    y
                } else {
                    f.typed(*b, *t)?
                };
                let comparison = matches!(op, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge);
                if *t == Ty::Bool
                    && !comparison
                    && !matches!(op, Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitNand)
                {
                    return Err("invalid boolean operation".into());
                }
                Value::Word(
                    if comparison { Ty::Bool } else { *t },
                    binary(&mut f.state, *op, *t, &x, &y)?,
                )
            }
            Intrinsic(
                crate::mir::Intrinsic::AtomicLoad(
                    crate::mir::Ordering::AcquireRelease,
                    Ty::Int(IntTy::U8),
                ),
                xs,
            ) => self.private_byte(f, xs, false)?,
            Intrinsic(
                crate::mir::Intrinsic::AtomicStore(
                    crate::mir::Ordering::AcquireRelease,
                    Ty::Int(IntTy::U8),
                ),
                xs,
            ) => self.private_byte(f, xs, true)?,
            Intrinsic(crate::mir::Intrinsic::Wide(op, _), xs) if xs.len() == 2 => {
                if ty == Ty::Bool {
                    return Err("invalid wide operand type".into());
                }
                let x = f.typed(xs[0], ty)?;
                let y = f.typed(xs[1], ty)?;
                if x.bits() != y.bits() {
                    return Err("mismatched wide operands".into());
                }
                let (r, ov) = arithmetic(*op, &x, &y, scalar(ty)?.1)?;
                Value::Aggregate(0, vec![Value::Word(ty, r), Value::Word(Ty::Bool, ov)])
            }
            Construct(t, tag, fields) if storage::length(owner, *t).is_some() => {
                if *tag != 0 || storage::length(owner, *t) != Some(fields.len()) {
                    return Err("wrong MIR array shape".into());
                }
                Value::Array(
                    *t,
                    fields
                        .iter()
                        .map(|x| f.typed(*x, Ty::Int(IntTy::U8)))
                        .collect::<Result<_>>()?,
                )
            }
            Construct(_, tag, fields) => Value::Aggregate(
                *tag,
                fields.iter().map(|x| f.get(*x)).collect::<Result<_>>()?,
            ),
            Extract(x, tag, i) => {
                let Value::Aggregate(actual, fields) = f.get(*x)? else {
                    return Err("expected MIR aggregate".into());
                };
                if tag != &actual {
                    return Err("wrong MIR variant".into());
                }
                fields.get(*i as usize).ok_or("missing field")?.clone()
            }
            AddressOf(p) => match f.get(p.pointer)? {
                Value::Private(id, None) => f.element(id, p)?,
                _ => self.pointer(f, p, None)?,
            },
            Load(p) => {
                if let Value::Private(id, Some(index)) = f.get(p.pointer)? {
                    return f.read_slot(id, &index, p);
                }
                let addr = self.pointer(f, p, Some(false))?;
                Value::Word(Ty::Int(IntTy::U8), f.state.mem.load(addr.word()?, 8))
            }
            _ => return Err(format!("unsupported MIR value {r:?}")),
        })
    }

    fn call(
        &mut self,
        mut f: Frame,
        dst: Local,
        id: ItemId,
        params: &[Operand],
        depth: u32,
    ) -> Result<Vec<Frame>> {
        let (name, g) = self
            .program
            .functions
            .get(&id)
            .ok_or("missing MIR callee")?;
        if depth >= 16 {
            return Err(format!("recursive call or excessive depth at {name}"));
        }
        let values = params
            .iter()
            .map(|x| f.get(*x))
            .collect::<Result<Vec<_>>>()?;
        let contract = self.contracts.specs.get(&id);
        if let Some(term) = contract {
            let words = values
                .iter()
                .map(|v| v.word().cloned())
                .collect::<Result<Vec<_>>>()?;
            f.state.require(&term.domain(&words)?);
        }
        let init = Frame::new(g, values, f.state.clone())?;
        let mut result = Vec::new();
        for out in self.body(g, &g.body, vec![init], depth + 1)? {
            let mut next = f.clone();
            next.state = out.state;
            next.accessed |= out.accessed;
            match out.flow {
                Flow::Return(v) => {
                    if let Some(term) = contract {
                        let post = match &v {
                            Value::Unit if term.sig.ret == 0 => term.post(&Bv::bool(false))?,
                            _ => term.post(v.word()?)?,
                        };
                        next.state.require(&post)
                    }
                    next.set(dst, v)?;
                }
                Flow::Fault => next.fault(),
                _ => return Err(format!("invalid MIR return in {name}")),
            }
            result.push(next);
        }
        Ok(result)
    }

    fn body(
        &mut self,
        owner: &Function,
        stmts: &[Statement],
        mut paths: Vec<Frame>,
        depth: u32,
    ) -> Result<Vec<Frame>> {
        use Statement::*;
        for (i, s) in stmts.iter().enumerate() {
            self.budget = self
                .budget
                .checked_sub(paths.len())
                .ok_or("MIR proof path limit")?;
            let mut next = Vec::new();
            for mut f in paths {
                if !matches!(f.flow, Flow::Run) {
                    next.push(f);
                    continue;
                }
                match s {
                    Assign(d, r) => {
                        let ty = if let Rvalue::Intrinsic(Intrinsic::Wide(_, _), xs) = r {
                            let ty = |x: &Operand| match x {
                                Operand::Constant(t, _) => Ok(*t),
                                Operand::Copy(l) => owner
                                    .parameters
                                    .iter()
                                    .chain(&owner.variables)
                                    .nth(*l as usize)
                                    .copied()
                                    .ok_or("invalid wide local"),
                            };
                            let [x, y] = xs.as_slice() else {
                                return Err("invalid wide operand count".into());
                            };
                            if ty(x)? != ty(y)? {
                                return Err("mismatched wide operand types".into());
                            }
                            ty(x)?
                        } else {
                            Ty::Unit
                        };
                        let v = self.eval(owner, &mut f, r, ty)?;
                        f.set(*d, v)?;
                    }
                    WithStorage(d, t, inner) => {
                        let len =
                            storage::length(owner, *t).ok_or("unsupported MIR storage type")?;
                        let id = f.allocate(*d, *t, len)?;
                        for mut path in self.body(owner, inner, vec![f], depth)? {
                            path.slots[id] = None;
                            next.push(path);
                        }
                        continue;
                    }
                    Store(p, value) => {
                        if let Value::Private(id, None) = f.get(p.pointer)? {
                            f.initialize(id, p, *value)?;
                            next.push(f);
                            continue;
                        }
                        let addr = self.pointer(&mut f, p, Some(true))?;
                        let value = f.typed(*value, Ty::Int(IntTy::U8))?;
                        if value.bits() != 8 {
                            return Err("invalid MIR byte store".into());
                        }
                        f.state.mem.store(addr.word()?, &value);
                    }
                    Cond(cond, t, e) => {
                        let c = f.word(*cond)?;
                        if c.bits() != 1 {
                            return Err("expected MIR bool".into());
                        }
                        let mut yes = f.clone();
                        yes.state.assume(&c);
                        f.state.assume(&c.not());
                        next.extend(self.body(owner, t, vec![yes], depth)?);
                        next.extend(self.body(owner, e, vec![f], depth)?);
                        continue;
                    }
                    Switch(x, arms, other) => {
                        let x = f.word(*x)?;
                        for arm in arms {
                            let mut hit = Bv::bool(false);
                            for &n in &arm.keys {
                                if n.checked_shr(x.bits()).unwrap_or(0) != 0 {
                                    return Err("out-of-range switch key".into());
                                }
                                hit = hit.or(&x.eqv(&Bv::lit(x.bits(), n)));
                            }
                            let mut selected = f.clone();
                            selected.state.assume(&hit);
                            f.state.assume(&hit.not());
                            next.extend(self.body(owner, &arm.body, vec![selected], depth)?);
                        }
                        next.extend(self.body(owner, other, vec![f], depth)?);
                        continue;
                    }
                    Block(b) => {
                        for mut out in self.body(owner, b, vec![f], depth)? {
                            out.flow = match out.flow {
                                Flow::Break(0) => Flow::Run,
                                Flow::Break(d) => Flow::Break(d - 1),
                                flow => flow,
                            };
                            next.push(out);
                        }
                        continue;
                    }
                    Loop(body) => {
                        // The extra visit allows the header to exit after
                        // the last iteration. Any path still live at the
                        // limit is an error that the solver must exclude.
                        let mut active = vec![f];
                        for _ in 0..=self.backedge_limit {
                            if active.is_empty() {
                                break;
                            }
                            let mut back = Vec::new();
                            for mut path in self.body(owner, body, active, depth)? {
                                match path.flow {
                                    Flow::Run | Flow::Break(0) => {
                                        path.flow = Flow::Run;
                                        back.push(path);
                                    }
                                    Flow::Break(n) => {
                                        path.flow = Flow::Break(n - 1);
                                        next.push(path);
                                    }
                                    _ => next.push(path),
                                }
                            }
                            active = back;
                        }
                        for mut path in active {
                            path.state.incomplete = Some("MIR expansion limit".into());
                            path.fault();
                            next.push(path);
                        }
                        continue;
                    }
                    // Reaching such a call cannot give a defined return. We
                    // demand proof of its unreachability even if it diverges.
                    Call(..) if matches!(stmts.get(i + 1), Some(Unreachable)) => f.fault(),
                    Call(dst, FunctionRef::Function(id, generics), params)
                        if generics
                            .iter()
                            .all(|g| matches!(g, crate::mir::GenericArg::Known(_))) =>
                    {
                        next.extend(self.call(f, *dst, *id, params, depth)?);
                        continue;
                    }
                    Exit(d) => f.flow = Flow::Break(*d),
                    Return(v) => {
                        let result = f.get(*v)?;
                        if result.frame_bound() {
                            return Err("MIR local storage escapes its frame".into());
                        }
                        result.check(owner.result)?;
                        f.flow = Flow::Return(result);
                    }
                    Abort(_) | Unreachable => f.fault(),
                    _ => return Err(format!("unsupported MIR control in {}", self.spec.path)),
                }
                next.push(f);
            }
            paths = next;
        }
        Ok(paths)
    }
}

pub(super) fn lift(
    program: &Program,
    contracts: &Contracts,
    spec: &Spec,
    args: &[Bv],
    limit: u32,
) -> Result<Vec<Exit>> {
    let f = &program.functions[&spec.id].1;
    let mut machine = Machine::new(program, contracts, spec, args);
    machine.backedge_limit = limit;
    let start = machine.start(f)?;
    machine
        .body(f, &f.body, vec![start], 0)?
        .into_iter()
        .map(|out| out.exit(spec.sig.ret))
        .collect()
}

#[cfg(test)]
mod tests;
