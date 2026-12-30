//! Translation validation of scalar and byte-stream LLVM kernels.
//!
//! Interpret the *actual* module twice (before and after optimization). The
//! verifier supplies LLVM-verified SSA; this decoder is intentionally strict
//! about the smaller set of instructions, address spaces, attributes, and
//! intrinsics for which it can produce obligations. No code is executed.
//! Every branch partitions the incoming path, including paths into traps.

mod arith;
mod assume;
mod loops;
mod memory;
mod metadata;
mod parse;

use super::sym::*;
use crate::target::Target;
use arith::*;
use memory::*;
use metadata::Metadata;
use parse::*;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
fn ensure(ok: bool, reason: &str) -> Result<()> {
    if ok { Ok(()) } else { Err(reason.into()) }
}

struct Engine<'a> {
    module: Module<'a>,
    sig: &'a Sig,
    args: &'a [Bv],
    extend_result: bool,
    darwin: bool,
    steps: Cell<usize>,
    backedge_limit: Option<u32>,
}

#[derive(Clone)]
struct Frame {
    state: State,
    regs: BTreeMap<String, Val>,
    stack: Vec<Slot>,
    // Ancestor slots are read-only except for the single private result
    // of a void helper. That slot can contain integer fields and padding
    // but never a pointer into a frame which is about to disappear.
    floor: usize,
    out: Option<usize>,
    heap: bool,
    // Only the root has a checked Rust borrowing signature. IR attributes or
    // a helper call by themselves cannot establish an exclusive borrow.
    exclusive: Option<usize>,
    returned: Option<Bv>,
}

enum Stop {
    Ret(State, Val, Option<(usize, Slot)>),
    Cut(String, Frame),
    Bad(State),
}

impl Stop {
    fn bad(mut state: State) -> Self {
        state.require(&Bv::bool(false));
        Self::Bad(state)
    }
    fn exit(self, width: u32) -> Result<Exit> {
        match self {
            Self::Bad(state) => Ok(Exit {
                state,
                value: Bv::lit(width.max(1), 0),
            }),
            Self::Ret(state, Val::Void, None) if width == 0 => Ok(Exit {
                state,
                value: Bv::bool(false),
            }),
            Self::Ret(_, _, None) if width == 0 => Err("unexpected LLVM scalar result".into()),
            Self::Ret(_, _, Some(_)) => Err("unexpected private LLVM result at entry".into()),
            Self::Ret(state, v, None) => Ok(Exit {
                state,
                value: v.lane()?.x.clone(),
            }),
            Self::Cut(..) => Err("unexpected LLVM loop".into()),
        }
    }
}

impl Frame {
    fn value(&self, m: &Module, ty: Ty, c: &mut Cur) -> Result<Val> {
        let token = c.next()?;
        let v = if token.starts_with('%') {
            self.regs
                .get(token)
                .ok_or_else(|| format!("unknown or non-live LLVM value {token}"))?
                .clone()
        } else if m.globals.contains(token) {
            Val::Ptr(Pointer::new(Origin::Constant(token.into())))
        } else if token == "poison" {
            let Ty::Int(bits, n) = ty else {
                return Err("unsupported LLVM poison".into());
            };
            Val::Int(vec![
                Lane {
                    x: Bv::lit(bits, 0),
                    ok: Bv::bool(false)
                };
                n
            ])
        } else if token == "<" {
            // LLVM 19 spells splats as complete typed lane lists. Decode
            // every element, including any differing lane in a changed IR.
            let Ty::Int(bits, n) = ty else {
                return Err("expected LLVM vector".into());
            };
            ensure(n > 1, "unexpected LLVM scalar list")?;
            let mut lanes = Vec::with_capacity(n);
            for i in 0..n {
                if i > 0 {
                    c.take(",")?;
                }
                ensure(c.width()? == bits, "bad LLVM lane type")?;
                lanes.push(if c.eat("poison") {
                    Lane {
                        x: Bv::lit(bits, 0),
                        ok: Bv::bool(false),
                    }
                } else {
                    Lane::new(literal(bits, c.next()?)?)
                });
            }
            c.take(">")?;
            Val::Int(lanes)
        } else if token == "zeroinitializer" {
            let Ty::Int(bits, n) = ty else {
                return Err("unsupported LLVM zero initializer".into());
            };
            Val::Int(vec![Lane::new(Bv::lit(bits, 0)); n])
        } else if token == "splat" {
            let Ty::Int(bits, n) = ty else {
                return Err("expected LLVM vector".into());
            };
            c.take("(")?;
            ensure(c.width()? == bits, "invalid LLVM splat")?;
            let v = literal(bits, c.next()?)?;
            c.take(")")?;
            Val::Int(vec![Lane::new(v); n])
        } else {
            let Ty::Int(bits, 1) = ty else {
                return Err(format!("unsupported LLVM constant {token}"));
            };
            Val::scalar(literal(bits, token)?)
        };
        ensure(v.ty() == ty, "LLVM operand type mismatch")?;
        Ok(v)
    }
    fn typed(&self, m: &Module, c: &mut Cur) -> Result<Val> {
        let ty = c.ty()?;
        self.value(m, ty, c)
    }
    fn assign(&mut self, dest: Option<&str>, v: Val) -> Result<()> {
        match dest {
            Some(id) if v.ty() != Ty::Void => {
                self.regs.insert(id.into(), v);
            }
            None if v.ty() == Ty::Void => {}
            _ => return Err("invalid LLVM assignment".into()),
        }
        Ok(())
    }
    fn attrs(&mut self, e: &Engine, a: &Attrs, v: &mut Val) -> Result<()> {
        v.demand(&mut self.state);
        if let Some((lo, hi)) = &a.range {
            let x = &v.lane()?.x;
            ensure(
                lo.bits() == x.bits() && hi.bits() == x.bits() && lo != hi,
                "invalid LLVM range",
            )?;
            // LLVM half-open ranges can wrap through zero.
            self.state.require(&x.in_range(lo, hi));
        }
        if let Some((bytes, or_null)) = a.dereferenceable {
            v.ptr()?
                .accessible(e, self, &Bv::lit(64, bytes.into()), or_null)?;
        }
        if a.nonnull || a.align.is_some() || a.readonly || a.writeonly || a.noalias || a.nocapture {
            let Val::Ptr(p) = v else {
                return Err("pointer attribute on non-pointer".into());
            };
            p.check(e, self, a.nonnull, a.align.unwrap_or(1))?;
            p.read &= !a.writeonly;
            p.write &= !a.readonly;
        }
        Ok(())
    }

    fn phis(&mut self, e: &Engine, block: &[Inst], pred: &str) -> Result<usize> {
        // All incoming operands refer to the same predecessor frame.
        let mut updates = Vec::new();
        for i in block.iter().take_while(|i| i.op == "phi") {
            let mut c = Cur(&i.args);
            let ty = c.ty()?;
            let mut selected = None;
            loop {
                c.take("[")?;
                let token = c.next()?;
                c.take(",")?;
                let from = c
                    .next()?
                    .strip_prefix('%')
                    .ok_or("invalid LLVM phi label")?;
                c.take("]")?;
                if from == pred {
                    ensure(selected.is_none_or(|t| t == token), "ambiguous LLVM phi")?;
                    selected = Some(token);
                }
                if !c.eat(",") {
                    break;
                }
            }
            c.end()?;
            let token = selected.ok_or("missing LLVM phi input")?;
            updates.push((i.dest, self.value(&e.module, ty, &mut Cur(&[token]))?));
        }
        let count = updates.len();
        for (dest, v) in updates {
            self.assign(dest, v)?
        }
        Ok(count)
    }
}

impl<'a> Engine<'a> {
    fn new(
        text: &'a str,
        sig: &'a Sig,
        args: &'a [Bv],
        target: Target,
        darwin: bool,
    ) -> Result<Self> {
        ensure(
            args.len() == sig.params.len() && matches!(sig.ret, 0 | 1 | 8 | 16 | 32 | 64),
            "invalid LLVM signature",
        )?;
        for (p, x) in sig.params.iter().zip(args) {
            ensure(x.bits() == p.bits(), "invalid LLVM parameter width")?;
            if let Param::Ptr { len, .. } = p {
                ensure(
                    matches!(sig.params.get(*len), Some(Param::Int { bits: 64, .. })),
                    "missing LLVM slice length",
                )?;
            }
        }
        Ok(Self {
            module: Module::new(text, target, darwin)?,
            sig,
            args,
            darwin,
            extend_result: darwin || target == Target::X86_64,
            steps: Cell::new(0),
            backedge_limit: None,
        })
    }
    fn root(&self) -> Result<(Function<'a>, Frame)> {
        let f = self.module.function(&format!("@{}", self.sig.name))?;
        let expected = if self.sig.ret == 0 {
            Ty::Void
        } else {
            Ty::Int(self.sig.ret, 1)
        };
        ensure(
            !f.internal && f.ret == expected,
            "LLVM export or return type mismatch",
        )?;
        let ext = |bits: u32, signed: bool, extend: bool| {
            (bits != 0 && bits < 32 && extend).then_some(signed)
        };
        ensure(
            f.attrs.signed == ext(self.sig.ret, self.sig.signed, self.extend_result),
            "LLVM return ABI extension mismatch",
        )?;
        let mut vals = Vec::new();
        for (i, (_, _, a)) in f.params.iter().enumerate() {
            let p = self.sig.params.get(i).ok_or("too many LLVM arguments")?;
            vals.push(match p {
                Param::Ptr { writable, .. } => {
                    ensure(a.signed.is_none(), "invalid pointer ABI extension")?;
                    let mut p = Pointer::new(Origin::Slice(i));
                    p.write = *writable;
                    Val::Ptr(p)
                }
                Param::Int { bits, signed } => {
                    ensure(
                        a.signed == ext(*bits, *signed, self.darwin),
                        "LLVM argument ABI extension mismatch",
                    )?;
                    Val::scalar(self.args[i].clone())
                }
            });
        }
        ensure(vals.len() == self.args.len(), "too few LLVM arguments")?;
        let mut frame = self.setup(&f, vals, State::new(), Vec::new())?;
        let mut mutable = self
            .sig
            .params
            .iter()
            .enumerate()
            .filter_map(|(i, p)| matches!(p, Param::Ptr { writable: true, .. }).then_some(i));
        if let Some(i) = mutable.next()
            && mutable.next().is_none()
            && f.params[i].2.noalias
        {
            frame.exclusive = Some(i);
        }
        Ok((f, frame))
    }
    fn setup(&self, f: &Function, vals: Vec<Val>, state: State, stack: Vec<Slot>) -> Result<Frame> {
        let heap = vals.iter().any(|v| {
            matches!(
                v,
                Val::Ptr(Pointer {
                    origin: Origin::Slice(_),
                    ..
                })
            )
        });
        let mut frame = Frame {
            state,
            regs: BTreeMap::new(),
            floor: stack.len(),
            out: None,
            stack,
            heap,
            exclusive: None,
            returned: None,
        };
        // A pointer found inside an argument is not itself a pointer
        // argument. An argmem-only helper cannot use that pointer to read
        // some other allocation. Restrict the inherited snapshot, keeping
        // explicit arguments and the caller's original frame intact.
        // A stack copy, GEP or nested call preserves these restrictions.
        for slot in &mut frame.stack {
            for cell in slot.cells.values_mut() {
                if let Val::Ptr(p) = cell {
                    p.read = false;
                    p.write = false;
                }
            }
        }
        ensure(vals.len() == f.params.len(), "wrong LLVM argument count")?;
        for ((id, ty, a), mut v) in f.params.iter().zip(vals) {
            ensure(v.ty() == *ty, "LLVM argument type mismatch")?;
            if let Val::Ptr(p) = &mut v {
                p.read &= f.allow_read;
                p.write &= f.allow_write;
            }
            frame.attrs(self, a, &mut v)?;
            if a.returned {
                ensure(
                    f.ret == *ty && frame.returned.is_none(),
                    "invalid LLVM returned parameter",
                )?;
                frame.returned = Some(v.lane()?.x.clone());
            }
            frame.assign(Some(id), v)?;
        }
        Ok(frame)
    }

    fn call(
        &self,
        frame: Frame,
        i: &Inst,
        depth: usize,
        ends: &mut Vec<Stop>,
    ) -> Result<Vec<Frame>> {
        let mut frame = frame;
        let mut c = Cur(&i.args);
        let result_attrs = c.attrs()?;
        ensure(!result_attrs.returned, "unexpected returned on LLVM call")?;
        let ty = c.ty()?;
        let name = c.next()?;
        c.take("(")?;
        let mut args = Vec::new();
        let mut extensions = Vec::new();
        if !c.eat(")") {
            loop {
                let t = c.ty()?;
                let attr = c.attrs()?;
                ensure(
                    !attr.noalias && !attr.returned,
                    "unsupported LLVM call-site attribute",
                )?;
                extensions.push(attr.signed);
                let mut v = frame.value(&self.module, t, &mut c)?;
                frame.attrs(self, &attr, &mut v)?;
                args.push(v);
                if c.eat(")") {
                    break;
                }
                c.take(",")?;
            }
        }
        if name.starts_with("@llvm.") {
            ensure(
                result_attrs.signed.is_none() && extensions.iter().all(Option::is_none),
                "unexpected LLVM intrinsic ABI extension",
            )?;
            self.module.intrinsic(name, args.len())?;
        }
        if name == "@llvm.assume" && c.eat("[") {
            ensure(
                matches!(args.as_slice(), [v] if v.ty() == Ty::Int(1,1)
                && v.lane()?.x.constant() == Some(1)),
                "LLVM assume bundles require true",
            )?;
            frame.bundles(self, &mut c)?;
        }
        let metadata = Metadata::read(&self.module, &mut c, ty, false)?;
        c.end()?;
        let mut val = match name {
            "@llvm.assume" => {
                ensure(
                    args.len() == 1 && args[0].ty() == Ty::Int(1, 1),
                    "bad LLVM assumption",
                )?;
                frame.state.require(&args[0].lane()?.x);
                Val::Void
            }
            "@llvm.memcpy.p0.p0.i64" | "@llvm.memmove.p0.p0.i64" => {
                frame.transfer(self, &args, name.contains("memmove"))?;
                Val::Void
            }
            "@llvm.lifetime.start.p0" | "@llvm.lifetime.end.p0" => {
                frame.lifetime(&args, name.contains("start"))?;
                Val::Void
            }
            _ if name.starts_with("@llvm.") => intrinsic(name, &args, ty)?,
            _ => {
                ensure(depth < 8, "recursive or deep LLVM call")?;
                let callee = self.module.function(name)?;
                ensure(
                    self.darwin || callee.internal || callee.hidden,
                    "interposable LLVM helper",
                )?;
                // The only pointer-accepting helpers in this subset take
                // one slice or private argument. No pointer can escape.
                // The call and the definition must agree on every ABI
                // attribute. An internal narrow argument can also use
                // LLVM's unextended convention on both sides.
                let extension = |ty, declared: Option<bool>, used, required| {
                    declared == used
                        && match ty {
                            Ty::Int(1 | 8 | 16, 1) => {
                                callee.internal || declared.is_some() == required
                            }
                            Ty::Int(32 | 64, 1) | Ty::Void | Ty::Ptr => declared.is_none(),
                            _ => false,
                        }
                };
                ensure(
                    args.iter().filter(|a| a.ty() == Ty::Ptr).count() <= 1
                        && matches!(ty, Ty::Void | Ty::Int(_, 1))
                        && callee.ret == ty
                        && extension(
                            ty,
                            callee.attrs.signed,
                            result_attrs.signed,
                            self.extend_result,
                        )
                        && callee.params.len() == extensions.len()
                        && callee
                            .params
                            .iter()
                            .zip(extensions)
                            .all(|((_, t, a), used)| {
                                matches!(t, Ty::Ptr | Ty::Int(_, 1))
                                    && extension(*t, a.signed, used, self.darwin)
                            }),
                    "unsupported or mismatched LLVM helper ABI",
                )?;
                // A tuple returned by mir-llvm is written through the
                // first argument. Scope permission to this call, this one
                // allocation and this return path. Ordinary access checks
                // still enforce alignment, read/write attributes and bounds.
                let out = match args.first() {
                    Some(Val::Ptr(Pointer {
                        origin: Origin::Stack(id),
                        offset,
                        write: true,
                        ..
                    })) if ty == Ty::Void
                        && offset.constant() == Some(0)
                        && (*id >= frame.floor || frame.out == Some(*id))
                        && frame.stack.get(*id).is_some_and(Slot::integers_only) =>
                    {
                        Some(*id)
                    }
                    _ => None,
                };
                let mut nested =
                    self.setup(&callee, args, frame.state.clone(), frame.stack.clone())?;
                nested.out = out;
                nested.heap &= frame.heap;
                let mut next = Vec::new();
                for stop in self.run(&callee, nested, None, &BTreeSet::new(), depth + 1)? {
                    match stop {
                        Stop::Ret(state, mut v, written) => {
                            let mut resumed = frame.clone();
                            if let Some((id, slot)) = written {
                                ensure(
                                    out == Some(id) && slot.integers_only(),
                                    "invalid LLVM output slot",
                                )?;
                                resumed.stack[id] = slot;
                            }
                            resumed.state = state;
                            metadata.apply(&mut v, &mut resumed.state)?;
                            resumed.attrs(self, &result_attrs, &mut v)?;
                            resumed.assign(i.dest, v)?;
                            next.push(resumed);
                        }
                        Stop::Bad(state) => ends.push(Stop::Bad(state)),
                        Stop::Cut(..) => return Err("nested LLVM cutpoint".into()),
                    }
                }
                return Ok(next);
            }
        };
        ensure(val.ty() == ty, "wrong LLVM intrinsic result")?;
        metadata.apply(&mut val, &mut frame.state)?;
        frame.attrs(self, &result_attrs, &mut val)?;
        frame.assign(i.dest, val)?;
        Ok(vec![frame])
    }

    fn instruction(&self, f: &Function, frame: &mut Frame, i: &Inst, entry: bool) -> Result<()> {
        let mut c = Cur(&i.args);
        let v = match i.op {
            "alloca" => {
                ensure(entry, "non-entry LLVM allocation")?;
                frame.alloca(
                    &mut c,
                    !f.lifetimes
                        .contains(i.dest.ok_or("anonymous LLVM allocation")?),
                )?
            }
            "load" => {
                let mut v = frame.memory(self, &mut c, false)?;
                Metadata::read(&self.module, &mut c, v.ty(), true)?
                    .apply(&mut v, &mut frame.state)?;
                v
            }
            "store" => frame.memory(self, &mut c, true)?,
            "getelementptr" => frame.gep(self, &mut c)?,
            op => frame.arith(&self.module, op, &mut c)?,
        };
        c.end()?;
        frame.assign(i.dest, v)
    }

    fn branches(&self, frame: &mut Frame, i: &Inst) -> Result<Vec<(String, Bv)>> {
        let mut c = Cur(&i.args);
        let label = |c: &mut Cur| -> Result<String> {
            c.take("label")?;
            Ok(c.next()?
                .strip_prefix('%')
                .ok_or("invalid LLVM label")?
                .into())
        };
        let mut jumps = Vec::new();
        if i.op == "br" && c.0.first() == Some(&"label") {
            jumps.push((label(&mut c)?, Bv::bool(true)));
        } else {
            let width = c.width()?;
            let val = frame.value(&self.module, Ty::Int(width, 1), &mut c)?;
            val.demand(&mut frame.state);
            let x = &val.lane()?.x;
            c.take(",")?;
            let first = label(&mut c)?;
            if i.op == "br" {
                ensure(width == 1, "non-boolean LLVM branch")?;
                c.take(",")?;
                jumps.push((first, x.clone()));
                jumps.push((label(&mut c)?, x.not()));
            } else {
                c.take("[")?;
                let mut default = Bv::bool(true);
                while !c.eat("]") {
                    ensure(c.width()? == width, "mismatched LLVM switch")?;
                    let eq = x.eqv(&literal(width, c.next()?)?);
                    c.take(",")?;
                    jumps.push((label(&mut c)?, eq.clone()));
                    default = default.and(&eq.not());
                }
                jumps.push((first, default));
            }
        }
        while c.eat(",") {
            ensure(
                matches!(c.next()?, "!prof" | "!llvm.loop") && c.next()?.starts_with('!'),
                "unsupported LLVM branch metadata",
            )?;
        }
        c.end()?;
        Ok(jumps)
    }

    // Split after PHIs. A segment starts *with* its carried state; the
    // incoming PHIs must not run a second time at the synthetic entry.
    fn run(
        &self,
        f: &Function,
        initial: Frame,
        start: Option<&str>,
        cuts: &BTreeSet<String>,
        depth: usize,
    ) -> Result<Vec<Stop>> {
        let mut pending = vec![(
            start.unwrap_or(f.entry).to_string(),
            String::new(),
            initial,
            BTreeSet::new(),
            start.is_some(),
            self.backedge_limit,
        )];
        let mut ends = Vec::new();
        while let Some((label, pred, mut frame, mut seen, resume, mut remaining)) = pending.pop() {
            self.steps.set(self.steps.get() + 1);
            ensure(
                self.steps.get() <= 200_000,
                "LLVM instruction budget exhausted",
            )?;
            let block = f
                .blocks
                .get(label.as_str())
                .ok_or_else(|| format!("missing LLVM block {label}"))?;
            // A short slice may only execute the scalar epilogue of a
            // vectorized reduction. Retain the entire incoming path to
            // any unmodeled vector operation as a coverage obligation, even
            // if the unknown value would not be used until a later block.
            if self.backedge_limit.is_some()
                && block
                    .iter()
                    .any(|i| i.args.first() == Some(&"<") && Cur(&i.args).ty().is_err())
            {
                frame.state.incomplete =
                    Some(format!("unsupported LLVM vector operation at {label}"));
                ends.push(Stop::bad(frame.state));
                continue;
            }
            let count = if resume {
                block.iter().take_while(|i| i.op == "phi").count()
            } else {
                frame.phis(self, block, &pred)?
            };
            if !resume && cuts.contains(&label) {
                ends.push(Stop::Cut(label, frame));
                continue;
            }
            if !seen.insert(label.clone()) {
                // A repeated block closes a cycle on this path. Preserve all
                // SSA and stack state, including the parallel PHIs just read.
                // Only the cycle detector resets. Never assume termination:
                // any input needing one more traversal must be ruled out.
                match remaining {
                    None => return Err("cycle outside LLVM induction cutpoints".into()),
                    Some(0) => {
                        frame.state.incomplete = Some(format!("LLVM expansion limit at {label}"));
                        ends.push(Stop::bad(frame.state));
                        continue;
                    }
                    Some(n) => remaining = Some(n - 1),
                }
                seen.clear();
                seen.insert(label.clone());
            }
            let (term, ops) = block[count..]
                .split_last()
                .ok_or("unterminated LLVM block")?;
            ensure(
                term.dest.is_none() && matches!(term.op, "br" | "switch" | "ret" | "unreachable"),
                "invalid LLVM terminator",
            )?;
            if term.op == "unreachable" {
                // The *whole* path must be infeasible. In particular we
                // never trust a function name to mean a panic or assume.
                ends.push(Stop::bad(frame.state));
                continue;
            }
            let mut frames = vec![frame];
            for i in ops {
                self.steps.set(self.steps.get() + frames.len());
                ensure(
                    self.steps.get() <= 200_000,
                    "LLVM instruction budget exhausted",
                )?;
                if i.op == "call" {
                    let mut next = Vec::new();
                    for frame in frames {
                        next.extend(self.call(frame, i, depth, &mut ends)?);
                    }
                    frames = next;
                } else {
                    for frame in &mut frames {
                        self.instruction(f, frame, i, label == f.entry)
                            .map_err(|err| format!("{label}: {} {:?}: {err}", i.op, i.args))?;
                    }
                }
            }
            for mut frame in frames {
                if term.op == "ret" {
                    let mut c = Cur(&term.args);
                    let mut v = if c.eat("void") {
                        Val::Void
                    } else {
                        frame.typed(&self.module, &mut c)?
                    };
                    c.end()?;
                    ensure(v.ty() == f.ret, "wrong LLVM return type")?;
                    frame.attrs(self, &f.attrs, &mut v)?;
                    // Prove the optimizer's promise on every exit. Never
                    // substitute the parameter for the actual return.
                    if let Some(argument) = &frame.returned {
                        frame.state.require(&v.lane()?.x.eqv(argument));
                    }
                    let written = frame.out.map(|id| (id, frame.stack.swap_remove(id)));
                    ends.push(Stop::Ret(frame.state, v, written));
                } else {
                    for (next, condition) in self.branches(&mut frame, term)? {
                        let mut fork = frame.clone();
                        fork.state.assume(&condition);
                        pending.push((next, label.clone(), fork, seen.clone(), false, remaining));
                    }
                }
            }
            ensure(
                pending.len() + ends.len() <= 4096,
                "LLVM path budget exhausted",
            )?;
        }
        ensure(!ends.is_empty(), "no LLVM exits")?;
        Ok(ends)
    }
}

#[cfg(test)]
pub fn lift(text: &str, sig: &Sig, args: &[Bv], target: Target, darwin: bool) -> Result<Vec<Exit>> {
    lift_bounded(text, sig, args, target, darwin, super::MAX_BACKEDGES)
}

pub(super) fn lift_bounded(
    text: &str,
    sig: &Sig,
    args: &[Bv],
    target: Target,
    darwin: bool,
    limit: u32,
) -> Result<Vec<Exit>> {
    let mut e = Engine::new(text, sig, args, target, darwin)?;
    // A pre-tested loop may execute the full budget and then its final
    // guard. The induction path in segments() uses no unrolling budget.
    e.backedge_limit = Some(limit);
    let (f, initial) = e.root()?;
    e.run(&f, initial, None, &BTreeSet::new(), 0)?
        .into_iter()
        .map(|s| s.exit(sig.ret))
        .collect()
}

pub use loops::segments;

/// The standalone LLVM command has no MIR types. It cannot infer a Rust
/// borrow, allocation bound or aliasing promise from an opaque pointer.
pub(super) fn scalar_exports(
    text: &str,
    abi: super::abi::Abi,
    selected: &BTreeSet<String>,
    facts: &BTreeMap<String, crate::proofs::FnProofFacts>,
) -> Result<Vec<super::contract::Spec>> {
    use crate::proofs::ParamFact;
    let m = Module::new(text, abi.target, abi.darwin)?;
    let mut names = selected.clone();
    if names.is_empty() {
        for key in m.defs.keys() {
            let name = key.strip_prefix('@').ok_or("bad LLVM symbol")?;
            ensure(super::contract::identifier(name), "unsupported LLVM symbol")?;
            names.insert(name.to_string());
        }
    }
    ensure(!names.is_empty(), "no matching functions found in LLVM IR")?;
    for name in facts.keys() {
        ensure(
            m.defs.contains_key(format!("@{name}").as_str()),
            "missing LLVM fact target",
        )?;
    }
    let width = |ty| match ty {
        Ty::Int(w @ (1 | 8 | 16 | 32 | 64), 1) => Ok(w),
        _ => Err("standalone TV requires integer scalar types".to_owned()),
    };
    let mut specs = Vec::new();
    for name in names {
        let f = m.function(&format!("@{name}"))?;
        ensure(!f.internal, "standalone TV needs a visible function")?;
        let facts = facts.get(&name).cloned().unwrap_or_default();
        let mut params = Vec::new();
        for (i, (_, ty, attr)) in f.params.iter().enumerate() {
            let range = facts.param_facts.iter().find_map(|(at, fact)| match fact {
                ParamFact::Range(r) if *at == i => Some(r.signed),
                _ => None,
            });
            params.push(Param::Int {
                bits: width(*ty)?,
                signed: attr.signed.or(range).unwrap_or(false),
            });
        }
        let ret = if f.ret == Ty::Void { 0 } else { width(f.ret)? };
        specs.push(super::contract::Spec {
            id: crate::program::item_id(&[&name]),
            path: name.clone(),
            sig: Sig {
                name,
                params,
                ret,
                signed: f
                    .attrs
                    .signed
                    .or(facts.ret_range.map(|r| r.signed))
                    .unwrap_or(false),
            },
            facts,
            comparisons: Vec::new(),
        });
    }
    Ok(specs)
}

#[cfg(test)]
mod tests;
