//! Symbolic execution of the actual instructions decoded from the emitted object.
//!
//! Only supported leaf sequences may return. In particular, clobbering a
//! callee-save register, failing to restore the stack, an unresolved
//! relocation, escaping the symbol or consuming undefined flags fails closed.
//! An unsupported path is a failed obligation, *not* a reason to drop a path.
use super::sym::{Body, Bv, Edge, End, Exit, Param, Plan, Segments, Sig, State};
use crate::target::Target;
use std::collections::{BTreeMap, BTreeSet};

mod arithmetic;
mod arm;
pub(super) use arithmetic::normalize;
mod decode;
pub(super) use decode::function_fingerprint;
mod encoding;
mod object;
pub(super) use object::bind_object;
mod loops;
mod x86;

use decode::{Code, Insn, branch, number};
type Result<T> = std::result::Result<T, String>;

struct Context<'a> {
    target: Target,
    darwin: bool,
    sig: &'a Sig,
    args: &'a [Bv],
    code: Code,
    backedge_limit: u32,
}

#[derive(Clone, Default)]
struct Flags {
    z: Option<Bv>,
    n: Option<Bv>,
    c: Option<Bv>,
    v: Option<Bv>,
}

impl Flags {
    fn result(r: &Bv) -> Self {
        Self {
            z: Some(r.eqv(&Bv::lit(r.bits(), 0))),
            n: Some(sign(r)),
            ..Self::default()
        }
    }

    fn logic(r: &Bv) -> Self {
        Self {
            c: Some(Bv::bool(false)),
            v: Some(Bv::bool(false)),
            ..Self::result(r)
        }
    }

    fn arith(a: &Bv, b: &Bv, r: &Bv, sub: bool, target: Target) -> Self {
        let carry = match (target, sub) {
            (Target::Aarch64, true) => a.uge(b),
            (_, true) => a.ult(b),
            (_, false) => r.ult(a),
        };
        let same = sign(a).eqv(&sign(b));
        let overflow = sign(a)
            .ne(&sign(r))
            .and(&if sub { same.not() } else { same });
        Self {
            c: Some(carry),
            v: Some(overflow),
            ..Self::result(r)
        }
    }

    fn condition(&self, cond: &str) -> Result<Bv> {
        let get = |b: &Option<Bv>| {
            b.clone()
                .ok_or_else(|| format!("undefined flag used by {cond}"))
        };
        let z = || get(&self.z);
        let c = || get(&self.c);
        let lt = || -> Result<_> { Ok(get(&self.n)?.ne(&get(&self.v)?)) };
        Ok(match cond {
            "eq" | "e" | "z" => z()?,
            "ne" | "nz" => z()?.not(),
            "mi" | "s" => get(&self.n)?,
            "pl" | "ns" => get(&self.n)?.not(),
            "vs" | "o" => get(&self.v)?,
            "vc" | "no" => get(&self.v)?.not(),
            "ge" => lt()?.not(),
            "gt" | "g" => lt()?.or(&z()?).not(),
            "lt" | "l" => lt()?,
            "le" => lt()?.or(&z()?),
            // ARM subtraction sets carry on no borrow. x86 sets CF on borrow.
            "hs" | "cs" | "b" | "c" => c()?,
            "lo" | "cc" | "ae" | "nc" => c()?.not(),
            "hi" => c()?.and(&z()?.not()),
            "ls" => c()?.not().or(&z()?),
            "a" => c()?.or(&z()?).not(),
            "be" => c()?.or(&z()?),
            _ => return Err(format!("unsupported condition {cond}")),
        })
    }
}

fn lanes(op: &str, bytes: u32, a: &Bv, b: &Bv) -> Result<Bv> {
    let lane = |k: u32| -> Result<Bv> {
        let x = a.extract(k * 8 + 7, k * 8);
        let y = b.extract(k * 8 + 7, k * 8);
        Ok(match op {
            "add" | "paddb" => x.add(&y),
            "and" | "pand" => x.and(&y),
            "cmhi" => x.ugt(&y).sext(8),
            "pminub" => x.ult(&y).ite(&x, &y),
            "pmaxub" => x.ugt(&y).ite(&x, &y),
            "pcmpeqb" => x.eqv(&y).sext(8),
            "pandn" => x.not().and(&y),
            _ => return Err(format!("unsupported byte-lane op {op}")),
        })
    };
    let mut out = lane(0)?;
    for k in 1..bytes {
        out = lane(k)?.concat(&out);
    }
    Ok(out.zext(128))
}

fn sign(x: &Bv) -> Bv {
    x.extract(x.bits() - 1, x.bits() - 1)
}

fn lit(bits: u32, n: u64) -> Bv {
    Bv::lit(bits, n as u128)
}

fn extend(x: &Bv, width: u32, signed: bool) -> Bv {
    if x.bits() >= width {
        x.trunc(width)
    } else if signed {
        x.sext(width)
    } else {
        x.zext(width)
    }
}

fn rotate_right(x: &Bv, count: u64) -> Bv {
    let bits = x.bits();
    let k = count % bits as u64;
    x.lshr(&lit(bits, k))
        .or(&x.shl(&lit(bits, bits as u64 - k)))
}

// ABI-private storage is disjoint from live caller allocations. Only
// these exact save/restore sequences can touch it. A cutpoint or return
// with an outstanding save is never a successfully modeled transition.
#[derive(Clone, Default)]
enum Save {
    #[default]
    Empty,
    // Zero denotes an implicit 16-byte pre-indexed save. A positive
    // size records a save in the top 16 bytes of a prior reservation.
    ArmPair(u64),
    ArmFrame(u64),
    X86(Bv),
    Reserved(u64),
}

#[derive(Clone)]
struct Machine {
    save: Save,
    // Only initialized bytes of the current private reservation can be
    // read. An SP-derived base is deliberately *not* an ordinary word.
    stack_bytes: BTreeMap<u64, Bv>,
    stack_bases: BTreeMap<String, u64>,
    regs: BTreeMap<String, Bv>,
    flags: Flags,
    state: State,
}

impl Machine {
    fn new() -> Self {
        Self {
            save: Save::Empty,
            stack_bytes: BTreeMap::new(),
            stack_bases: BTreeMap::new(),
            regs: BTreeMap::new(),
            flags: Flags::default(),
            state: State::new(),
        }
    }

    // Some leaf functions reserve room for a cold panic path. The
    // reservation is private. Keep local bytes apart from the A64
    // frame record. No escape of SP, call, nesting or cutpoint is permitted.
    fn adjust_stack(&mut self, op: &str, amount: &str, align: u64) -> Result<()> {
        let delta = number(amount)?;
        if !(1..=128).contains(&delta) || !delta.is_multiple_of(align) {
            return Err("unsupported private stack reservation".into());
        }
        self.save = match (op, &self.save) {
            ("sub", Save::Empty) => Save::Reserved(delta),
            ("add", Save::Reserved(bytes)) if *bytes == delta => {
                self.stack_bytes.clear();
                self.stack_bases.clear();
                Save::Empty
            }
            _ => return Err("unbalanced private stack reservation".into()),
        };
        Ok(())
    }

    fn private_size(&self) -> Result<u64> {
        match self.save {
            Save::Reserved(n) => Ok(n),
            Save::ArmPair(n) | Save::ArmFrame(n) if n >= 16 => Ok(n - 16),
            _ => Err("no private stack reservation".into()),
        }
    }

    fn save_byte(&mut self, offset: u64, byte: Bv) -> Result<()> {
        if offset >= self.private_size()? || byte.bits() != 8 {
            return Err("outside private stack bytes".into());
        }
        self.stack_bytes.insert(offset, byte);
        Ok(())
    }

    fn load_byte(&mut self, base: u64, index: Option<Bv>) -> Result<Bv> {
        if base >= self.private_size()? {
            return Err("invalid private stack base".into());
        }
        // Effective offsets use the target's 64-bit modular addition.
        // Do not assume the index is bounded or has been extended.
        let offset = match index {
            Some(i) => i.add(&lit(64, base)),
            None => lit(64, base),
        };
        self.state
            .local_byte(&offset, self.stack_bytes.iter().map(|(&k, v)| (k, v)))
    }

    fn read(&self, reg: &str, bits: u32) -> Result<Bv> {
        let v = self
            .regs
            .get(reg)
            .filter(|v| v.bits() >= bits)
            .ok_or_else(|| format!("missing {reg}:{bits}"))?;
        Ok(v.trunc(bits))
    }

    fn write(&mut self, reg: &str, x: Bv) {
        self.stack_bases.remove(reg);
        self.regs.insert(reg.to_owned(), x);
    }

    fn load(&mut self, ctx: &Context<'_>, addr: &Bv, bits: u32) -> Bv {
        self.state.access(ctx.sig, ctx.args, addr, bits / 8, false);
        self.state.mem.load(addr, bits)
    }

    fn store(&mut self, ctx: &Context<'_>, addr: &Bv, x: &Bv) {
        self.state
            .access(ctx.sig, ctx.args, addr, x.bits() / 8, true);
        self.state.mem.store(addr, x);
    }

    fn bad(mut self, ctx: &Context<'_>, why: String) -> Edge {
        self.state.incomplete = Some(why);
        self.state.require(&Bv::bool(false));
        Edge {
            state: self.state,
            end: End::Ret(lit(ctx.sig.observation_bits(), 0)),
        }
    }

    fn ret(&mut self, ctx: &Context<'_>) -> Result<Bv> {
        if !matches!(self.save, Save::Empty) {
            return Err("stack not restored".into());
        }
        if ctx.sig.ret == 0 {
            // There is no result register, but all memory effects,
            // control-flow checks and stack obligations still apply.
            return Ok(Bv::bool(false));
        }
        let reg = if ctx.target == Target::Aarch64 {
            "x0"
        } else {
            "rax"
        };
        let x = self.read(reg, 64)?;
        let value = x.trunc(ctx.sig.ret);
        if ctx.darwin && ctx.target == Target::Aarch64 && ctx.sig.ret < 32 {
            self.state
                .require(&x.trunc(32).eqv(&extend(&value, 32, ctx.sig.signed)));
        } else if ctx.sig.ret == 1 {
            // A Boolean is i1 in LLVM. A native caller observes the whole
            // lowest byte. In particular, 3 is not a representation of true.
            self.state.require(&x.trunc(8).eqv(&value.zext(8)));
        }
        Ok(value)
    }

    fn step(&mut self, ctx: &Context<'_>, i: &Insn) -> Result<Flow> {
        if i.relocated {
            return Err("unresolved object relocation".into());
        }
        match ctx.target {
            Target::Aarch64 => self.arm(ctx, i),
            Target::X86_64 => self.x86(ctx, i),
            _ => Err("unsupported ISA".into()),
        }
    }
}

enum Flow {
    Continue,
    Jump(u64),
    Branch(Bv, u64),
    Return,
}

impl<'a> Context<'a> {
    fn new(text: &str, sig: &'a Sig, args: &'a [Bv], target: Target, darwin: bool) -> Result<Self> {
        if sig.params.len() != args.len()
            || !matches!(sig.ret, 0 | 1 | 8 | 16 | 32 | 64)
            || sig
                .params
                .iter()
                .zip(args)
                .any(|(p, x)| !matches!(x.bits(), 1 | 8 | 16 | 32 | 64) || p.bits() != x.bits())
        {
            return Err("unsupported machine signature".into());
        }
        let code = decode::parse(text, &sig.name, target, darwin)?;
        Ok(Self {
            target,
            darwin,
            sig,
            args,
            code,
            backedge_limit: super::MAX_BACKEDGES,
        })
    }

    fn entry(&self) -> Result<Machine> {
        let mut m = Machine::new();
        let regs: &[&str] = match self.target {
            Target::Aarch64 => &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"],
            Target::X86_64 => &["rdi", "rsi", "rdx", "rcx", "r8", "r9"],
            _ => return Err("unsupported ABI".into()),
        };
        if self.args.len() > regs.len() {
            return Err("stack arguments unsupported".into());
        }
        for (i, ((x, p), reg)) in self.args.iter().zip(&self.sig.params).zip(regs).enumerate() {
            let signed = matches!(p, Param::Int { signed: true, .. });
            let low = if x.bits() < 32 && self.darwin {
                extend(x, 32, signed)
            } else if x.bits() == 1 {
                // AArch64 PCS and System V both define the low byte of a
                // Boolean to be 0 or 1. Bits above the byte remain arbitrary.
                x.zext(8)
            } else {
                x.clone()
            };
            // Do not assume the caller zeroes unconstrained high bits.
            let whole = if low.bits() < 64 {
                Bv::var(64 - low.bits(), &format!("asm_hi{i}")).concat(&low)
            } else {
                low
            };
            m.write(reg, whole);
        }
        Ok(m)
    }

    // Starting a segment at a cutpoint executes its first instruction. Every
    // subsequent arrival, including a back edge, must discharge the invariant.
    fn execute(
        &self,
        start: u64,
        machine: Machine,
        cuts: Option<&loops::Cuts>,
    ) -> Result<Vec<Edge>> {
        let mut todo = vec![(start, machine, BTreeSet::new(), 0u32)];
        let mut edges = vec![];
        let mut fuel = 65536;
        while let Some((mut pc, mut m, mut seen, mut iterations)) = todo.pop() {
            loop {
                if fuel == 0 || todo.len() + edges.len() > 4096 {
                    return Err("assembly path limit".into());
                }
                fuel -= 1;
                if let Some(cuts) = cuts
                    && (!seen.is_empty() || start == self.code.start)
                    && cuts.has(pc)
                {
                    if matches!(m.save, Save::Empty) {
                        edges.push(cuts.edge(pc, m, self)?);
                    } else {
                        edges.push(m.bad(self, "unmodeled stack across cutpoint".into()));
                    }
                    break;
                }
                if !seen.insert(pc) {
                    if cuts.is_some() {
                        return Err(format!("unrecognized assembly cycle at {pc:#x}"));
                    }
                    // Fixed-size loops can be proved by full expansion.
                    // The residual path must be UNSAT, just like a trap.
                    if iterations == self.backedge_limit {
                        edges.push(m.bad(self, format!("assembly expansion limit at {pc:#x}")));
                        break;
                    }
                    iterations += 1;
                    seen.clear();
                    seen.insert(pc);
                }
                let Some(i) = self.code.insns.get(&pc) else {
                    edges.push(m.bad(self, format!("control leaves the function at {pc:#x}")));
                    break;
                };
                match m.step(self, i) {
                    Ok(Flow::Continue) => pc = i.next,
                    Ok(Flow::Jump(dest)) => pc = dest,
                    Ok(Flow::Branch(test, dest)) => {
                        let mut yes = m.clone();
                        yes.state.assume(&test);
                        todo.push((dest, yes, seen.clone(), iterations));
                        m.state.assume(&test.not());
                        pc = i.next;
                    }
                    Ok(Flow::Return) => {
                        let edge = match m.ret(self) {
                            Ok(value) => Edge {
                                state: m.state,
                                end: End::Ret(value),
                            },
                            Err(error) => m.bad(self, format!("return at {pc:#x} ({error})")),
                        };
                        edges.push(edge);
                        break;
                    }
                    Err(error) => {
                        edges.push(m.bad(self, format!("{} at {pc:#x} ({error})", i.op)));
                        break;
                    }
                }
            }
        }
        Ok(edges)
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
    let mut ctx = Context::new(text, sig, args, target, darwin)?;
    ctx.backedge_limit = limit;
    ctx.execute(ctx.code.start, ctx.entry()?, None)?
        .into_iter()
        .map(|edge| {
            let End::Ret(value) = edge.end else {
                return Err("unexpected loop".into());
            };
            Ok(Exit {
                state: edge.state,
                value,
            })
        })
        .collect()
}

pub fn segments(
    text: &str,
    sig: &Sig,
    args: &[Bv],
    target: Target,
    darwin: bool,
    plan: &Plan,
) -> Result<Segments> {
    let ctx = Context::new(text, sig, args, target, darwin)?;
    loops::segments(&ctx, plan)
}

#[cfg(test)]
mod tests;
