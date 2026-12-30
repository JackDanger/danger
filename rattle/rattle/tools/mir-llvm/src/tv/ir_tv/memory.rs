//! Preserve provenance through private stack cells and GEP. The TV heap
//! contains only the caller's bytes. No ptrtoint, local pointer escape, or
//! partially initialized load can make the abstract stack observable.

use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Origin {
    Slice(usize),
    Stack(usize),
    Constant(String),
}
#[derive(Clone, Debug)]
pub(super) struct Pointer {
    pub origin: Origin,
    pub offset: Bv,
    pub ok: Bv,
    pub read: bool,
    pub write: bool,
}
impl Pointer {
    pub fn new(origin: Origin) -> Self {
        Self {
            origin,
            offset: Bv::lit(64, 0),
            ok: Bv::bool(true),
            read: true,
            write: true,
        }
    }
    fn local(&self) -> Result<(usize, u32)> {
        let Origin::Stack(id) = self.origin else {
            return Err("expected private LLVM pointer".into());
        };
        let off = self
            .offset
            .constant()
            .and_then(|n| u32::try_from(n).ok())
            .ok_or("nonconstant LLVM stack offset")?;
        Ok((id, off))
    }
    fn length(&self, e: &Engine, f: &Frame) -> Result<Bv> {
        match self.origin {
            Origin::Stack(id) => Ok(Bv::lit(64, f.slot(id)?.size.into())),
            Origin::Slice(i) => {
                let Param::Ptr { len, .. } = e.sig.params[i] else {
                    return Err("lost LLVM provenance".into());
                };
                Ok(e.args[len].clone())
            }
            Origin::Constant(_) => Err("unsupported LLVM static access".into()),
        }
    }
    pub fn check(&self, e: &Engine, f: &mut Frame, nonnull: bool, align: u32) -> Result<()> {
        f.state.require(&self.ok);
        match self.origin {
            Origin::Stack(id) if self.offset.constant().is_none() => {
                let slot = f.slot(id)?;
                ensure(slot.align >= align, "invalid LLVM stack alignment")?;
                let end = Bv::lit(64, slot.size.into());
                f.state.require(&self.offset.ule(&end));
                if align > 1 {
                    f.state.require(
                        &self
                            .offset
                            .and(&Bv::lit(64, (align - 1).into()))
                            .eqv(&Bv::lit(64, 0)),
                    );
                }
            }
            Origin::Stack(_) => {
                let (id, off) = self.local()?;
                let slot = f.slot(id)?;
                ensure(
                    off <= slot.size && slot.align >= align && off.is_multiple_of(align),
                    "invalid LLVM stack address",
                )?;
            }
            Origin::Slice(i) => {
                let addr = e.args[i].add(&self.offset);
                if nonnull {
                    f.state.require(&addr.ne(&Bv::lit(64, 0)))
                }
                if align > 1 {
                    f.state.require(
                        &addr
                            .and(&Bv::lit(64, (align - 1).into()))
                            .eqv(&Bv::lit(64, 0)),
                    )
                }
            }
            Origin::Constant(_) => ensure(align == 1, "unknown LLVM static alignment")?,
        }
        Ok(())
    }
    // The pointer promise need not be followed by a load. Prove the
    // complete region belongs to this allocation, even on an unused
    // parameter and even if another parameter spans an adjacent region.
    pub fn accessible(&self, e: &Engine, f: &mut Frame, bytes: &Bv, or_null: bool) -> Result<()> {
        f.state.require(&self.ok);
        if bytes.constant() == Some(0) {
            return Ok(());
        }
        let n = self.length(e, f)?;
        let zero = Bv::lit(64, 0);
        let mut allowed = self.offset.ule(&n).and(&bytes.ule(&n.sub(&self.offset)));
        match self.origin {
            Origin::Slice(i) if or_null => {
                allowed = allowed.or(&e.args[i].add(&self.offset).eqv(&zero));
            }
            Origin::Stack(i) if !f.slot(i)?.active => allowed = Bv::bool(false),
            _ => {}
        }
        f.state.require(&bytes.eqv(&zero).or(&allowed));
        Ok(())
    }

    // For a stack allocation only the low bits implied by the declared
    // alignment are known. Reject stronger promises. A non-power-of-two
    // alignment has a zero-pointer exception outside this subset.
    pub fn aligned(&self, e: &Engine, f: &mut Frame, align: &Bv, offset: &Bv) -> Result<()> {
        f.state.require(&self.ok);
        let zero = Bv::lit(64, 0);
        let mask = align.sub(&Bv::lit(64, 1));
        f.state
            .require(&align.ne(&zero).and(&align.and(&mask).eqv(&zero)));
        let addr = match self.origin {
            Origin::Slice(i) => e.args[i].add(&self.offset),
            Origin::Stack(id) => {
                f.state
                    .require(&align.ule(&Bv::lit(64, f.slot(id)?.align.into())));
                self.offset.clone()
            }
            Origin::Constant(_) => return Err("unproved LLVM static alignment".into()),
        };
        f.state.require(&addr.sub(offset).and(&mask).eqv(&zero));
        Ok(())
    }
    fn access(
        &self,
        e: &Engine,
        f: &mut Frame,
        n: u32,
        align: u32,
        write: bool,
    ) -> Result<Option<Bv>> {
        self.check(e, f, true, align)?;
        ensure(
            if write { self.write } else { self.read },
            "LLVM memory attribute violation",
        )?;
        match self.origin {
            Origin::Constant(_) => Err("unsupported LLVM static access".into()),
            Origin::Stack(_) => {
                let (id, off) = self.local()?;
                let slot = f.slot(id)?;
                ensure(
                    !write || id >= f.floor || f.out == Some(id),
                    "mutating caller stack through helper",
                )?;
                ensure(
                    slot.active && n <= slot.size - off,
                    "invalid LLVM stack access",
                )?;
                Ok(None)
            }
            Origin::Slice(i) => {
                ensure(f.heap, "indirect LLVM heap access via private stack")?;
                // Byte offsets cannot escape one borrowed slice and re-enter
                // through another pointer, even when the addresses coincide.
                let len = self.length(e, f)?;
                let bytes = Bv::lit(64, n.into());
                f.state.require(
                    &self
                        .offset
                        .ule(&len)
                        .and(&bytes.ule(&len.sub(&self.offset))),
                );
                let addr = e.args[i].add(&self.offset);
                f.state.access(e.sig, e.args, &addr, n, write);
                Ok(Some(addr))
            }
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Slot {
    pub size: u32,
    pub align: u32,
    pub active: bool,
    pub cells: BTreeMap<u32, Val>,
}
impl Slot {
    pub fn integers_only(&self) -> bool {
        self.cells.values().all(|v| matches!(v, Val::Int(_)))
    }
    fn clear(&mut self, off: u32, n: u32) {
        self.cells
            .retain(|&k, v| k >= off + n || k + v.ty().bytes().unwrap_or(self.size) <= off)
    }
}

impl Frame {
    fn slot(&self, id: usize) -> Result<&Slot> {
        self.stack
            .get(id)
            .ok_or_else(|| "expired LLVM stack pointer".into())
    }

    pub fn alloca(&mut self, c: &mut Cur, active: bool) -> Result<Val> {
        c.take("[")?;
        let size = c.num()?;
        c.take("x")?;
        c.take("i8")?;
        c.take("]")?;
        c.take(",")?;
        c.take("align")?;
        let align = c.align()?;
        ensure(
            (1..=65536).contains(&size) && align <= 16 && self.stack.len() < 4096,
            "unsupported LLVM stack allocation",
        )?;
        let p = Pointer::new(Origin::Stack(self.stack.len()));
        self.stack.push(Slot {
            size,
            align,
            active,
            cells: BTreeMap::new(),
        });
        Ok(Val::Ptr(p))
    }
    pub fn lifetime(&mut self, args: &[Val], start: bool) -> Result<()> {
        let (p, explicit_size) = match args {
            [Val::Ptr(p)] => (p, None),
            [n, Val::Ptr(p)] if n.ty() == Ty::Int(64, 1) => (
                p,
                Some(n.lane()?.x.constant().ok_or("nonconstant LLVM lifetime")?),
            ),
            _ => return Err("invalid lifetime intrinsic".into()),
        };
        let (id, off) = p.local()?;
        if let Some(n) = explicit_size {
            ensure(
                n == u128::from(self.slot(id)?.size),
                "partial LLVM lifetime",
            )?;
        }
        self.state.require(&p.ok);
        ensure(
            id >= self.floor && off == 0 && self.slot(id)?.active != start,
            "unmatched LLVM lifetime marker",
        )?;
        self.stack[id].active = start;
        self.stack[id].cells.clear();
        Ok(())
    }
    fn gep_index(&self, e: &Engine, c: &mut Cur) -> Result<Lane> {
        c.take(",")?;
        let arg = self.typed(&e.module, c)?;
        let Lane { x, ok } = arg.lane()?;
        ensure(
            matches!(x.bits(), 8 | 16 | 32 | 64),
            "unsupported LLVM GEP index width",
        )?;
        // An index is sign-extended even on GEPs carrying nuw.
        let x = match x.constant() {
            Some(n) => {
                let k = 64 - x.bits();
                Bv::lit(64, ((n << k) as i64 >> k) as u128)
            }
            None => x.sext(64),
        };
        Ok(Lane { x, ok: ok.clone() })
    }
    pub fn gep(&self, e: &Engine, c: &mut Cur) -> Result<Val> {
        let inbounds = c.eat("inbounds");
        let nusw = inbounds || c.eat("nusw");
        let nuw = c.eat("nuw");
        let array = c.eat("[");
        let mut stride = if array {
            let n = c.num()?;
            c.take("x")?;
            c.take("i8")?;
            c.take("]")?;
            ensure(n.is_power_of_two(), "unsupported LLVM array stride")?;
            n
        } else {
            match c.next()? {
                "i8" => 1,
                "i16" => 2,
                "i32" => 4,
                "i64" | "ptr" => 8,
                _ => return Err("unsupported LLVM GEP type".into()),
            }
        };
        c.take(",")?;
        c.take("ptr")?;
        let mut p = self.value(&e.module, Ty::Ptr, c)?.ptr()?.clone();
        let mut index = self.gep_index(e, c)?;
        if array && c.0.first() == Some(&",") {
            // With a leading zero there is no earlier nonzero step that
            // could leave the allocation and come back into bounds.
            ensure(
                index.x.constant() == Some(0),
                "nonzero outer LLVM array index",
            )?;
            p.ok = p.ok.and(&index.ok);
            index = self.gep_index(e, c)?;
            stride = 1;
        }
        let mut scaled = index.x;
        p.ok = p.ok.and(&index.ok);
        if stride > 1 {
            let k = Bv::lit(64, stride.trailing_zeros().into());
            let delta = if let Some(n) = scaled.constant() {
                Bv::lit(64, n * u128::from(stride))
            } else {
                scaled.shl(&k)
            };
            if nusw {
                p.ok = p.ok.and(&delta.ashr(&k).eqv(&scaled));
            }
            if nuw {
                p.ok = p.ok.and(&delta.lshr(&k).eqv(&scaled));
            }
            scaled = delta;
        }
        let delta = &scaled;
        let old = &p.offset;
        let offset = match (old.constant(), delta.constant()) {
            (Some(a), Some(b)) => Bv::lit(64, a + b),
            (Some(0), _) => delta.clone(),
            (_, Some(0)) => old.clone(),
            _ => old.add(delta),
        };
        if nusw || nuw {
            // A sufficient condition for the address nowrap rules:
            // both addresses within the same allocation, no signed offset
            // overflow, and no backward step for the unsigned flag.
            let n = p.length(e, self)?;
            p.ok =
                p.ok.and(&old.ule(&n))
                    .and(&offset.ule(&n))
                    .and(&old.sext(65).add(&delta.sext(65)).eqv(&offset.sext(65)));
            if nuw {
                p.ok = p.ok.and(&old.ule(&offset))
            }
        }
        ensure(
            !matches!(p.origin, Origin::Constant(_)),
            "unsupported LLVM static offset",
        )?;
        p.offset = offset;
        Ok(Val::Ptr(p))
    }
    pub fn transfer(&mut self, e: &Engine, args: &[Val], overlap: bool) -> Result<()> {
        let [Val::Ptr(dst), Val::Ptr(src), count, volatile] = args else {
            return Err("invalid LLVM transfer".into());
        };
        ensure(
            volatile.ty() == Ty::Int(1, 1)
                && volatile.lane()?.x.constant() == Some(0)
                && count.ty() == Ty::Int(64, 1),
            "volatile or malformed LLVM transfer",
        )?;
        let n = count
            .lane()?
            .x
            .constant()
            .and_then(|x| u32::try_from(x).ok())
            .ok_or("dynamic LLVM transfer")?;
        // call() already checked every argument attribute, including
        // alignment. A zero count reads no memory and cannot invalidate
        // a stack cell that happens to contain the destination address.
        if n == 0 {
            return Ok(());
        }
        if matches!(src.origin, Origin::Slice(_)) && matches!(dst.origin, Origin::Slice(_)) {
            ensure(n <= 16, "oversized LLVM slice transfer")?;
            let from = src
                .access(e, self, n, 1, false)?
                .ok_or("missing LLVM source")?;
            let to = dst
                .access(e, self, n, 1, true)?
                .ok_or("missing LLVM destination")?;
            if !overlap {
                // The validity and access obligations put both half-open
                // intervals inside nonwrapping borrows. Require disjoint
                // ranges even on a declaration with noalias parameters.
                let width = Bv::lit(64, n.into());
                self.state
                    .require(&from.add(&width).ule(&to).or(&to.add(&width).ule(&from)));
            }
            // Take the entire snapshot before updating the first byte.
            // This also covers a memmove within one mutable borrow.
            let snapshot = self.state.mem.load(&from, 8 * n);
            self.state.mem.store(&to, &snapshot);
            return Ok(());
        }
        let (d, doff) = dst.local()?;
        let (s, soff) = src.local()?;
        src.access(e, self, n, 1, false)?;
        dst.access(e, self, n, 1, true)?;
        ensure(
            overlap || d != s || doff >= soff + n || soff >= doff + n,
            "overlapping LLVM memcpy",
        )?;
        ensure(
            d >= self.floor || self.stack[s].integers_only(),
            "LLVM pointer escape through result copy",
        )?;
        let mut copied = Vec::new();
        for (&k, v) in self.stack[s].cells.range(soff..soff + n) {
            if k + v.ty().bytes()? <= soff + n {
                copied.push((doff + (k - soff), v.clone()))
            }
        }
        self.stack[d].clear(doff, n);
        self.stack[d].cells.extend(copied);
        Ok(())
    }
    pub fn memory(&mut self, e: &Engine, c: &mut Cur, write: bool) -> Result<Val> {
        let atomic = c.eat("atomic");
        let ty = c.ty()?;
        let bytes = ty.bytes()?;
        let data = if write {
            Some(self.value(&e.module, ty, c)?)
        } else {
            None
        };
        c.take(",")?;
        c.take("ptr")?;
        let p = self.value(&e.module, Ty::Ptr, c)?.ptr()?.clone();
        let align = if atomic {
            // A monotonic access is an ordinary byte transition only while
            // its entire region is exclusively borrowed. No other thread
            // may observe an intermediate byte or participate in a release
            // sequence. Reject all other orderings, scopes and atomic types.
            ensure(
                matches!(p.origin,Origin::Slice(i) if self.exclusive==Some(i))
                    && matches!(ty, Ty::Int(8 | 16 | 32 | 64, 1)),
                "atomic access requires one exclusive mutable slice",
            )?;
            c.take("monotonic")?;
            c.take(",")?;
            c.take("align")?;
            let align = c.align()?;
            ensure(align >= bytes, "underaligned LLVM atomic")?;
            self.state.require(&e.sig.valid(e.args));
            align
        } else if c.0.starts_with(&[",", "align"]) {
            c.take(",")?;
            c.take("align")?;
            c.align()?
        } else {
            bytes
        };
        // No integer representation of a stack pointer is exposed. The
        // selected cell must be an initialized i8 in the same live slot.
        // Pointer or wider cells never supply bytes by reinterpretation.
        if let Origin::Stack(id) = p.origin
            && p.offset.constant().is_none()
        {
            p.check(e, self, true, align)?;
            let slot = self.slot(id)?;
            ensure(
                !write && p.read && ty == Ty::Int(8, 1) && slot.active && slot.size <= 16,
                "unsupported indexed LLVM stack access",
            )?;
            let cells = self.stack[id].cells.iter().filter_map(|(&k, v)| {
                let lane = v.lane().ok()?;
                (lane.x.bits() == 8).then_some((u64::from(k), &lane.x))
            });
            let byte = self.state.local_byte(&p.offset, cells)?;
            return Ok(Val::Int(vec![Lane::new(byte)]));
        }
        let addr = p.access(e, self, bytes, align, write)?;
        if let Some(addr) = addr {
            let Ty::Int(bits, n) = ty else {
                return Err("LLVM pointer escape".into());
            };
            if let Some(v) = data {
                v.demand(&mut self.state);
                let mut lanes = v.lanes()?.into_iter();
                let first = lanes.next().ok_or("empty LLVM vector")?.x;
                let word = lanes.fold(first, |lo, hi| hi.x.concat(&lo));
                self.state.mem.store(&addr, &word);
                Ok(Val::Void)
            } else {
                let word = self.state.mem.load(&addr, bytes * 8);
                let lanes = (0..n as u32)
                    .map(|i| Lane::new(word.extract((i + 1) * bits - 1, i * bits)))
                    .collect();
                Ok(Val::Int(lanes))
            }
        } else {
            let (id, off) = p.local()?;
            let slot = &mut self.stack[id];
            if let Some(v) = data {
                ensure(
                    id >= self.floor || matches!(v, Val::Int(_)),
                    "LLVM pointer escape through result store",
                )?;
                v.demand(&mut self.state);
                slot.clear(off, bytes);
                slot.cells.insert(off, v);
                Ok(Val::Void)
            } else {
                let v = slot
                    .cells
                    .get(&off)
                    .ok_or("uninitialized or partial LLVM load")?;
                ensure(v.ty() == ty, "type-punning LLVM load")?;
                Ok(v.clone())
            }
        }
    }
}
