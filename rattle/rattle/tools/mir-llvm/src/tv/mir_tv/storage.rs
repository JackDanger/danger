//! Frame-local bytes. Allocation numbers are fresh for every dynamic
//! WithStorage, even for the same local on a later loop iteration. Closing
//! a scope retires the allocation, including all copies of its address.
use super::*;
use crate::mir::Term;

const BYTE: Ty = Ty::Int(IntTy::U8);

pub(super) fn length(f: &Function, ty: Ty) -> Option<usize> {
    let Ty::Term(index) = ty else { return None };
    let lookup = |i: u32| {
        f.generics
            .terms
            .get(i.checked_sub(f.generics.parameter_count)? as usize)
    };
    let len = match lookup(index)? {
        Term::FixedArray(BYTE, n) => n,
        Term::Array(t, n) => {
            let (Term::Type(BYTE), Term::Const(n)) = (lookup(*t)?, lookup(*n)?) else {
                return None;
            };
            n
        }
        _ => return None,
    };
    (1..=16).contains(len).then_some(*len as usize)
}

#[derive(Clone)]
pub(super) struct Slot {
    ty: Ty,
    len: usize,
    bytes: Option<Vec<Bv>>,
}

impl Value {
    pub(super) fn frame_bound(&self) -> bool {
        match self {
            // The type index of a constructed array is also frame-specific.
            Self::Private(..) | Self::Array(..) => true,
            Self::Aggregate(_, fields) => fields.iter().any(Value::frame_bound),
            _ => false,
        }
    }
}

impl Frame {
    pub(super) fn allocate(&mut self, local: Local, ty: Ty, len: usize) -> Result<usize> {
        let id = self.slots.len();
        self.set(local, Value::Private(id, None))?;
        self.slots.push(Some(Slot {
            ty,
            len,
            bytes: None,
        }));
        Ok(id)
    }

    fn slot(&self, id: usize) -> Result<&Slot> {
        self.slots
            .get(id)
            .and_then(Option::as_ref)
            .ok_or_else(|| "expired MIR local storage".into())
    }

    pub(super) fn initialize(&mut self, id: usize, p: &Place, src: Operand) -> Result<()> {
        let slot = self.slot(id)?;
        let Value::Array(ty, bytes) = self.get(src)? else {
            return Err("expected MIR byte array".into());
        };
        if p.ty != slot.ty || ty != p.ty || !p.projections.is_empty() || bytes.len() != slot.len {
            return Err("invalid MIR array store".into());
        }
        self.slots[id].as_mut().unwrap().bytes = Some(bytes);
        Ok(())
    }

    pub(super) fn element(&mut self, id: usize, p: &Place) -> Result<Value> {
        let slot = self.slot(id)?;
        let [Projection::Element(x)] = p.projections.as_slice() else {
            return Err("expected MIR array index".into());
        };
        if slot.ty != p.ty {
            return Err("wrong MIR array type".into());
        }
        let index = self.typed(*x, Ty::Usize)?;
        self.state
            .require(&index.ult(&Bv::lit(64, slot.len as u128)));
        Ok(Value::Private(id, Some(index)))
    }

    pub(super) fn read_slot(&mut self, id: usize, index: &Bv, p: &Place) -> Result<Value> {
        if p.ty != BYTE || !p.projections.is_empty() {
            return Err("invalid MIR local byte load".into());
        }
        let bytes = self
            .slot(id)?
            .bytes
            .clone()
            .ok_or("uninitialized MIR array")?;
        Ok(Value::Word(
            BYTE,
            self.state
                .local_byte(index, bytes.iter().enumerate().map(|(i, v)| (i as u64, v)))?,
        ))
    }
}
