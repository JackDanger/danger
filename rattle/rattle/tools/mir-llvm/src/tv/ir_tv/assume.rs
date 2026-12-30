//! An assume is an obligation at its location. No bundle may narrow
//! the domain that the caller supplied or suppress a pending fault.
use super::*;

impl Frame {
    fn integer(&mut self, e: &Engine, c: &mut Cur) -> Result<Bv> {
        c.take(",")?;
        let value = self.typed(&e.module, c)?;
        value.demand(&mut self.state);
        Ok(value.lane()?.x.clone())
    }

    pub(super) fn bundles(&mut self, e: &Engine, c: &mut Cur) -> Result<()> {
        loop {
            let tag = c.next()?;
            c.take("(")?;
            // Each pointer check demands its operand, including poison
            // introduced by the index. Do that once per use so vector
            // address runs retain their exact checked predicate shape.
            let value = self.typed(&e.module, c)?;
            match tag {
                "\"noundef\"" => value.demand(&mut self.state),
                "\"nonnull\"" => value.ptr()?.check(e, self, true, 1)?,
                "\"dereferenceable\"" | "\"dereferenceable_or_null\"" => {
                    let size = self.integer(e, c)?;
                    ensure(size.bits() == 64, "bad LLVM dereferenceable size")?;
                    value.ptr()?.accessible(
                        e,
                        self,
                        &size,
                        tag == "\"dereferenceable_or_null\"",
                    )?;
                }
                "\"align\"" => {
                    let alignment = self.integer(e, c)?;
                    ensure(
                        matches!(alignment.bits(), 32 | 64),
                        "bad LLVM assume alignment",
                    )?;
                    let offset = if c.0.first() == Some(&",") {
                        let k = self.integer(e, c)?;
                        ensure(k.bits() == 64, "bad LLVM assume offset")?;
                        k
                    } else {
                        Bv::lit(64, 0)
                    };
                    value
                        .ptr()?
                        .aligned(e, self, &alignment.zext(64), &offset)?;
                }
                // In particular, disjoint byte ranges do not suffice for
                // separate_storage. Two slices may share an allocation.
                _ => return Err(format!("unsupported LLVM assume bundle {tag}")),
            }
            c.take(")")?;
            if c.eat("]") {
                return Ok(());
            }
            c.take(",")?;
        }
    }
}
