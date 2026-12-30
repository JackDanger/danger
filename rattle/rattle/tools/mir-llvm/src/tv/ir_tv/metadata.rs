//! Poison-generating metadata belongs to the result, never to the path
//! condition. A load carrying !noundef additionally requires the result to
//! be defined at the instruction, even if no user will inspect that value.
use super::*;

#[derive(Default)]
pub(super) struct Metadata {
    ranges: Vec<(Bv, Bv)>,
    noundef: bool,
}

impl Metadata {
    fn ranges(&mut self, bits: u32, c: &mut Cur) -> Result<()> {
        ensure(self.ranges.is_empty(), "duplicate LLVM range metadata")?;
        let sign = 1u128 << (bits - 1);
        let mask = (sign << 1) - 1;
        let mut first = None;
        let mut previous = None;
        loop {
            ensure(self.ranges.len() < 64, "too many LLVM ranges")?;
            ensure(c.width()? == bits, "wrong LLVM range type")?;
            let lo = literal(bits, c.next()?)?;
            c.take(",")?;
            ensure(c.width()? == bits, "wrong LLVM range type")?;
            let hi = literal(bits, c.next()?)?;
            let start = lo.constant().ok_or("nonconstant range")? ^ sign;
            let end = hi.constant().ok_or("nonconstant range")? ^ sign;
            ensure(start != end, "empty or full LLVM range")?;
            // In signed order the only interval that can wrap is the last.
            // Measure each length modulo 2^bits. Require a gap to the next
            // lower bound, including across the last-to-first boundary.
            if let Some((a, b)) = previous {
                ensure(
                    a < start && b > a && b < start,
                    "unordered, adjacent or overlapping LLVM ranges",
                )?;
            }
            let initial = *first.get_or_insert(start);
            self.ranges.push((lo, hi));
            if !c.eat(",") {
                ensure(
                    end.wrapping_sub(start) & mask < (mask + 1 - start) + initial,
                    "overlapping or adjacent final LLVM range",
                )?;
                return Ok(());
            }
            previous = Some((start, end));
        }
    }

    pub fn read(m: &Module, c: &mut Cur, ty: Ty, load: bool) -> Result<Self> {
        let mut result = Self::default();
        while c.eat(",") {
            let kind = c.next()?;
            let id = c.next()?;
            let node = m.metadata.get(id).ok_or("unknown LLVM metadata")?;
            let ts = tokens(node)?;
            let mut body = Cur(&ts);
            body.take(id)?;
            body.take("=")?;
            body.eat("distinct");
            body.take("!")?;
            body.take("{")?;
            match (kind, ty) {
                ("!range", Ty::Int(bits, _)) => result.ranges(bits, &mut body)?,
                ("!noundef", _) if load && !result.noundef => result.noundef = true,
                _ => return Err(format!("unsupported LLVM result metadata {kind}")),
            }
            body.take("}")?;
            body.end()?;
        }
        Ok(result)
    }

    pub fn apply(&self, value: &mut Val, state: &mut State) -> Result<()> {
        if !self.ranges.is_empty() {
            let Val::Int(lanes) = value else {
                return Err("LLVM range requires integer lanes".into());
            };
            for lane in lanes {
                let mut valid = Bv::bool(false);
                for (lo, hi) in &self.ranges {
                    ensure(lane.x.bits() == lo.bits(), "wrong LLVM range width")?;
                    valid = valid.or(&lane.x.in_range(lo, hi));
                }
                lane.ok = lane.ok.and(&valid);
            }
        }
        if self.noundef {
            value.demand(state);
        }
        Ok(())
    }
}
