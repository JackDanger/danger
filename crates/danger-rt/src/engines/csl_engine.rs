//! Executable Concurrent Separation Logic (CSL) permission algebra + Stacked Borrows tag
//! provenance checker (Iris / RustBelt / Miri style).

use std::collections::HashMap;

/// Fractional permission (Iris / Boyland style): `1/1` = exclusive write, `p < 1` = shared read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Frac {
    pub num: u64,
    pub den: u64,
}

impl Frac {
    pub const FULL: Self = Self { num: 1, den: 1 };
    pub const HALF: Self = Self { num: 1, den: 2 };

    pub fn is_full(self) -> bool {
        self.num == self.den && self.den > 0
    }

    pub fn is_positive(self) -> bool {
        self.num > 0 && self.den > 0
    }

    #[allow(clippy::should_implement_trait)]
    pub fn add(self, other: Self) -> Self {
        let g = gcd(self.den, other.den);
        let den = (self.den / g) * other.den;
        let num = self.num * (other.den / g) + other.num * (self.den / g);
        let g2 = gcd(num, den);
        Self {
            num: num / g2,
            den: den / g2,
        }
    }

    pub fn le_one(self) -> bool {
        self.num <= self.den
    }
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

/// Separating-conjunction heap of owned fractional permissions.
#[derive(Debug, Clone, Default)]
pub struct ResourceHeap {
    perms: HashMap<String, Frac>,
}

impl ResourceHeap {
    pub fn new() -> Self {
        Self::default()
    }

    /// Acquires permission `p` on resource `name` (`*` separating conjunction).
    /// Fails if total held permission would exceed `1/1` (aliasing violation).
    pub fn acquire(&mut self, name: &str, p: Frac) -> Result<(), String> {
        if !p.is_positive() {
            return Err(format!("invalid zero permission for `{name}`"));
        }
        let next = self.perms.get(name).copied().map_or(p, |cur| cur.add(p));
        if !next.le_one() {
            return Err(format!(
                "separation violation on `{name}`: total permission {}/{} exceeds 1/1",
                next.num, next.den
            ));
        }
        self.perms.insert(name.to_owned(), next);
        Ok(())
    }

    /// Checks a read access (requires any positive fraction `p > 0`).
    pub fn check_read(&self, name: &str) -> Result<(), String> {
        match self.perms.get(name) {
            Some(p) if p.is_positive() => Ok(()),
            _ => Err(format!("unframed read of `{name}`: no permission held")),
        }
    }

    /// Checks a write access (requires full exclusive permission `1/1`).
    pub fn check_write(&self, name: &str) -> Result<(), String> {
        match self.perms.get(name) {
            Some(p) if p.is_full() => Ok(()),
            Some(p) => Err(format!(
                "write to `{name}` requires full permission 1/1, holds {}/{}",
                p.num, p.den
            )),
            None => Err(format!("unframed write of `{name}`: no permission held")),
        }
    }

    /// Releases resource `name`.
    pub fn release(&mut self, name: &str) -> Result<Frac, String> {
        self.perms
            .remove(name)
            .ok_or_else(|| format!("double release of `{name}`"))
    }
}

/// Stacked Borrows permission kind for raw-pointer provenance checking.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BorrowKind {
    Unique,
    SharedReadOnly,
}

/// Minimal Stacked Borrows validator for a single memory location.
#[derive(Debug, Clone, Default)]
pub struct BorrowStack {
    stack: Vec<(u64, BorrowKind)>,
}

impl BorrowStack {
    pub fn new(root_tag: u64) -> Self {
        Self {
            stack: vec![(root_tag, BorrowKind::Unique)],
        }
    }

    pub fn reborrow(
        &mut self,
        parent_tag: u64,
        new_tag: u64,
        kind: BorrowKind,
    ) -> Result<(), String> {
        let Some(pos) = self.stack.iter().rposition(|(t, _)| *t == parent_tag) else {
            return Err(format!(
                "use-after-pop: parent tag {parent_tag} not on borrow stack"
            ));
        };
        if kind == BorrowKind::Unique && self.stack[pos].1 == BorrowKind::SharedReadOnly {
            return Err(format!(
                "cannot derive Unique reborrow from SharedReadOnly tag {parent_tag}"
            ));
        }
        if kind == BorrowKind::Unique {
            self.stack.truncate(pos + 1);
        }
        self.stack.push((new_tag, kind));
        Ok(())
    }

    pub fn access(&mut self, tag: u64, write: bool) -> Result<(), String> {
        let Some(pos) = self.stack.iter().rposition(|(t, _)| *t == tag) else {
            return Err(format!("Stacked Borrows UB: tag {tag} missing from stack"));
        };
        if write && self.stack[pos].1 != BorrowKind::Unique {
            return Err(format!(
                "Stacked Borrows UB: write through SharedReadOnly tag {tag}"
            ));
        }
        if write {
            self.stack.truncate(pos + 1);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fractional_permissions_prevent_conflicting_writes() {
        let mut heap = ResourceHeap::new();
        heap.acquire("page", Frac::HALF).unwrap();
        heap.acquire("page", Frac::HALF).unwrap();
        assert!(heap.check_read("page").is_ok());
        assert!(
            heap.acquire("page", Frac::HALF).is_err(),
            "3/2 > 1 must fail"
        );
        heap.release("page").unwrap();
        assert!(heap.release("page").is_err(), "double release must fail");
    }

    #[test]
    fn write_requires_full_exclusive_permission() {
        let mut heap = ResourceHeap::new();
        heap.acquire("slot", Frac::HALF).unwrap();
        assert!(heap.check_write("slot").is_err());
        heap.acquire("slot", Frac::HALF).unwrap();
        assert!(heap.check_write("slot").is_ok());
    }

    #[test]
    fn stacked_borrows_catches_invalidated_unique_tag() {
        let mut stack = BorrowStack::new(0);
        stack.reborrow(0, 1, BorrowKind::Unique).unwrap();
        stack.reborrow(1, 2, BorrowKind::Unique).unwrap();
        // Writing through parent tag 1 pops child tag 2.
        stack.access(1, true).unwrap();
        assert!(stack.access(2, false).is_err());
    }
}
