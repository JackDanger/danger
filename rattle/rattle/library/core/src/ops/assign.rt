// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `a += b` and the like.

#[lang = "add_assign"]
#[default_in_dyn]
pub trait AddAssign<Other = Self> {
    ghost gives: { Self → Other → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    fn add_assign(&mut self, other: Other)
        ensures { gives self.old other self.new };
}

#[lang = "sub_assign"]
#[default_in_dyn]
pub trait SubAssign<Other = Self> {
    ghost gives: { Self → Other → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    fn sub_assign(&mut self, other: Other)
        ensures { gives self.old other self.new };
}

#[lang = "mul_assign"]
#[default_in_dyn]
pub trait MulAssign<Other = Self> {
    ghost gives: { Self → Other → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    fn mul_assign(&mut self, other: Other)
        ensures { gives self.old other self.new };
}

#[lang = "div_assign"]
#[default_in_dyn]
pub trait DivAssign<Other = Self> {
    ghost gives: { Self → Other → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    fn div_assign(&mut self, other: Other)
        ensures { gives self.old other self.new };
}

#[lang = "rem_assign"]
#[default_in_dyn]
pub trait RemAssign<Other = Self> {
    ghost gives: { Self → Other → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    fn rem_assign(&mut self, other: Other)
        ensures { gives self.old other self.new };
}

#[lang = "bit_and_assign"]
#[default_in_dyn]
pub trait BitAndAssign<Other = Self> {
    ghost gives: { Self → Other → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    fn bitand_assign(&mut self, other: Other)
        ensures { gives self.old other self.new };
}

#[lang = "bit_or_assign"]
#[default_in_dyn]
pub trait BitOrAssign<Other = Self> {
    ghost gives: { Self → Other → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    fn bitor_assign(&mut self, other: Other)
        ensures { gives self.old other self.new };
}

#[lang = "bit_xor_assign"]
#[default_in_dyn]
pub trait BitXorAssign<Other = Self> {
    ghost gives: { Self → Other → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    fn bitxor_assign(&mut self, other: Other)
        ensures { gives self.old other self.new };
}

#[lang = "shl_assign"]
#[default_in_dyn]
pub trait ShlAssign<Other = Self> {
    ghost gives: { Self → Other → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    fn shl_assign(&mut self, other: Other)
        ensures { gives self.old other self.new };
}

#[lang = "shr_assign"]
#[default_in_dyn]
pub trait ShrAssign<Other = Self> {
    ghost gives: { Self → Other → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    fn shr_assign(&mut self, other: Other)
        ensures { gives self.old other self.new };
}
