// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists that are written one element at a time, for elements that borrow. A `Vec` of those would
//! keep everything that they borrow alive.

ghost { from Prim.Native.Nat use ℕ as prelude_ℕ_ };
ghost { use Rattle.mir.specs.Internal.Grammar };
ghost { from Rattle.mir.specs.Internal.Parser use IsWhole, items, list, u32 };
ghost { use Rattle.mir.specs.Internal.Shape };
ghost { use Rattle.mir.specs.Internal.Shapes };
ghost { from Rattle.mir.specs.Internal.Sound use SpellsAll };
ghost { from Rattle.mir.specs.Types.BodyArm use Arm };
ghost { from Rattle.mir.specs.Types.Items.ItemMethod use Method };
ghost { from Rattle.mir.specs.Types.TyTerm use Term };
ghost { from Rattle.mir.types use ty-Ty as Ty };
ghost { from std.List use List as prelude_List_ };

use crate::raw::RawBuf;
use crate::{Arm, BodyBuf, List, Method, Term, Ty};
use std::marker::Model;

/// An item's terms, as they are written.
#[derive(Drop)]
pub struct TermBuf {
    raw: RawBuf,
    ghost invariant: {
        IsWhole Grammar.term raw × SpellsAll Shapes.term raw
    },
}

impl Model for TermBuf {
    ghost Value = { prelude_List_ Term };

    ghost TermBuf = {
        λ raw. items Grammar.term raw
    };
}

impl TermBuf {
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        TermBuf { raw: RawBuf::new() }
    }

    /// Returns the term's position. Its index is that plus the number of generic parameters.
    pub fn push(&mut self, term: &Term<'_>) -> u32
        ensures position { result ≡ length self.old }
        ensures terms { self.new ≡ self.old ++ [ term.now ] }
    {
        let position = self.raw.as_list().len();
        self.raw.push(term);
        position
    }

    pub fn clear(&mut self)
        ensures { self.new ≡ [] }
    {
        self.raw.clear();
    }

    pub fn as_list(&self) -> List<'_, Term<'_>>
        ensures { result ≡ self.now }
    {
        List::from_raw(self.raw.as_list())
    }
}

/// A switch's arms, as they are written.
#[derive(Drop)]
pub struct ArmBuf {
    raw: RawBuf,
    ghost invariant: {
        IsWhole Grammar.arm raw × SpellsAll Shapes.arm raw
    },
}

impl Model for ArmBuf {
    ghost Value = { prelude_List_ Arm };

    ghost ArmBuf = {
        λ raw. items Grammar.arm raw
    };
}

impl ArmBuf {
    ghost { use Rattle.mir.specs.Internal.Grammar as Grammar };
    ghost { from Rattle.mir.specs.Internal.Parser use Writes, list };
    ghost { use Rattle.mir.specs.Internal.Shape as Shape };
    ghost { use Rattle.mir.specs.Internal.Shapes as Shapes };
    ghost { from Rattle.mir.specs.Internal.Sound use Spells };

    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        ArmBuf { raw: RawBuf::new() }
    }

    pub fn push(&mut self, arm: &Arm<'_>)
        ensures { self.new ≡ self.old ++ [ arm.now ] }
    {
        self.raw.push(arm);
    }

    /// Moves the body, as `BodyBuf::push_block` does.
    pub fn push_arm(&mut self, keys: List<'_, u128>, body: &mut BodyBuf)
        ensures { self.new ≡ self.old ++ [ record { keys = keys; body = body.old } ] }
    {
        self.raw.start_element();
        self.raw.write_part(&keys);
        body.move_to(&mut self.raw);
    }

    pub(crate) fn move_to(&mut self, out: &mut RawBuf)
        ensures count { out.new.count ≡ out.old.count }
        ensures writes { Writes (list Grammar.arm) self.old out.old.bytes out.new.bytes }
        ensures spells { Spells (Shape.list Shapes.arm) out.old.bytes out.new.bytes }
    {
        out.move_part(&mut self.raw);
    }

    pub fn clear(&mut self)
        ensures { self.new ≡ [] }
    {
        self.raw.clear();
    }

    pub fn as_list(&self) -> List<'_, Arm<'_>>
        ensures { result ≡ self.now }
    {
        List::from_raw(self.raw.as_list())
    }
}

/// An impl's methods, as they are written.
#[derive(Drop)]
pub struct MethodBuf {
    raw: RawBuf,
    ghost invariant: {
        IsWhole Grammar.method raw × SpellsAll Shapes.method raw
    },
}

impl Model for MethodBuf {
    ghost Value = { prelude_List_ Method };

    ghost MethodBuf = {
        λ raw. items Grammar.method raw
    };
}

impl MethodBuf {
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        MethodBuf { raw: RawBuf::new() }
    }

    pub fn push(&mut self, method: &Method<'_>)
        ensures { self.new ≡ self.old ++ [ method.now ] }
    {
        self.raw.push(method);
    }

    pub fn clear(&mut self)
        ensures { self.new ≡ [] }
    {
        self.raw.clear();
    }

    pub fn as_list(&self) -> List<'_, Method<'_>>
        ensures { result ≡ self.now }
    {
        List::from_raw(self.raw.as_list())
    }
}

/// A type's variants, as they are written.
#[derive(Drop)]
pub struct VariantBuf {
    raw: RawBuf,
    ghost invariant: {
        IsWhole (list Grammar.ty) raw × SpellsAll (Shape.list Shapes.ty) raw
    },
}

impl Model for VariantBuf {
    ghost Value = { prelude_List_ (prelude_List_ Ty) };

    ghost VariantBuf = {
        λ raw. items (list Grammar.ty) raw
    };
}

impl VariantBuf {
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        VariantBuf { raw: RawBuf::new() }
    }

    pub fn push(&mut self, fields: &List<'_, Ty>)
        ensures { self.new ≡ self.old ++ [ fields.now ] }
    {
        self.raw.push(fields);
    }

    pub fn clear(&mut self)
        ensures { self.new ≡ [] }
    {
        self.raw.clear();
    }

    pub fn as_list(&self) -> List<'_, List<'_, Ty>>
        ensures { result ≡ self.now }
    {
        List::from_raw(self.raw.as_list())
    }
}

/// A `Repr`'s orders, as they are written.
#[derive(Drop)]
pub struct OrderBuf {
    raw: RawBuf,
    ghost invariant: {
        IsWhole (list u32) raw × SpellsAll (Shape.list Shape.u32) raw
    },
}

impl Model for OrderBuf {
    ghost Value = { prelude_List_ (prelude_List_ prelude_ℕ_) };

    ghost OrderBuf = {
        λ raw. items (list u32) raw
    };
}

impl OrderBuf {
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        OrderBuf { raw: RawBuf::new() }
    }

    pub fn push(&mut self, fields: &List<'_, u32>)
        ensures { self.new ≡ self.old ++ [ fields.now ] }
    {
        self.raw.push(fields);
    }

    pub fn as_list(&self) -> List<'_, List<'_, u32>>
        ensures { result ≡ self.now }
    {
        List::from_raw(self.raw.as_list())
    }
}
