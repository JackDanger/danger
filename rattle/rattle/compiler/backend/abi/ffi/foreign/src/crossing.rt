// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a crate tells the link about a function at the border.
//!
//! It is a constant in the crate's MIR, so every backend puts it in the object.

ghost {
  from Rattle.types.types use item-ItemKind as ItemKind, item-signature-Signature as Signature
};
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleLemmas.Text use codes };

use crate::c::{children_of, head_of};
use base::{IdVec, ItemId, Name};
use mir::PackedFunction;
use types::{Head, Implementation, Item, ItemKind, Items, LangItem};

/// A function that calls foreign code, or that foreign code can call.
#[derive(Drop)]
pub struct Crossing {
    function: ItemId,
    name: Name,
    role: Role,
    symbol: Option<Name>,
    header: PackedFunction,
    slices: IdVec<(), bool>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Role {
    Import = 0,
    /// An import that calls a shim. A pointer to it is an ordinary `fn`.
    ShimImport = 1,
    /// It calls its first argument.
    CallOfPointer = 2,
    /// An `extern "C" fn`.
    Entry = 3,
    /// The library's function that drops a thread's locals.
    ThreadEnd = 4,
}

/// All that follows the function's id.
type Rest = (
    (Name, u8),
    (Option<Name>, (PackedFunction, IdVec<(), bool>)),
);

impl Crossing {
    ghost { from Rattle.base.specs.Item use child_id };
    ghost { from Rattle.foreign.specs.Crossing use is_needed };
    ghost { from RattleLemmas.Options use IsSome };
    ghost { from RattleLemmas.Tests use IsTrue };
    ghost { from RattleLemmas.Text use codes };
    ghost { from Rattle.types.types use item-ItemKind as ItemKind };
    ghost { from Rattle.types.types use item-signature-Signature as Signature };

    pub fn is_needed(item: &Item) -> bool
        ensures { result ≡ is_needed item.now }
    {
        matches!(item.lang(), Some(LangItem::DestroyLocals))
            || matches!(item.kind(), ItemKind::Function(it) if it.is_foreign() || it.is_extern_c())
    }

    pub fn new(items: &Items, item: &Item, header: PackedFunction) -> Option<Crossing>
        ensures {
            (it : Signature)
            → item.now.kind ≡ ItemKind.Function it
            → IsTrue (is_needed item.now)
            → IsSome result
        }
    {
        let ItemKind::Function(function) = item.kind() else {
            return None;
        };
        let (role, symbol) = match function.implementation() {
            Implementation::C(_) => (Role::Import, crate::symbol(items, item)),
            Implementation::Rust(_) => (Role::ShimImport, crate::symbol(items, item)),
            Implementation::Pointed => (Role::CallOfPointer, None),
            _ if function.is_extern_c() => (Role::Entry, function.export().map(|it| it.clone())),
            _ if matches!(item.lang(), Some(LangItem::DestroyLocals)) => (Role::ThreadEnd, None),
            _ => return None,
        };

        let (parts, mut slices) = (children_of(item, function.ty()), IdVec::new());
        for index in 1..parts.len() {
            slices.push(is_slice(items, head_of(item, parts[index])));
        }
        Some(Crossing {
            function: item.id(),
            name: Name::new(item.path().as_str()),
            role,
            symbol,
            header,
            slices,
        })
    }

    /// The constant that holds a function's crossing.
    #[total]
    pub fn constant_of(function: ItemId) -> ItemId
        ensures { result ≡ child_id function (codes "extern-crossing") }
    {
        function.child("extern-crossing")
    }

    /// They start with the function's id, so most other constants are told apart at once.
    pub fn into_bytes(self) -> Vec<u8> {
        let Crossing {
            function,
            name,
            role,
            symbol,
            header,
            slices,
        } = self;
        let rest: Rest = ((name, role as u8), (symbol, (header, slices)));

        let mut bytes = function.to_bits().to_le_bytes().to_vec();
        bytes.append(&mut encoding::to_bytes(&rest));
        bytes
    }

    /// Whether a constant that starts with these bytes is a crossing.
    #[total]
    pub fn is_in(constant: ItemId, start: &[u8]) -> bool {
        match split(start) {
            Some((function, _)) => Crossing::constant_of(function) == constant,
            None => false,
        }
    }

    #[total]
    pub fn from_bytes(bytes: &[u8]) -> Option<Crossing> {
        let (function, rest) = split(bytes)?;
        let ((name, number), (symbol, (header, slices))) = encoding::from_bytes::<Rest>(rest).ok()?;

        // An author's static can pass for a crossing, and a zero would end its entry in the image's table.
        if matches!(&symbol, Some(it) if it.as_str().as_bytes().contains(&0)) {
            return None;
        }

        let role = match number {
            0 => Role::Import,
            1 => Role::ShimImport,
            2 => Role::CallOfPointer,
            3 => Role::Entry,
            4 => Role::ThreadEnd,
            _ => return None,
        };
        Some(Crossing {
            function,
            name,
            role,
            symbol,
            header,
            slices,
        })
    }

    #[total]
    pub fn function(&self) -> ItemId {
        self.function
    }

    #[total]
    pub fn name(&self) -> &Name {
        &self.name
    }

    #[total]
    pub fn role(&self) -> Role {
        self.role
    }

    /// The name that the system's linker knows an import or an export by.
    #[total]
    pub fn symbol(&self) -> Option<&Name> {
        self.symbol.as_ref()
    }

    #[total]
    pub fn header(&self) -> &PackedFunction {
        &self.header
    }

    /// Foreign code has two parameters for such a one: its address and its length.
    #[total]
    pub fn is_slice(&self, parameter: usize) -> bool {
        matches!(self.slices.as_slice().get(parameter), Some(&true))
    }
}

#[total]
fn split(bytes: &[u8]) -> Option<(ItemId, &[u8])> {
    let mut bits: u64 = 0;
    for byte in bytes.get(..8)?.iter().rev() {
        bits = bits.wrapping_mul(256).wrapping_add(*byte as u64);
    }
    Some((ItemId::from_bits(bits), bytes.get(8..)?))
}

fn is_slice(items: &Items, head: Head) -> bool {
    if let Head::Named(id) = head
        && let Some(item) = items.find(id)
    {
        return matches!(
            item.lang(),
            Some(LangItem::RefSlice | LangItem::MutSlice | LangItem::RefStr)
        );
    }
    false
}
