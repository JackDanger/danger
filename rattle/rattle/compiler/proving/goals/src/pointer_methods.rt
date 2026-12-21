// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function pointer's methods as a closure. They have no source, so the logic states and proves them.

use crate::{Reach, linking};
use antt::Term;
use base::{ItemId, ItemPath};
use quote::{quote_id, quote_index};
use std::collections::BTreeMap;
use types::{ClosedItems, ItemRef, LangItem};

#[derive(Clone, Copy)]
pub struct PointerMethod {
    id: ItemId,
    taking: Taking,
    arity: u32,
}

#[derive(Clone, Copy)]
enum Taking {
    Fn,
    FnMut,
    FnOnce,
}

impl Taking {
    /// The logic's `Taking`.
    fn term(self) -> Term {
        PointerMethod::definition(match self {
            Taking::Fn => "as_fn",
            Taking::FnMut => "as_fn_mut",
            Taking::FnOnce => "as_fn_once",
        })
    }
}

impl PointerMethod {
    /// It is `None` unless the item is one of the `Fn` traits. The id is that of `lower`'s `built_in.rt`.
    pub fn new(of: ItemRef<'_>, arity: u32) -> Option<Self> {
        let taking = match of.lang()? {
            LangItem::Fn => Taking::Fn,
            LangItem::FnMut => Taking::FnMut,
            LangItem::FnOnce => Taking::FnOnce,
            _ => return None,
        };
        let mut owner = of.id().child("{pointer}");
        for _ in 0..arity {
            owner = owner.child("_");
        }
        Some(PointerMethod {
            id: owner.child("method"),
            taking,
            arity,
        })
    }

    pub fn id(&self) -> ItemId {
        self.id
    }

    /// The logic's `PointerMethod`.
    pub fn term(&self) -> Term {
        PointerMethod::definition("pointer_method")
            .apply(quote_id(self.id))
            .apply(self.taking.term())
            .apply(quote_id(statements::tuple_id(self.arity as usize)))
            .apply(quote_index(self.arity))
    }

    /// The logic's `Claim`.
    pub fn claim(&self) -> Term {
        linking("by_contract")
            .apply(Term::Number(0))
            .apply(PointerMethod::definition("pointer_contract").apply(self.term()))
            .apply(quote::none())
    }

    /// The logic's `Use`. It calls nothing by name, so it is in no cycle.
    pub(crate) fn use_term(&self, reach: Reach) -> Term {
        let name = if reach == Reach::Partial {
            "partial_only"
        } else {
            "lower_rank"
        };
        linking("use_of").apply(linking(name)).apply(self.claim())
    }

    pub fn changes_its_receiver(&self) -> bool {
        matches!(self.taking, Taking::FnMut)
    }

    pub fn definition(name: &str) -> Term {
        quote::cite("RattleGlue", "PointerMethods", name)
    }

    pub fn lemma(name: &str) -> Term {
        let proofs = ItemPath::root("RattleGlue").child("Proofs");
        Term::global(&proofs.child("PointerMethods"), name)
    }
}

pub(crate) fn find_all(items: ClosedItems<'_>) -> BTreeMap<ItemId, PointerMethod> {
    let mut all = BTreeMap::new();
    for lang in [LangItem::Fn, LangItem::FnMut, LangItem::FnOnce] {
        for arity in 0..=limits::MAX_BUILT_IN_PARTS {
            if let Some(of) = items.lang(lang)
                && let Some(method) = PointerMethod::new(of, arity)
            {
                all.insert(method.id, method);
            }
        }
    }
    all
}
