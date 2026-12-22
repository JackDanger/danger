// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a search for instances to buy has reached, offered and bought.

ghost { from Rattle.specializer.specs.Internal.Ids use AreOffers, AreShares, NameOffers, offer_in };
ghost { from Rattle.specializer.specs.Internal.Terms.Ids use AreBelow };

use crate::graph::RecordId;
use crate::table::{NONE, Table};
use std::collections::BinaryHeap;

#[derive(Clone, Copy)]
struct Account {
    /// The latest search that has reached it.
    search: u32,
    /// At least the price of all that it reaches, or `NONE`. This only saves time.
    ceiling: u32,
}

const UNOPENED: Account = Account {
    search: 0,
    ceiling: NONE,
};

#[derive(Clone, Copy)]
pub struct Offer {
    pub instance: RecordId,
    pub rank: u32,
    /// The offer of its caller, or `NONE`.
    pub caller: u32,
    /// Whether that caller reaches more than the fuel, and was bought since its claim is too small to share.
    pub is_below_large: bool,
}

/// What a function buys with its own fuel, if the class is `NONE`. Otherwise it is what any function
/// gets for 2 to that power, starting from an instance.
#[derive(Clone, Copy)]
pub struct Purchase {
    pub buyer: RecordId,
    pub class: u32,
}

/// An instance that is left to another purchase.
#[derive(Clone, Copy)]
pub struct Share {
    pub instance: RecordId,
    pub purchase: Purchase,
}

/// A key's lower half names an offer.
const HALF: u64 = 0x1_0000_0000;

#[derive(Drop)]
pub struct Ledger {
    /// One for each record.
    accounts: Table<Account>,
    search: u32,
    /// For each function, the latest search that has met a copy of it.
    met: Table<u32>,
    /// What the latest search has bought, in order.
    pub bought: Table<RecordId>,
    /// Those of them that it has yet to explore.
    pending: Table<RecordId>,
    offers: Table<Offer>,
    /// The complement of an offer's rank at its price, and then of its index.
    best: BinaryHeap<u64>,
    /// What the latest search has left to others.
    pub shares: Table<Share>,
    ghost has_bought: { AreBelow bought (length accounts) },
    ghost has_pending: { AreBelow pending (length accounts) },
    ghost has_offers: { AreOffers offers (length accounts) },
    ghost has_best: { NameOffers best (length offers) },
    ghost has_shares: { AreShares shares (length accounts) },
}

impl Ledger {
    ghost { from Rattle.specializer.specs.Internal.Ids use IsOffer };
    ghost { from RattleLemmas.Options use IfSome };

    #[never_panics]
    pub fn new() -> Self {
        Ledger {
            accounts: Table::new(),
            search: 0,
            met: Table::new(),
            bought: Table::new(),
            pending: Table::new(),
            offers: Table::new(),
            best: BinaryHeap::new(),
            shares: Table::new(),
        }
    }

    /// Starts a search among this many records.
    #[never_panics]
    pub fn start(&mut self, count: u32)
        ensures { length self.new.accounts ≡ count }
    {
        self.search = self.search.wrapping_add(1);
        self.bought.clear();
        self.pending.clear();
        self.offers.clear();
        self.best.clear();
        self.shares.clear();
        self.accounts.resize(count, UNOPENED);
    }

    /// There are this many records now.
    #[never_panics]
    pub fn open_accounts(&mut self, count: u32)
        requires { length self.old.accounts ≤ count }
        ensures accounts { length self.new.accounts ≡ count }
        ensures offers { self.new.offers ≡ self.old.offers }
    {
        self.accounts.grow(count, UNOPENED);
    }

    /// It is another for each search.
    #[never_panics]
    pub fn search(&self) -> u32 {
        self.search
    }

    #[never_panics]
    pub fn ceiling(&self, id: RecordId) -> u32
        requires { id < length self.now.accounts }
    {
        self.accounts.item(id).ceiling
    }

    #[never_panics]
    pub fn lower_ceiling(&mut self, id: RecordId, ceiling: u32)
        requires { id < length self.old.accounts }
        ensures accounts { length self.new.accounts ≡ length self.old.accounts }
        ensures bought { self.new.bought ≡ self.old.bought }
    {
        let account = self.accounts.item(id);
        let ceiling = ceiling.min(account.ceiling);
        self.accounts.put(id, Account { ceiling, ..account });
    }

    /// Says whether this search hadn't reached it.
    #[never_panics]
    pub fn reach(&mut self, id: RecordId) -> bool
        requires { id < length self.old.accounts }
        ensures accounts { length self.new.accounts ≡ length self.old.accounts }
        ensures offers { self.new.offers ≡ self.old.offers }
    {
        let (account, search) = (self.accounts.item(id), self.search);
        self.accounts.put(id, Account { search, ..account });
        account.search != search
    }

    /// Says whether this search hadn't met a copy of this function, which is one of `count`.
    #[never_panics]
    pub fn meet(&mut self, function: u32, count: u32) -> bool
        requires { function < count }
        ensures { self.new.accounts ≡ self.old.accounts }
    {
        self.met.grow(count, 0);
        let latest = self.met.item(function);
        self.met.put(function, self.search);
        latest != self.search
    }

    #[never_panics]
    pub fn buy(&mut self, id: RecordId)
        requires { id < length self.old.accounts }
        ensures accounts { self.new.accounts ≡ self.old.accounts }
        ensures offers { self.new.offers ≡ self.old.offers }
    {
        self.bought.push(id);
    }

    /// It is to be explored later.
    #[never_panics]
    pub fn buy_unexplored(&mut self, id: RecordId)
        requires { id < length self.old.accounts }
        ensures accounts { self.new.accounts ≡ self.old.accounts }
    {
        self.bought.push(id);
        self.pending.push(id);
    }

    #[never_panics]
    pub fn share(&mut self, share: Share)
        requires {
            (share.instance < length self.old.accounts)
            × (share.purchase.buyer < length self.old.accounts)
        }
        ensures accounts { self.new.accounts ≡ self.old.accounts }
    {
        self.shares.push(share);
    }

    #[never_panics]
    pub fn next_pending(&mut self) -> Option<RecordId>
        ensures accounts { self.new.accounts ≡ self.old.accounts }
        ensures is_record { IfSome result λ id. id < length self.old.accounts }
    {
        self.pending.pop()
    }

    #[never_panics]
    pub fn offer(&self, index: u32) -> Offer
        requires { index < length self.now.offers }
        ensures { IsOffer (length self.now.accounts) (length self.now.offers) result }
    {
        self.offers.item(index)
    }

    /// The offer with the least `order` is the best, and among those the earliest.
    #[never_panics]
    pub fn add_offer(&mut self, offer: Offer, order: u32)
        requires { IsOffer (length self.old.accounts) (length self.old.offers) offer }
        ensures accounts { self.new.accounts ≡ self.old.accounts }
        ensures offers { length self.old.offers ≤ length self.new.offers }
    {
        let index = self.offers.push(offer);
        self.best.push(key_of(order, index));
    }

    /// Gives its index.
    #[never_panics]
    pub fn take_best(&mut self) -> Option<u32>
        ensures accounts { self.new.accounts ≡ self.old.accounts }
        ensures is_offer { IfSome result λ index. index < length self.new.offers }
    {
        let key = self.best.pop()?;
        Some(((u64::MAX - key) % HALF) as u32)
    }
}

#[total]
fn key_of(order: u32, index: u32) -> u64
    ensures { offer_in result ≡ index }
{
    u64::MAX - (order as u64 * HALF + index as u64)
}
