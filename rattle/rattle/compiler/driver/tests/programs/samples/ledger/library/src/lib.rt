// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Accounts, and rules that accept or refuse a transfer.

pub use collections::{List, Output, Random, mix, sort_by};
use collections::{Heap, Map, Order};

#[derive(Clone, Copy)]
pub struct Transfer {
    pub time: u64,
    pub from: u32,
    pub to: u32,
    pub amount: u64,
}

impl Order for Transfer {
    fn is_before(&self, other: &Transfer) -> bool {
        self.time < other.time
    }
}

#[derive(Clone, Copy)]
pub struct Account {
    pub number: u32,
    pub balance: u64,
    pub sent: u64,
    pub moves: u32,
}

#[derive(Clone, Copy)]
pub enum Refusal {
    NoFunds,
    OverLimit(u64),
    SameAccount,
    TooOften,
}

pub trait Rule {
    fn check(&mut self, transfer: &Transfer, from: &Account) -> Result<u64, Refusal>;
}

#[derive(Drop)]
pub struct HasFunds;

impl Rule for HasFunds {
    fn check(&mut self, transfer: &Transfer, from: &Account) -> Result<u64, Refusal> {
        if from.balance < transfer.amount + 10 { Err(Refusal::NoFunds) } else { Ok(0) }
    }
}

#[derive(Drop)]
pub struct Limit(pub u64);

impl Rule for Limit {
    fn check(&mut self, transfer: &Transfer, from: &Account) -> Result<u64, Refusal> {
        let total = from.sent + transfer.amount;
        if total > self.0 { Err(Refusal::OverLimit(total - self.0)) } else { Ok(0) }
    }
}

/// Charges for each transfer, and refuses one that follows the account's last too soon.
#[derive(Drop)]
pub struct Pace {
    last: Map<u32, u64>,
    gap: u64,
}

impl Pace {
    pub fn new(gap: u64) -> Pace {
        Pace { last: Map::new(), gap }
    }
}

impl Rule for Pace {
    fn check(&mut self, transfer: &Transfer, _from: &Account) -> Result<u64, Refusal> {
        if let Some(time) = self.last.get(&transfer.from) {
            if transfer.time - *time < self.gap {
                return Err(Refusal::TooOften);
            }
        }
        self.last.insert(transfer.from, transfer.time);
        Ok(1 + transfer.amount % 7)
    }
}

#[derive(Clone, Copy)]
pub struct Tally {
    pub accepted: u64,
    pub fees: u64,
    pub refused: [u64; 4],
    pub excess: u64,
}

#[derive(Drop)]
pub struct Ledger {
    accounts: Map<u32, Account>,
    rules: List<Box<dyn Rule + Drop>>,
    waiting: Heap<Transfer>,
}

impl Ledger {
    pub fn new() -> Ledger {
        Ledger { accounts: Map::new(), rules: List::new(), waiting: Heap::new() }
    }

    pub fn open(&mut self, number: u32, balance: u64) {
        self.accounts.insert(number, Account { number, balance, sent: 0, moves: 0 });
    }

    pub fn add_rule<R: Rule + Drop + 'static>(&mut self, rule: R) {
        let boxed: Box<dyn Rule + Drop> = Box::new(rule);
        self.rules.push(boxed);
    }

    pub fn submit(&mut self, transfer: Transfer) {
        self.waiting.push(transfer);
    }

    fn fee(&mut self, transfer: &Transfer) -> Result<u64, Refusal> {
        if transfer.from == transfer.to {
            return Err(Refusal::SameAccount);
        }
        let Some(found) = self.accounts.get(&transfer.from) else {
            return Err(Refusal::NoFunds);
        };
        let from = *found;
        let mut fee = 0;
        let mut index = 0;
        while index < self.rules.len() {
            fee += self.rules.at_mut(index).check(transfer, &from)?;
            index += 1;
        }
        Ok(fee)
    }

    fn apply(&mut self, transfer: &Transfer, fee: u64) {
        if let Some(from) = self.accounts.get_mut(&transfer.from) {
            from.balance -= transfer.amount + fee;
            from.sent += transfer.amount;
            from.moves += 1;
        }
        if let Some(to) = self.accounts.get_mut(&transfer.to) {
            to.balance += transfer.amount;
            to.moves += 1;
        }
    }

    /// Takes the transfers in the order of their times.
    pub fn settle(&mut self) -> Tally {
        let mut tally = Tally { accepted: 0, fees: 0, refused: [0; 4], excess: 0 };
        while let Some(transfer) = self.waiting.pop() {
            match self.fee(&transfer) {
                Ok(fee) => {
                    self.apply(&transfer, fee);
                    tally.accepted += 1;
                    tally.fees += fee;
                }
                Err(Refusal::NoFunds) => tally.refused[0] += 1,
                Err(Refusal::OverLimit(by)) => {
                    tally.refused[1] += 1;
                    tally.excess += by;
                }
                Err(Refusal::SameAccount) => tally.refused[2] += 1,
                Err(Refusal::TooOften) => tally.refused[3] += 1,
            }
        }
        tally
    }

    pub fn accounts(&self) -> List<Account> {
        let mut all = List::new();
        self.accounts.each(|_number: &u32, account: &Account| all.push(*account));
        all
    }
}
