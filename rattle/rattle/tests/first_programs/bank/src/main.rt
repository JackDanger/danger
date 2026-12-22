// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt;

#[derive(Debug)]
enum BankError {
    NoSuchAccount(u32),
    InsufficientFunds { needed: u64, available: u64 },
}

impl fmt::Display for BankError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BankError::NoSuchAccount(id) => write!(f, "no account with id {id}"),
            BankError::InsufficientFunds { needed, available } => {
                write!(f, "needed {} but had {}", dollars(*needed), dollars(*available))
            }
        }
    }
}

impl std::error::Error for BankError {}

struct Account {
    id: u32,
    owner: String,
    cents: u64,
}

#[derive(Default)]
struct Bank {
    accounts: Vec<Account>,
}

fn dollars(cents: u64) -> String {
    format!("{}.{:02}", cents / 100, cents % 100)
}

impl Bank {
    fn open(&mut self, owner: &str, cents: u64) -> u32 {
        let id = self.accounts.len() as u32 + 1;
        self.accounts.push(Account { id, owner: owner.to_string(), cents });
        id
    }

    fn account_mut(&mut self, id: u32) -> Result<&mut Account, BankError> {
        self.accounts
            .iter_mut()
            .find(|a| a.id == id)
            .ok_or(BankError::NoSuchAccount(id))
    }

    fn transfer(&mut self, from: u32, to: u32, cents: u64) -> Result<(), BankError> {
        // Make sure the destination exists before taking any money out.
        self.account_mut(to)?;
        let source = self.account_mut(from)?;
        if source.cents < cents {
            return Err(BankError::InsufficientFunds { needed: cents, available: source.cents });
        }
        source.cents -= cents;
        self.account_mut(to)?.cents += cents;
        Ok(())
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut bank = Bank::default();
    let ines = bank.open("Ines", 12_050);
    let tomas = bank.open("Tomas", 3_000);

    bank.transfer(ines, tomas, 2_525)?;

    for (from, to, cents) in [(tomas, ines, 90_000), (ines, 7, 100), (tomas, ines, 5)] {
        match bank.transfer(from, to, cents) {
            Ok(()) => println!("moved {} from #{from} to #{to}", dollars(cents)),
            Err(e) => println!("transfer failed: {e}"),
        }
    }

    for account in &bank.accounts {
        println!("#{} {:<8} {:>8}", account.id, account.owner, dollars(account.cents));
    }
    let total: u64 = bank.accounts.iter().map(|a| a.cents).sum();
    println!("total: {}", dollars(total));
    Ok(())
}
