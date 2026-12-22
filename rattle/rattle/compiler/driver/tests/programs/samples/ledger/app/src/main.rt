// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Settles random transfers between accounts, and prints what came of them.

use library::{Account, HasFunds, Ledger, Limit, Output, Pace, Random, Transfer, mix, sort_by};

const ACCOUNTS: u64 = 200;
const TRANSFERS: u64 = 5000;

fn is_richer(first: &Account, second: &Account) -> bool {
    first.balance > second.balance || (first.balance == second.balance && first.number < second.number)
}

fn is_lower(first: &Account, second: &Account) -> bool {
    first.number < second.number
}

fn number_of(index: u64) -> u32 {
    (1000 + 37 * index) as u32
}

fn main() -> u8 {
    let mut random = Random::new(11);
    let mut ledger = Ledger::new();
    let mut index = 0;
    while index < ACCOUNTS {
        ledger.open(number_of(index), 500 + random.below(2000));
        index += 1;
    }
    ledger.add_rule(HasFunds);
    ledger.add_rule(Limit(6000));
    ledger.add_rule(Pace::new(40));

    // No two transfers have the same time.
    index = 0;
    while index < TRANSFERS {
        let time = (index * 2741) % TRANSFERS;
        let from = number_of(random.below(ACCOUNTS));
        let to = number_of(random.below(ACCOUNTS));
        ledger.submit(Transfer { time, from, to, amount: 1 + random.below(900) });
        index += 1;
    }
    let tally = ledger.settle();

    let mut output = Output::new();
    output.line(b'a', tally.accepted);
    output.line(b'f', tally.fees);
    let mut kind = 0;
    while kind < 4 {
        output.line(b'r', tally.refused[kind]);
        kind += 1;
    }
    output.line(b'x', tally.excess);

    let mut accounts = ledger.accounts();
    sort_by(&mut accounts, is_richer);
    output.line(b't', accounts.get(0).number as u64);
    output.line(b'b', accounts.get(0).balance);
    sort_by(&mut accounts, is_lower);
    let sum = accounts.fold(0, |sum: u64, it: &Account| mix(sum ^ it.balance ^ ((it.moves as u64) << 40)));
    output.line(b's', sum);
    if output.finish() { 0 } else { 1 }
}
