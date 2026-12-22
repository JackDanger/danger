// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What collecting, extending and counting give, on a shop's stock and ledger.

#![total]

use std::collections::VecDeque;

ghost { from Rattle.core.specs.Lemmas.Traits.Iterator use count_from };
ghost { from Rattle.core.specs.Text.Characters use characters_of };
ghost { from Rattle.core.specs.Traits.Iterator.Drained use kept };
ghost { from std.List use map, reverse };

#[derive(Clone, Copy)]
pub struct Entry {
    pub account: u16,
    pub cents: u32,
}

#[derive(Drop)]
pub struct Ledger {
    pub entries: Vec<Entry>,
    pub page: u8,
}

#[derive(Clone, Copy)]
pub struct Lockers {
    pub first: u16,
    pub past: u16,
}

#[derive(Drop)]
pub struct Tag {
    pub letters: Vec<char>,
    pub cents: u32,
}

pub fn next_page(ledger: Ledger) -> Ledger
    ensures { result.entries ≡ ledger.entries }
{
    let Ledger { entries, page } = ledger;
    Ledger {
        entries: entries.into_iter().collect(),
        page: page.wrapping_add(1),
    }
}

pub fn snapshot(ledger: &Ledger) -> Vec<Entry>
    ensures { result ≡ ledger.now.entries }
{
    ledger.entries.iter().copied().collect()
}

pub fn backed_up(prices: &[u64]) -> (Vec<u64>, bool)
    ensures { result.0 ≡ prices.now }
{
    (prices.iter().cloned().collect(), prices.is_empty())
}

pub fn with_spare<T: Clone + Drop>(shelf: &[T], spare: T) -> Vec<T>
    ensures { length result ≡ length shelf.now + 1 }
{
    let mut display: Vec<T> = shelf.iter().cloned().collect();
    display.push(spare);
    display
}

pub fn undo_order(ledger: &Ledger) -> Ledger
    ensures { reverse result.entries ≡ ledger.now.entries }
    ensures page { result.page ≡ ledger.now.page }
{
    Ledger {
        entries: ledger.entries.iter().rev().copied().collect(),
        page: ledger.page,
    }
}

pub fn are_free(entries: &[Entry]) -> Vec<bool>
    ensures { length result ≡ length entries.now }
{
    entries.iter().map(|entry| entry.cents == 0).collect()
}

pub fn accounts(entries: &[Entry]) -> Vec<u16>
    ensures { result ≡ map (λ (it : types.Entry). it.account) entries.now }
{
    entries.iter().map(|entry| entry.account).collect()
}

pub fn cartons(bottles: &[u32], sold_loose: bool) -> Option<Vec<u32>>
    ensures { sold_loose ≡ false → result ≡ Some (map (λ it. it / 6) bottles.now) }
    ensures loose { sold_loose ≡ true → result ≡ None }
{
    if sold_loose {
        return None;
    }
    Some(bottles.iter().copied().map(|count| count / 6).collect())
}

pub fn of_account(entries: Vec<Entry>, account: u16) -> Vec<Entry>
    ensures { length result ≤ length entries }
{
    entries
        .into_iter()
        .filter(|entry| entry.account == account)
        .collect()
}

pub fn too_long(mut planks: Vec<u8>, offcut: u8) -> Vec<u8>
    ensures { result ≡ kept (ltb 40) (planks ++ [ offcut ]) }
{
    planks.push(offcut);
    planks.into_iter().filter(|inches| 40 < *inches).collect()
}

pub fn after_fee(entries: &[Entry], fee: u32) -> Vec<u32>
    ensures { length result ≤ length entries.now }
{
    entries
        .iter()
        .filter_map(|entry| entry.cents.checked_sub(fee))
        .collect()
}

pub fn keys_to_cut(lockers: Lockers) -> (usize, Vec<u16>)
    ensures { (result.0 ≡ lockers.past - lockers.first) × (length result.1 ≡ result.0) }
{
    let numbers: Vec<u16> = (lockers.first..lockers.past).collect();
    (numbers.len(), numbers)
}

pub fn later_rows(ledger: &Ledger, skipped: usize) -> Vec<usize>
    ensures { result ≡ count_from skipped (length ledger.now.entries - skipped) }
{
    (skipped..ledger.entries.len()).collect()
}

pub fn opening_ledger(members: u16, cents: u32) -> Ledger
    ensures { (length result.entries ≡ members) × (result.page ≡ 1) }
{
    let entries = (0..members)
        .map(|account| Entry { account, cents })
        .collect();
    Ledger { entries, page: 1 }
}

pub fn with_rows(entries: Vec<Entry>) -> Vec<(usize, Entry)>
    ensures { length result ≡ length entries }
{
    entries.into_iter().enumerate().collect()
}

pub fn are_covered(prices: &[u32], budgets: &[u32]) -> Vec<bool>
    ensures { length result ≡ min (length prices.now) (length budgets.now) }
{
    prices
        .iter()
        .zip(budgets.iter())
        .map(|pair| *pair.0 <= *pair.1)
        .collect()
}

pub fn bound_together(carried: Vec<Entry>, ledger: Ledger) -> Ledger
    ensures { result.entries ≡ carried ++ ledger.entries }
{
    let Ledger { entries, page } = ledger;
    Ledger {
        entries: carried.into_iter().chain(entries).collect(),
        page,
    }
}

pub fn cut_in(orders: Vec<u64>, rush: u64) -> VecDeque<u64>
    ensures { result ≡ [ rush ] ++ orders }
{
    let mut queue: VecDeque<u64> = orders.into_iter().collect();
    queue.push_front(rush);
    queue
}

pub fn post_batch(ledger: &mut Ledger, batch: &[Entry]) -> usize
    ensures { ledger.new.entries ≡ ledger.old.entries ++ batch.now }
    ensures total { result ≡ length ledger.old.entries + length batch.now }
{
    ledger.entries.extend(batch.iter());
    ledger.entries.len()
}

pub fn pay_in_halves(ledger: &mut Ledger, bill: Entry)
    ensures { length ledger.new.entries ≡ length ledger.old.entries + 2 }
{
    let half = Entry {
        account: bill.account,
        cents: bill.cents / 2,
    };
    ledger.entries.extend([half, half]);
}

pub fn room_left(ledger: &Ledger, capacity: usize) -> usize
    ensures { result ≡ capacity - length ledger.now.entries }
{
    let used = ledger.entries.iter().count();
    capacity.saturating_sub(used)
}

pub fn spare_bytes(label: &str, room: usize) -> Option<usize>
    ensures { length label.now ≤ room → result ≡ Some (room - length label.now) }
    ensures over { room < length label.now → result ≡ None }
{
    let size = label.bytes().count();
    if room < size {
        return None;
    }
    Some(room - size)
}

pub fn width_and_size(label: &str) -> (usize, usize)
    ensures { result.0 ≤ result.1 × (result.1 ≡ length label.now) }
{
    let width = label.chars().count();
    let size = label.len();
    (width, size)
}

pub fn big_sales(ledger: &Ledger, floor: u32) -> Option<usize>
    ensures { (found : ℕ) → result ≡ Some found → found ≤ length ledger.now.entries }
{
    let found = ledger
        .entries
        .iter()
        .filter(|entry| floor <= entry.cents)
        .count();
    if found == 0 {
        return None;
    }
    Some(found)
}

pub fn price_tag(label: &str, entry: Entry) -> Tag
    ensures { (result.letters ≡ characters_of label.now) × (result.cents ≡ entry.cents) }
{
    Tag {
        letters: label.chars().collect(),
        cents: entry.cents,
    }
}
