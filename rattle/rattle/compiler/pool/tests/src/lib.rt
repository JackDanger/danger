// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two callers that are proved from the pool's contract, and tests of what the contract doesn't say.

#![targets("x86_64-linux")]
#![total(derives)]
#![dialect(Rust)]

ghost { from RattleLemmas.Quantifiers use AllZip };
ghost { from std.List use map };

#[cfg(test)]
mod tests;

use pool::Pool;

pub fn halve_row(pool: &Pool, row: &[u32]) -> Vec<u32>
    ensures { result ≡ map (λ cell. cell / 2) row.now }
    panics_only_if { ⊥ }
{
    pool.map(
        row,
        |cell|
            ensures { result ≡ cell.now / 2 }
            panics_only_if { ⊥ }
        { *cell / 2 },
    )
}

pub fn halve_table(pool: &Pool, table: &[Vec<u32>]) -> Vec<Vec<u32>>
    ensures {
        AllZip
          (λ row halved. halved ≡ map (λ cell. cell / 2) row)
          table.now result
    }
    panics_only_if { ⊥ }
{
    pool.map(
        table,
        |row|
            ensures { result ≡ map (λ cell. cell / 2) row.now }
            panics_only_if { ⊥ }
        { halve_row(pool, row) },
    )
}
