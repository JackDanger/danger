// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A block's output borrows from what the block captures.
async fn outlives() -> u8 {
    let escaped;
    {
        let local = 1u8;
        let borrow = &local;
        escaped = async move { borrow }.await;
    }
    *escaped
}

// Its maker shows the bounds that its body needs.
async fn stores<'a>(mut long: &'static u8, short: &'a u8) {
    async { long = short }.await
}
