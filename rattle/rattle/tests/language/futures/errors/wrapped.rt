// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// `map` holds the future that it is given, though its signature doesn't say so.
async fn forever() {
    tasks::map(forever(), |()| ()).await
}
