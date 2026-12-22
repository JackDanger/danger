// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::future::Future;

struct Task<'f, T>(&'f pin mut (dyn Future<Output = T> + Drop));

fn longer<'f, 'a>(task: Task<'f, &'a u8>) -> Task<'f, &'static u8> {
    let Task(future) = task;
    Task(future)
}

fn as_a_whole<'f, 'a>(task: Task<'f, &'a u8>) -> Task<'f, &'static u8> {
    task
}
