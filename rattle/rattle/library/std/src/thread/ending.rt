// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Joining a thread through a handle whose drop never waits.

use core::hint;
use core::mem::{self, ManuallyDrop};
use crate::sync::{Mutex, MutexGuard};
use crate::vec::Vec;
use super::orphans::{Held, Left};
use super::{JoinHandle, Joiner, ScopedJoinHandle};

/// Its drop empties what it holds, whose own drop might wait.
pub(crate) struct Ending(ManuallyDrop<Held<()>>);

impl Ending {
    pub(crate) fn of(handle: JoinHandle<()>) -> Ending {
        Ending(ManuallyDrop::new(handle.into_held()))
    }

    pub(super) fn of_scoped(handle: ScopedJoinHandle<'_, ()>) -> Ending {
        Ending(ManuallyDrop::new(handle.into_held()))
    }

    /// Waits until the thread has dropped its thread locals.
    #[partial]
    pub(crate) fn wait(&mut self) {
        if let Some(joiner) = self.0.joiner.take() {
            joiner.join();
        }
    }
}

impl Drop for Ending {
    fn drop(&mut self) {
        if let Left::Orphan(joiner) = self.0.release().give_up()
            && let Err(joiner) = joiner.try_join()
        {
            join_later(joiner);
        }
    }
}

const TRIES: u32 = 1024;

static LATE: Mutex<Late> = Mutex::new(Late {
    joiners: Vec::new(),
    kept: 0,
});

/// Threads that were dropping their thread locals when they lost their handles. By then it was too late for
/// them to free what the two share.
#[derive(Drop)]
struct Late {
    joiners: Vec<Joiner<()>>,

    /// How many hadn't ended at the last look.
    kept: usize,
}

/// This gives up, so that a handle's drop is total and a thread local may hold one.
fn lock_soon() -> Option<MutexGuard<'static, Late>> {
    for _ in 0..TRIES {
        if let Ok(late) = LATE.try_lock() {
            return Some(late);
        }
        hint::spin_loop();
    }
    None
}

/// It also joins the earlier ones that have ended, each time that the list has doubled. If the list stays
/// busy, what the two share is leaked.
fn join_later(joiner: Joiner<()>) {
    let Some(mut late) = lock_soon() else {
        return mem::forget(joiner)
    };
    if late.joiners.len() / 2 >= late.kept {
        for earlier in mem::take(&mut late.joiners) {
            if let Err(earlier) = earlier.try_join() {
                late.joiners.push(earlier);
            }
        }
        late.kept = late.joiners.len();
    }
    late.joiners.push(joiner);
}
