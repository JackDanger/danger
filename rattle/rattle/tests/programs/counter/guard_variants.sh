# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh that are about a lock's guard.

# A guard's drop has its plain contract even if it keeps the lock, but then it can't pay the debt.
check_guard() {
    local drops='/MutexGuard-T-drop-by_hand/,/deref-by_hand/'

    sed -i '/Drop for MutexGuard/,/^}/s/unsafe { lock::release(self.lock) }/let _lock = self.lock;/' "$here/std/src/sync/mutex.rt"
    sed -i -e "$drops{/let \(callee\|declared\) =/,/returning refl/{/returning refl/!d}}" \
        -e "$drops{/have \[ .post. \]/d}" "$here/std/proofs/Concurrency/Sync/Mutex.antt"
    fails std "a guard's drop that keeps the lock" Sync/Mutex.antt caller.thread.owes paying debt_for
}

# hold LEVEL REST adds a partial function that takes a mutex at that level, and leaves its goals to the tactic.
hold() {
    local function="fn hold(mutex: &Mutex<u8, Leveled>) requires { mutex.now ≡ $1 } { let _guard = mutex.lock(); $2 }"

    edit counter/src/main.rt 'fn count<' "$function"$'\n''fn count<'
    echo 'pub from Rattle.core.specs.Lemmas.Auto use auto as hold-default_tactic' >> "$here/counter/proofs/Lib.antt"
}

# count_locked STEP adds a function that counts down under a mutex with a level, and never claims to end.
count_locked() {
    local function="fn count_locked(mutex: &Mutex<u8, Leveled>, mut left: u8) requires { mutex.now ≡ Some 1 }
{ let guard = mutex.lock(); while left > 0 { left -= $1; } guard.unlock(); }"

    edit counter/src/main.rt 'fn count<' "$function"$'\n''fn count<'
    edit counter/proofs/Invariants.antt 'ThisTarget⦄ where' "ThisTarget⦄ where
from Rattle.counter.crate.given use count_locked-loop-left-measure-given"
    cat >> "$here/counter/proofs/Invariants.antt" << 'END'
abbrev pub count_locked-loop-left-measure {𝓁} : count_locked-loop-left-measure-given {𝓁}
count_locked-loop-left-measure now = now.left
END

    edit counter/proofs/Lib.antt 'pub mod Sums' "from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
from Rattle.counter.crate.needs use count_locked-needs
from std.Path use refl
pub mod Sums"
    cat >> "$here/counter/proofs/Lib.antt" << 'END'
pub count_locked {𝓁} : count_locked-needs {𝓁}
count_locked = record {
  loop-left-settled = λ _ _ _. refl;
  overflow_sub-left = λ known. omega only known.loop-left-test.is;
  loop-left-smaller = λ known. omega only (known.left.is, known.loop-left-test.is);
  unlock-releases = λ _. refl;
}
END
}

# stay LEVEL adds a loop with no measure, before a mutex at that level is unlocked.
stay() {
    local function="fn stay(mutex: &Mutex<u8, Leveled>, stays: bool) requires { mutex.now ≡ $1 }
{ let guard = mutex.lock(); while stays {} guard.unlock(); }"

    edit counter/src/main.rt 'fn count<' "$function"$'\n''fn count<'
    edit counter/proofs/Lib.antt 'pub mod Sums' "from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
pub from Rattle.core.specs.Lemmas.Auto use auto as stay-default_tactic
pub mod Sums"
}

# serve LEVEL adds an endless loop that calls a partial function under a mutex at that level.
serve() {
    local function="fn serve(mutex: &Mutex<u8, Leveled>) requires { mutex.now ≡ $1 }
{ loop { let guard = mutex.lock(); hang(); guard.unlock(); } }"

    edit counter/src/main.rt 'fn count<' "fn hang() { loop {} } $function"$'\n''fn count<'
    edit counter/proofs/Lib.antt 'pub mod Sums' "from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
from Rattle.counter.crate.needs use serve-needs
from RattleLanguage.Options use is_some
from std.Path use ap, refl, ◌∙◌
pub mod Sums"
    cat >> "$here/counter/proofs/Lib.antt" << 'END'
pub serve {𝓁} : serve-needs {𝓁}
serve = record {
  hang-owes_nothing = λ known. known.lock-guard.ensures.value.is_owed ∙ ap is_some known.requires;
  unlock-releases = λ _. refl;
}
END
}

# give_back BODY adds a function that claims to pay a guard's debt.
give_back() {
    local function="fn give_back(guard: std::sync::MutexGuard<'_, u8>)
spec { λ run. releasing (λ _ _. any_effects) (λ _ guard. guard.debt) run } { $1 }"

    edit counter/src/main.rt 'fn count<' "$function"$'\n''fn count<'
    echo 'pub from Rattle.core.specs.Lemmas.Auto use auto as give_back-default_tactic' >> "$here/counter/proofs/Lib.antt"
}

# pass_closure BOUND BODY adds a closure that claims to pay a guard's debt, and a function that takes it.
pass_closure() {
    local functions="fn keep<F: FnOnce(std::sync::MutexGuard<'static, u8>) + $1>(work: F) -> F { work }
fn pass_closure() {
    let _work = keep(|guard: std::sync::MutexGuard<'static, u8>| spec {
        λ run. total_triple (λ _ _ _. panics_only_if ⊥) (λ _ _ _. ⊤) run
          λ account _ guard _ account_after. specs.paying guard.debt account ≡ account_after
    } { $2 });
}"

    edit counter/src/main.rt 'fn count<' "$functions"$'\n''fn count<'
    echo 'pub from RattleDescriptions.Locking use paying' >> "$here/counter/specs/Lib.antt"
    echo 'pub from Rattle.core.specs.Lemmas.Auto use auto as pass_closure-closure-1-FnOnce-call_once-default_tactic' \
        >> "$here/counter/proofs/Lib.antt"
}

check_counter() {
    edit forks/src/main.rt 'taken.now ≡ Some 1' 'taken.now ≡ Some 3'
    fails forks 'joining a child that may wait for a lock that is held' join_under_lock beside-ends

    hold None 'loop {}'
    proves counter 'holding a mutex with no level for ever'

    hold 'Some 1' 'loop {}'
    fails counter 'holding a mutex with a level for ever' lock-_guard-owes_nothing

    hold 'Some 1' ''
    proves counter 'dropping the guard of a mutex with a level'

    hold 'Some 1' 'drop(_guard);'
    fails counter 'dropping that guard through a bound' lock-_guard-owes_nothing 'call `unlock()`'

    hold 'Some 1' 'mutex.lock();'
    fails counter 'taking a mutex with a level twice' lock-ends IsOwing

    hold None 'Mutex::new(0u8).lock();'
    proves counter 'taking a plain mutex under one with no level'

    hold 'Some 1' 'Mutex::new(0u8).lock();'
    fails counter 'taking a plain mutex under one with a level' lock-owes_nothing

    give_back 'drop(guard)'
    fails counter 'a releasing function that pays nothing' give_back paying

    pass_closure core::marker::OnAccount 'drop(guard)'
    fails counter 'a closure that pays nothing' pass_closure-closure-1 'goal returns'

    pass_closure Send 'guard.unlock()'
    fails counter 'a closure that pays, for a plain bound' 'unless it is passed as `OnAccount`'

    count_locked 1
    proves counter 'a loop that ends, under a mutex with a level'

    count_locked 0
    fails counter 'a loop that may not end, under a mutex with a level' loop-left-smaller

    stay None
    proves counter 'an endless loop before unlocking a mutex with no level'

    stay 'Some 1'
    fails counter 'an endless loop before unlocking a mutex with a level' loop-stays-owes_nothing

    serve None
    proves counter 'a partial call before unlocking a mutex with no level'

    serve 'Some 1'
    fails counter 'a partial call before unlocking a mutex with a level' hang-owes_nothing 'is_owed true'
}
