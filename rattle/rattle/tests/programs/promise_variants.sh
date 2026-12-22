# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh that hand a promise to a thread.

check_promised() {
    edit promised/src/main.rt 'promise.notify_all(&mut inside.flag);' 'std::slot::from_array([promise]);'
    fails promised "a child that doesn't keep the promise" exchange-closure-1 'goal returns'

    edit promised/src/main.rt 'specs.paying promise.debt account ≡ account_after' '⊤'
    fails promised "a child that doesn't say that it will" 'goal spawn-requires'

    edit promised/src/main.rt '(λ account _ _. (slot.now' '(λ account _ promise. (promise.may_move ≡ true) × (slot.now'
    fails promised 'a child that wants to hand it on' 'goal spawn-requires'

    edit promised/src/main.rt '0 account) run' '0 account × specs.MayWaitFor 1 account) run'
    fails promised "a child that wants a lock at the promise's level" 'goal spawn-requires'

    edit promised/src/main.rt 'promise.spawn(' 'let (mut early, waiter) = waiter.split(); early.sleep(); promise.spawn('
    fails promised 'waiting before the hand-over' 'goal sleep-ends'

    edit promised/src/main.rt 'inside.value = 7;' ''
    fails promised 'notifying with no value' 'goal invariant_of-inside'
}
