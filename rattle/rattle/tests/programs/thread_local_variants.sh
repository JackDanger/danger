# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh that are about thread locals.

# add_local TYPE SCALAR declares a thread local of that source type, and describes it as a null of that MIR type.
add_local() {
    local null='Value.ptr (record { address = 0; provenance = no_provenance })'
    edit local/src/main.rt 'static VISITS: Visits;' "static VISITS: Visits; #[thread_local] static OTHER: $1;"
    edit local/proofs/Invariants.antt 'aggregate, to_values' 'aggregate, no_provenance, to_values'
    edit local/proofs/Invariants.antt 'abbrev pub VISITS' "abbrev pub OTHER {𝓁} : ThreadLocalItem {𝓁}
OTHER = record { type = λ _. Scalar Ty.$2; model = nil; value = λ _. $null }

abbrev pub VISITS"
}

check_local() {
    local source=local/src/main.rt described=local/proofs/Invariants.antt

    edit $source 'fn note(visits: &' "fn note<'a>(visits: &'a "
    proves local "naming the borrow's lifetime"

    edit $source 'fn note(visits: &' "fn note(visits: &'static "
    fails local 'borrowing it for longer than its function' 'may not live long enough'

    # A raw pointer gets past the borrow checker, so this one is left to the proof.
    edit $source 'fn note(visits: &' "fn note(visits: &'static "
    edit $source '&VISITS' '&*&raw const VISITS'
    edit local/proofs/Visit.antt '(⊑_meet (⊑_child ⊑_static) ⊑_static)' '⊑_static'
    fails local 'lending it for longer than its thread' Visit.antt

    edit $source 'first_answer ≡ 0' '0 ≡ first_answer'
    edit $source 'visits.now.0 ≡ ' '0 ≡ visits.now.'
    proves local 'turning the first answer around'

    edit $source 'first_answer ≡ 0' 'first_answer ≡ 1'
    edit $described 'u8 (pos 0)' 'u8 (pos 1)'
    edit $described 'number 0' 'number 1'
    fails local 'saying that it starts at 1' VISITS 'type and first value'

    add_local '*const u8' raw_pointer
    proves local 'one that starts as a null pointer'

    add_local '&u8' non_null
    fails local 'one that starts as a null reference' 'may hold only numbers'
}

check_destructors() {
    local merging=destructors/merging initial=destructors/initial

    edit $merging/specs/Lib.antt 'some 0' 'some ((0))'
    proves $merging "another spelling of the mutex's level"

    edit $merging/specs/Lib.antt 'some 0' 'some 1'
    fails $merging 'a destructor that takes a mutex at level 1' always_returns omega

    local nested=destructors/nested

    edit $nested/src/main.rt '3 < this-call' '4 < this-call'
    proves $nested 'a thread with a level to spare'

    edit $nested/src/main.rt '3 < this-call' '2 < this-call'
    fails $nested "a thread whose level is below its destructor's locks" join-ends

    edit $nested/specs/Lib.antt 'exit_level = 1' 'exit_level = 0'
    fails $nested 'a destructor that locks above its declared level' drop_at_exit

    edit $nested/src/main.rt 'specs.PENDING-exit_level' '0'
    fails $nested 'an accessor that asks for less than its level' access exit_level

    local buffer=destructors/uses/buffer

    edit $buffer/src/main.rt 'uses(POOL' 'uses(pool::POOL'
    proves $buffer 'another path to the thread local that it uses'

    # The stages are then in order by chance.
    edit $buffer/src/main.rt 'uses(POOL, ' 'uses('
    edit $buffer/proofs/Access.antt uses-pool-POOL uses-alloc-alloc-Global
    fails $buffer "a use that isn't declared" Access.antt omega

    local unused='struct Own(u8); impl Drop for Own { fn drop(&mut self); }
        thread_local! { static UNUSED: Own = Own(0);'
    edit $initial/src/main.rt 'thread_local! {' "$unused"
    proves $initial 'an unused one with a written drop'

    edit $initial/src/main.rt 'thread_local! {' "${unused/fn/#[partial] fn}"
    fails $initial 'a drop that may not end' 'thread_local!' drop_at_exit

    edit $initial/src/main.rt 'u32 = 5;' 'u32 = COUNT.replace(1);'
    fails $initial 'an initializer that uses its own thread local' impl-COUNT-LocalKey size

    edit $initial/src/main.rt 'uses(COUNT, Global)' 'uses(Global)'
    proves $initial 'leaving out a use that the destructor lacks'

    edit $initial/src/main.rt 'uses(COUNT, Global)' 'uses(COUNT)'
    fails $initial "a box whose allocator isn't declared" 'add `alloc::alloc::Global` to the `uses` of `initial::BOXED`'

    local cache=destructors/cache

    edit $cache/src/main.rt 'uses(SPARE)' 'uses(crate::SPARE)'
    proves $cache 'another path in a declaration'

    edit $cache/src/main.rt 'uses(SPARE)' 'uses(Global)'
    fails $cache "a destructor whose use isn't declared" 'dropping `cache::CACHE` needs `cache::SPARE`, which may be dropped first' \
        'through `cache::impl-Drop-for-Cache::drop`' 'through `cache::impl-SPARE-LocalKey::replace`' \
        'add `cache::SPARE` to the `uses` of `cache::CACHE`'

    edit $cache/src/main.rt 'SPARE.replace(Some(Spare(square)));' 'let f = || { SPARE.replace(None); }; f();'
    proves $cache 'a use in a closure'

    local branch=destructors/branch

    edit $branch/src/main.rt 'value >= 10' 'value >= 11'
    proves $branch 'another branch that is never taken'

    edit $branch/src/main.rt 'value >= 10' 'value >= 9'
    fails $branch 'a branch that may be taken' impl-Drop-for-Small-drop

    edit $branch/src/main.rt 'COUNT.replace(1);' ''
    edit $branch/src/main.rt 'COUNT.replace(0)' '0'
    proves $branch 'a caller that has only the written list'

    edit $branch/src/main.rt '[ types.COUNT-SLOT-stage {l} ]' '[ (types.COUNT-SLOT-staged {l}).number ]'
    edit $branch/src/main.rt 'COUNT.replace(0)' '0'
    proves $branch 'a caller of a list that is written another way'

    edit $cache/src/main.rt 'fn main()' $'fn noted() total_if {\n    Unit {0} -- AreAlive\n} { SPARE.replace(None); } fn main()'
    proves $cache 'the word in a comment'

    edit destructors/layers/app/src/main.rt '#[uses(Ticket)]' ''
    fails destructors/layers/app "another crate's private thread local" 'add `low::Ticket` to the `uses`'

    edit $branch/src/main.rt 'count_if(false)' 'count_if(true)'
    fails $branch 'an argument that asks for the use' count_if-ends
}
