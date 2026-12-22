# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh that make raw system calls.

check_linux() {
    edit linux/unclaimed/src/main.rt '[0; 4]' '[0; 8]'
    proves linux/unclaimed 'a larger buffer'

    edit linux/unclaimed/src/main.rt 'open(b"none\0"' 'open(b"none"'
    fails linux/unclaimed 'a path with no zero' 'open-requires-clause-string_1'

    edit linux/unclaimed/src/main.rt 'open(b"none\0"' 'open(b"no\0ne\0"'
    fails linux/unclaimed 'a path with two zeros' 'open-requires-clause-string_1'

    edit linux/unclaimed/src/main.rt 'open(b"none\0", O_NOCTTY' 'open(b"none\0", 0'
    fails linux/unclaimed $'flags that the table doesn\'t allow' 'open-requires-clause-may_pass'

    edit linux/unclaimed/src/main.rt '[0; 144]' '[0; 143]'
    fails linux/unclaimed 'a short struct' 'fstat-requires'

    edit linux/unclaimed/src/main.rt 'b"hi\n"' 'b""'
    proves linux/unclaimed 'an empty buffer'

    edit linux/unclaimed/src/main.rt 'Some(&[0; 16]), None' 'Some(&[0; 15]), None'
    fails linux/unclaimed 'a short struct in an option' 'clock_nanosleep-requires-clause-bytes_3'

    edit linux/unclaimed/src/main.rt 'Some(&[0; 16]), None' 'Some(&[0; 16]), Some(&mut [0; 16])'
    fails linux/unclaimed 'a pointer where the table wants null' 'clock_nanosleep-requires-clause-may_pass'

    edit linux/unclaimed/src/main.rt '(0, None, 0, 0)' '(0, None, 56, 0)'
    fails linux/unclaimed 'a null pointer with a size' 'sched_getattr-requires-clause-buffer_2_not_empty'

    edit linux/unclaimed/src/main.rt '#[unconfined]' 'fn confined() { unsafe { linux::close(9) }; } #[unconfined]'
    fails linux/unclaimed 'a call from code with no IO' 'may do any IO'

    edit linux/unclaimed/src/main.rt '#[unconfined]' '#[total] #[unconfined] fn waits(pipe: u32) { linux::read(pipe, &mut [0; 1]); } #[unconfined]'
    fails linux/unclaimed 'a read in total code' 'read-ends'

    edit linux/unclaimed/src/main.rt '#[unconfined]' '#[total] #[unconfined] fn waits(file: u32) { unsafe { linux::close(file) }; } #[unconfined]'
    fails linux/unclaimed 'a close in total code' 'close-ends'

    edit linux/others/src/main.rt 'terminal = [0, 1,' 'terminal = [0, 0,'
    fails linux/others 'flags in memory that the table forbids' 'requires-clause-may_start'

    edit linux/others/src/main.rt '&mut message, 2,' '&mut message, 3,'
    fails linux/others 'a text longer than its buffer' 'msgrcv-requires-clause-buffer_2'

    edit linux/exists/src/main.rt $'b\'n\'' $'b\'m\''
    fails linux/exists 'opening another file' 'open-answer-always'

    edit linux/exists/src/main.rt 'close(answer as u32)' 'close(1)'
    fails linux/exists 'closing another descriptor' 'close-always'

    edit linux/exists/src/main.rt 'unsafe { linux::close(answer as u32) };' ''
    fails linux/exists 'leaving it open' main-returns

    # A function that is refused has no goals to answer.
    local answers=$(sed -n '/^pub main-/,$p' "$here/linux/exists/proofs/Lib.antt")
    edit linux/exists/proofs/Lib.antt "$answers" ''
    edit linux/exists/src/main.rt 'return 1;' 'linux::exit_group(0);'
    fails linux/exists 'an exit under a claim' 'may do any IO'
}
