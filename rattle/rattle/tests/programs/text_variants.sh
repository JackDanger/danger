# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh that are about text.

check_text() {
    local source=text/src/main.rt

    edit $source 'fn again(n: u32)' 'fn again(n: u16)'
    proves text 'parsing at a larger type'

    edit $source 'fn again(n: u32)' 'fn again(n: u64)'
    fails text 'parsing at a smaller type' it.ranges.n

    edit $source '"#{}", n' '"#{n}"'
    proves text 'naming the argument in its hole'

    edit $source '"#{}"' '"#{:4}"'
    edit text/proofs/Lib.antt 'refl it.format!new.ensures.value.0' \
        'refl (it.format!width.ensures.value ∙ it.format!new.ensures.value.0)'
    edit text/proofs/Lib.antt 'std.Path use refl' 'std.Path use refl, ◌∙◌'
    fails text 'claiming the digits of a padded number' is_plain

    edit $source '"#{}"' '"#{:x}"'
    fails text 'claiming the digits of a hex number' 'format!display'

    edit $source 'char>) -> bool {' 'char>) -> bool ensures { ⊤ } {'
    proves text 'claiming nothing of a dyn iterator'

    edit $source 'char>) -> bool {' 'char>) -> bool ensures { result ≡ false } {'
    fails text 'claiming that a dyn iterator has an item' is_spent returns

    edit $source 'String) -> bool {' 'String) -> bool ensures { ⊤ } {'
    proves text 'claiming nothing of a text behind a dyn writer'

    edit $source 'String) -> bool {' 'String) -> bool ensures { line.new ≡ line.old } {'
    fails text 'claiming that a dyn writer keeps its text' exclaim_in returns

    edit $source 'Write) -> bool {' 'Write) -> bool ensures { result ≡ true } {'
    fails text 'claiming that a dyn writer succeeds' exclaim returns

    edit $source 'Write) -> bool {' 'Write) -> bool requires { dyn-Write.failed out.old ≡ Some false } {'
    fails text "naming a dyn writer's members" dyn-Write

    edit $source '"né".trim()' 'unsafe { std::str::from_utf8_unchecked("né".as_bytes()) }'
    proves text "making text from a text's bytes"

    edit $source '"né".trim()' 'unsafe { std::str::from_utf8_unchecked(b"\xff") }'
    fails text 'making text from other bytes' from_utf8_unchecked-requires
}
