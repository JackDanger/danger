// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    for text in ["", "né", "true", "\"'\n\0\u{7f}\u{200b}😀"] {
        println!("{} {} {}", text.escape_debug(), text.escape_default(), text.escape_unicode());
        let units: Vec<u16> = text.encode_utf16().collect();
        println!("{units:x?} {:?} {}", String::from_utf16(&units), text.as_bytes().escape_ascii());
        println!("{:?} {:?}", text.parse::<bool>(), text.parse::<char>().map_err(|error| error.to_string()));
        println!("{} {} {:?}", text.floor_char_boundary(2), text.ceil_char_boundary(2), text.chars());
    }

    let units = [0xd800, 0x41, 0xdc00, 0xd83d, 0xde00, 0xd800];
    println!("{} {:?}", String::from_utf16_lossy(&units), char::decode_utf16(units).collect::<Vec<_>>());
    println!("{:?}", String::from_utf8_lossy(b"a\xff\xe2\x82b\xed\xa0\x80\xf0\x9f"));
    println!("{:?} {:?} {:?}", char::try_from(0xd800u32), u8::try_from('é'), u8::try_from('ā'));

    println!("{:?} {:?}", "".repeat(usize::MAX), "é".repeat(2));

    let text = "a,,é,";
    println!("{:?} {:?}", "aaa".rmatch_indices("aa").next(), "é".rmatch_indices("").collect::<Vec<_>>());
    println!("{:?}", text.match_indices(',').rev().collect::<Vec<_>>());
    println!("{:?}", text.rsplit_terminator(",").collect::<Vec<_>>());
    println!("{:?}", text.split_inclusive(',').rev().collect::<Vec<_>>());
    let mut parts = text.split_terminator(',');
    println!("{:?}", [parts.next_back(), parts.next(), parts.next(), parts.next_back()]);
}
