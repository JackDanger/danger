// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 17

#![dialect(Rust)]

fn main() -> u8 {
    let (mut list, array, name) = (vec![1u8, 2], [1u8, 2], String::from("ab"));
    let slice: &[u8] = &array;
    let mut n = 3u8;
    let answers = [
        list == array, array == list, list == slice, slice == &list, list != [1, 2, 3], list[..1] == [1],
        &mut list[..] == array, *slice == array, name == "ab", "ab" == name, &name == "ab", name != *"b",
        &&name == &"ab", &mut n == &3, &&2u8 < &&3, name < String::from("b"), Some(&1u8) != None,
    ];
    answers.iter().filter(|it| **it).count() as u8
}
