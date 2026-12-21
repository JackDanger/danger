// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::borrow::Cow;
use std::path::Path;
use std::rc::Rc;

struct Label {
    text: Box<str>,
    code: Box<[u8]>,
}

impl AsRef<str> for Label {
    fn as_ref(&self) -> &str {
        &self.text
    }
}

impl AsRef<[u8]> for Label {
    fn as_ref(&self) -> &[u8] {
        &self.code
    }
}

fn length(text: impl AsRef<str>) -> usize {
    text.as_ref().len()
}

fn or_none(text: &str) -> Cow<'_, str> {
    if text.is_empty() { Cow::Owned(String::from("none")) } else { Cow::Borrowed(text) }
}

struct Word<'a>(Cow<'a, str>);

fn shortened<'a>(word: Word<'static>) -> Word<'a> {
    word
}

fn is_absolute(path: impl AsRef<Path>) -> bool {
    let path: &Path = path.as_ref();
    path.is_absolute()
}

fn main() {
    let label = Label { text: Box::from("first"), code: Box::new([1, 2]) };
    let text: &str = label.as_ref();
    let code: &[u8] = label.as_ref();
    println!("{} {} {}", text, code.len(), length(&label));

    let shared: Rc<str> = Rc::from(text);
    let other = Rc::clone(&shared);
    println!("{} {}", other, Rc::strong_count(&other));

    println!("{} {}", shortened(Word(or_none(""))).0, is_absolute(Path::new("/a")));
}
