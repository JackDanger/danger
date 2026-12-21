// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A verdict for a program that holds a foreign value.

#[rust_path = "code"]
extern "Rust" {
    type Text: Drop + Send + Sync;

    #[rust_name = "Text::default"]
    fn new_text() -> Text;

    #[rust_name = "Text::push"]
    fn push(text: &mut Text, more: &str);

    #[rust_name = "Text::as_str"]
    fn as_str(text: &Text) -> &str;
}

fn on_any_thread<T: Send + Sync>(it: T) -> T {
    it
}

fn main() -> u8 {
    let mut text = on_any_thread(new_text());
    push(&mut text, "abc");
    if as_str(&text).len() == 3 { 42 } else { 1 }
}
