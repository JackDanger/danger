// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

// A binding or an inner bound has to name exactly one associated type.

fn misspelled<I: Iterator<Item: Copy, Itme: Send> + Clone>() {}

trait Front {
    type Item;
}

trait Back {
    type Item;
}

trait Both: Front + Back {}

fn ambiguous<T: Both<Item = u8>>() {}
