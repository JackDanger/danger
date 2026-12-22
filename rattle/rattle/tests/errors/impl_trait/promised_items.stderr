error: a generic type may not live long enough
 --> promised_items.rs:6:1
  |
6 | fn unbounded<'a, T>(_: &'a u8) -> impl DoubleEndedIterator<Item = &'a T> + 'a {
  | ^

error: a generic type may not live long enough
 --> promised_items.rs:6:1
  |
6 | fn unbounded<'a, T>(_: &'a u8) -> impl DoubleEndedIterator<Item = &'a T> + 'a {
  | ^

error: a borrowed value doesn't live long enough
  --> promised_items.rs:19:5
   |
19 |     }
   |     ^
note: the borrow is at promised_items.rs:18:23
   |
18 |         last = kept(&[&value]).next_back();
   |                       ^^^^^^

found 3 errors
