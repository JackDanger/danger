error: a borrowed value doesn't live long enough
  --> inside.rs:12:1
   |
12 | }
   | ^
note: the borrow is at inside.rs:11:10
   |
11 |     vec![&number]
   |          ^^^^^^^

error: a lifetime may not live long enough
  --> inside.rs:15:5
   |
15 |     vec![number]
   |     ^^^^^^^^^^^^

error: a lifetime may not live long enough
  --> inside.rs:19:5
   |
19 |     (first, second)
   |     ^^^^^^^^^^^^^^^

error: a lifetime may not live long enough
  --> inside.rs:23:5
   |
23 |     all.iter().peekable()
   |     ^^^^^^^^^^

error: this holds a value from `pair`, but `Rc<u8>` doesn't implement `Send`
  --> inside.rs:34:10
   |
34 |     send(pair().1);
   |          ^^^^^^^^

found 5 errors
