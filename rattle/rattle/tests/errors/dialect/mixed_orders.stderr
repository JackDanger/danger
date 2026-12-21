error: `Level<i32>` doesn't implement `LoosePartialOrd<Box<Level<i32>, Global>>`
  --> mixed_orders.rs:24:5
   |
24 |     &Level(1) < &Box::new(Level(2))
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

error: expected `Level<i32>`, found `Box<Level<i32>, Global>`
  --> mixed_orders.rs:24:17
   |
24 |     &Level(1) < &Box::new(Level(2))
   |                 ^^^^^^^^^^^^^^^^^^^

error: `u8` doesn't implement `LoosePartialOrd<T>`
  --> mixed_orders.rs:32:5
   |
32 |     left < right
   |     ^^^^^^^^^^^^

error: expected `u8`, found `T`
  --> mixed_orders.rs:32:12
   |
32 |     left < right
   |            ^^^^^

error: `Level<T>` doesn't implement `LoosePartialOrd<Box<Level<T>, Global>>`
  --> mixed_orders.rs:40:5
   |
40 |     left < right
   |     ^^^^^^^^^^^^

error: expected `Level<T>`, found `Box<Level<T>, Global>`
  --> mixed_orders.rs:40:12
   |
40 |     left < right
   |            ^^^^^

error: a type parameter can't be `str`, a slice or a `dyn`, even with `?Sized`, so write that type in its place, or make the pointer the parameter
  --> mixed_orders.rs:59:5
   |
59 |     left < right
   |     ^^^^^^^^^^^^

error: expected `Label<&str>`, found `Box<Label<&str>, Global>`
  --> mixed_orders.rs:59:12
   |
59 |     left < right
   |            ^^^^^

found 8 errors
