error: `u16` has no method `halved` in scope
 --> macro_places.rs:9:69
  |
9 |     ($($name:ident: $ty:ty),*) => { $(fn $name(it: $ty) -> $ty { it.halved() })* };
  |                                                                     ^^^^^^
note: in the macro call at macro_places.rs:12:1
   |
12 | halves!(half: u16);
   | ^^^^^^^^^^^^^^^^^^^

error: `Gauge` doesn't implement `Add<Gauge>`
  --> macro_places.rs:15:36
   |
15 |     ($left:expr, $right:expr) => { $left + $right };
   |                                    ^^^^^^^^^^^^^^
note: in the macro call at macro_places.rs:19:24
   |
19 |     ($value:expr) => { sum!($value, $value) };
   |                        ^^^^^^^^^^^^^^^^^^^^
note: in the macro call at macro_places.rs:41:5
   |
41 |     twice!(Gauge);
   |     ^^^^^^^^^^^^^

error: `Gauge` has no visible field `level`
  --> macro_places.rs:33:27
   |
33 |             () => { Gauge.level };
   |                           ^^^^^
note: in the macro call at macro_places.rs:45:5
   |
45 |     level!();
   |     ^^^^^^^^

error: this type or trait has no member `full`
  --> macro_places.rs:51:18
   |
51 |         { Gauge::full() }
   |                  ^^^^

error: nothing named `missing` is in scope
  --> macro_places.rs:57:9
   |
57 |         "{} {} {missing}",
   |         ^^^^^^^^^^^^^^^^^

error: `Option<u8>` doesn't implement `Display`
  --> macro_places.rs:59:9
   |
59 |         Some(count),
   |         ^^^^^^^^^^^

error: expected `u8`, found `&str`
  --> macro_places.rs:64:5
   |
64 |     assert_eq!(1u8, "one");
   |     ^^^^^^^^^^^^^^^^^^^^^^

error: expected `bool`, found `usize`
  --> macro_places.rs:69:5
   |
69 |     names.len() + vec![0u8].len()
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

error: `[Gauge; 1]` doesn't implement `Debug`, since `Gauge` doesn't implement `Debug`
  --> macro_places.rs:74:26
   |
74 |         println!("{:?}", [Gauge]);
   |                          ^^^^^^^

error: no rule of the macro matches these arguments
  --> macro_places.rs:78:24
   |
78 |         println!("{}", sum!(1));
   |                        ^^^^^^^

error: no macro named `product` is in scope
  --> macro_places.rs:82:24
   |
82 |         println!("{}", product!(1, 2));
   |                        ^^^^^^^^^^^^^^

found 11 errors
