error: a type parameter can't be `str`, a slice or a `dyn`, even with `?Sized`, so write that type in its place, or make the pointer the parameter
  --> refused.rs:22:19
   |
22 |     PartialEq::eq("a", &Mine)
   |                   ^^^

error: expected `&&str`, found `&str`
  --> refused.rs:26:26
   |
26 |     PartialEq::eq(&Mine, "a")
   |                          ^^^

error: a type parameter can't be `str`, a slice or a `dyn`, even with `?Sized`, so write that type in its place, or make the pointer the parameter
  --> refused.rs:30:23
   |
30 |     fmt::Pointer::fmt(text, f)
   |                       ^^^^

error: a type parameter can't be `str`, a slice or a `dyn`, even with `?Sized`, so write that type in its place, or make the pointer the parameter
  --> refused.rs:34:18
   |
34 |     Any::type_id("a")
   |                  ^^^

found 4 errors
