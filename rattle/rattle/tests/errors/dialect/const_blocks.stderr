error: a `const` block can't use a variable from outside it
 --> const_blocks.rs:5:13
  |
5 |     const { number }
  |             ^^^^^^

error: a constant can't depend on a generic parameter, except to forward a bound's constant, or its impl's const parameter (a `usize` in a trait's impl)
 --> const_blocks.rs:9:21
  |
9 |     const { assert!(N > 0) }
  |                     ^

error: computing this constant panics or allocates
  --> const_blocks.rs:12:1
   |
12 | fn never_runs() -> Option<String> {
   | ^

error: closures, and pointers to functions with a `pin` parameter or over 16 parameters, in a length, a const argument, a discriminant or a generic function's `const` block aren't supported yet
  --> const_blocks.rs:17:27
   |
17 |     let closure = const { || 1 };
   |                           ^^^^

found 4 errors
