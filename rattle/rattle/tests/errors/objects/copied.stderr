error: a reference can't have an impl of `Clone`
  --> copied.rs:10:1
   |
10 | impl Clone for &mut (dyn Own + 'static) {
   | ^

error: neither the trait nor the type is from this crate
  --> copied.rs:16:1
   |
16 | impl Copy for &mut (dyn Own + 'static) {}
   | ^

error: neither the trait nor the type is from this crate
  --> copied.rs:18:1
   |
18 | impl Copy for Pin<&mut (dyn Own + 'static)> {}
   | ^

found 3 errors
