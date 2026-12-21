error: this impl applies to some of the same types as `app::impl-Computed-for-u8-THREE`
  --> numbers.rs:11:9
   |
11 |         impl $name for [u8; 3] {}
   |         ^
note: in the macro call at numbers.rs:24:1
   |
24 | for_lengths!(Computed);
   | ^^^^^^^^^^^^^^^^^^^^^^^

error: this impl applies to some of the same types as `app::impl-Computed-for-u8-3`
  --> numbers.rs:25:1
   |
25 | impl Computed for [u8; THREE] {}
   | ^

error: this impl applies to some of the same types as `app::impl-Generic-for-u16-4`
  --> numbers.rs:28:1
   |
28 | impl<const N: usize> Generic for [u16; N] {}
   | ^

error: this impl applies to some of the same types as `app::impl-Generic-for-u16-N`
  --> numbers.rs:29:1
   |
29 | impl Generic for [u16; 4] {}
   | ^

error: this impl applies to some of the same types as `app::impl-Counted-for-Count-THREE`
  --> numbers.rs:40:1
   |
40 | impl Counted for Count<3> {}
   | ^

error: this impl applies to some of the same types as `app::impl-Counted-for-Count-3`
  --> numbers.rs:48:1
   |
48 | impl Counted for Count<THREE> {}
   | ^

error: `[u8; 11]` doesn't implement `OtherElement`
  --> numbers.rs:57:5
   |
57 |     other_element::<[u8; 11]>();
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^

error: `[u8; N]` doesn't implement `OtherElement`
  --> numbers.rs:58:5
   |
58 |     other_element::<[u8; N]>();
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^

found 8 errors
