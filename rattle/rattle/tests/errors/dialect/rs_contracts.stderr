error: a `.rs` file can't have a contract or ghost code; rename it to `.rt` and add `#![dialect(Rust)]`
 --> rs_contracts.rs:6:31
  |
6 | fn with_a_clause(a: u8) -> u8 requires { a < 9 } { a }
  |                               ^^^^^^^^^^^^^^^^^^

error: a `.rs` file can't have a contract or ghost code; rename it to `.rt` and add `#![dialect(Rust)]`
 --> rs_contracts.rs:8:18
  |
8 | struct Fielded { ghost kept: { ℕ } }
  |                  ^^^^^^^^^^^^^^^^^

error: a `.rs` file can't have a contract or ghost code; rename it to `.rt` and add `#![dialect(Rust)]`
  --> rs_contracts.rs:11:5
   |
11 |     ghost member: { ℕ };
   |     ^^^^^^^^^^^^^^^^^^^^

error: a `.rs` file can't have a contract or ghost code; rename it to `.rt` and add `#![dialect(Rust)]`
  --> rs_contracts.rs:13:22
   |
13 |     fn method(&self) panics_only_if { ⊥ };
   |                      ^^^^^^^^^^^^^^^^^^^^

error: a `.rs` file can't have a contract or ghost code; rename it to `.rt` and add `#![dialect(Rust)]`
  --> rs_contracts.rs:16:17
   |
16 | fn with_a_level<level l>() logic l {}
   |                 ^^^^^^^

error: a `.rs` file can't have a contract or ghost code; rename it to `.rt` and add `#![dialect(Rust)]`
  --> rs_contracts.rs:21:13
   |
21 |             prove!{ 0 ≡ 0 };
   |             ^^^^^^^^^^^^^^^

error: a `.rs` file can't have a contract or ghost code; rename it to `.rt` and add `#![dialect(Rust)]`
  --> rs_contracts.rs:22:42
   |
22 |             let _closure = |a: u8| -> u8 ensures { result ≡ a } { a };
   |                                          ^^^^^^^^^^^^^^^^^^^^^^

error: a `.rs` file can't have a contract or ghost code; rename it to `.rt` and add `#![dialect(Rust)]`
  --> rs_contracts.rs:25:28
   |
25 |                 fn twice() total_if { ⊤ } {}
   |                            ^^^^^^^^^^^^^^

error: a `.rs` file can't have a contract or ghost code; rename it to `.rt` and add `#![dialect(Rust)]`
  --> rs_contracts.rs:32:15
   |
32 |     fn nested<level l>() {}
   |               ^^^^^^^

error: a `.rs` file can't have a contract or ghost code; rename it to `.rt` and add `#![dialect(Rust)]`
  --> rs_contracts.rs:36:23
   |
36 |     let _closure = || for "x86-64-v3" { code } {};
   |                       ^^^^^^^^^^^^^^^^^^^^^^^^

found 10 errors
