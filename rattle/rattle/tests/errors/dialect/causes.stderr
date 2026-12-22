error: the field `right` of `Pair` doesn't implement `Clone`
  --> causes.rs:13:12
   |
13 |     right: Opaque,
   |            ^^^^^^

error: the field `1` of `Word` doesn't implement `LoosePartialEq`
  --> causes.rs:20:14
   |
20 |     Word(u8, Option<Opaque>),
   |              ^^^^^^^^^^^^^^

error: expected `Option<app::Opaque>`, found `Option<app::wire::Opaque>`
  --> causes.rs:28:5
   |
28 |     it
   |     ^^

error: expected `C::Item::Item`, found `C::Item`
  --> causes.rs:35:5
   |
35 |     it
   |     ^^

error: expected `&mut [u8]`, found `(&str,)`
  --> causes.rs:39:5
   |
39 |     it
   |     ^^

error: `Vec<Option<Opaque>, Global>` doesn't have the method `clone` of `Clone`, since `Opaque` doesn't implement `Clone`
  --> causes.rs:43:8
   |
43 |     it.clone();
   |        ^^^^^

error: this needs a type annotation
  --> causes.rs:63:19
   |
63 |     let _picked = Opaque.pick()?;
   |                   ^^^^^^^^^^^^^^

error: this closure captures `tally`, but `&Tally` doesn't implement `Send`, since `Cell<u32>` doesn't implement `Sync`
  --> causes.rs:77:5
   |
77 |     share(|| read(&tally, step));
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^

error: this closure changes what it captures, so it isn't `Fn`
  --> causes.rs:82:5
   |
82 |     share(task);
   |     ^^^^^^^^^^^

error: `Opaque` has no method `parts` in scope
  --> causes.rs:86:34
   |
86 |     if let Some((tally, _)) = it.parts() {
   |                                  ^^^^^

error: `Opaque` has no method `token` in scope
  --> causes.rs:92:39
   |
92 |     if let Token::Word(first, _) = it.token() {
   |                                       ^^^^^

found 11 errors
