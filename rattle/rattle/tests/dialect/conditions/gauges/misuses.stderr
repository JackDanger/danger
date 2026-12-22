error: this `match` has no arm for some values
 --> misuses.rs:7:11
  |
7 |     match unit { Unit::Bar => {}, Unit::Pascal => {} }
  |           ^^^^

error: this type has private fields, or may gain more
  --> misuses.rs:11:9
   |
11 |     let Reading { level } = reading;
   |         ^^^^^^^^^^^^^^^^^

error: this type has private fields, or may gain more
  --> misuses.rs:14:26
   |
14 | fn builds() -> Reading { Reading { level: 1, ..Reading::default() } }
   |                          ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

error: this doesn't match how a struct or a variant is declared
  --> misuses.rs:16:29
   |
16 | fn builds_unit() -> Fault { Fault::Stuck }
   |                             ^^^^^^^^^^^^

error: a field here is private
  --> misuses.rs:18:30
   |
18 | fn builds_tuple() -> Fault { Fault::Leaking(1) }
   |                              ^^^^^^^^^^^^^^^^^

error: this doesn't match how a struct or a variant is declared
  --> misuses.rs:20:56
   |
20 | fn passes_constructor() -> Option<Fault> { Some(1).map(Fault::Leaking) }
   |                                                        ^^^^^^^^^^^^^^

error: a field here is private
  --> misuses.rs:22:58
   |
22 | fn matches_tuple(fault: Fault) -> bool { matches!(fault, Fault::Leaking(_)) }
   |                                                          ^^^^^^^^^^^^^^^^^

found 7 errors
