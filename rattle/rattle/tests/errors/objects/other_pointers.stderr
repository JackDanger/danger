error: `ArcDyn<dyn Takes + Drop>` has no method `boxed` in scope
  --> other_pointers.rs:13:20
   |
13 |     object.clone().boxed();
   |                    ^^^^^

error: `ArcDyn<dyn Takes + Drop>` has no method `counted` in scope
  --> other_pointers.rs:14:12
   |
14 |     object.counted();
   |            ^^^^^^^

error: expected `Box<_, Global>`, found `ArcDyn<dyn Takes + Drop>`
  --> other_pointers.rs:18:18
   |
18 |     Takes::boxed(object.clone());
   |                  ^^^^^^^^^^^^^^

error: expected `Rc<_>`, found `ArcDyn<dyn Takes + Drop>`
  --> other_pointers.rs:19:20
   |
19 |     Takes::counted(object.clone());
   |                    ^^^^^^^^^^^^^^

error: `dyn Takes + Drop` doesn't implement `Takes`
  --> other_pointers.rs:20:5
   |
20 |     <dyn Takes>::boxed(object.clone());
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

error: expected `Box<dyn Takes + Drop, Global>`, found `ArcDyn<dyn Takes + Drop>`
  --> other_pointers.rs:20:24
   |
20 |     <dyn Takes>::boxed(object.clone());
   |                        ^^^^^^^^^^^^^^

error: `dyn Takes + Drop` doesn't implement `Takes`
  --> other_pointers.rs:21:5
   |
21 |     <dyn Takes>::counted(object);
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^

error: expected `Rc<dyn Takes + Drop>`, found `ArcDyn<dyn Takes + Drop>`
  --> other_pointers.rs:21:26
   |
21 |     <dyn Takes>::counted(object);
   |                          ^^^^^^

error: this needs an `unsafe` block
  --> other_pointers.rs:25:5
   |
25 |     std::object::unproved::sync::into_box(object)
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

found 9 errors
