// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//= undecided: a method of a `dyn` names `Self` again

trait Shape { fn twin(&self) -> Self; }

fn f(shape: &(dyn Shape + Drop)) { let _twin = shape.twin(); }
