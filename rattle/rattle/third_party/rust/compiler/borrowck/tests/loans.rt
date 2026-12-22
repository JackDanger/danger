// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

#[derive(Clone, Copy)]
struct Pair { a: u8, b: u8 }

fn fields_apart(p: &mut Pair) { let a = &mut p.a; p.b = 1; *a = 2; }
fn bad_field_and_whole(p: &mut Pair) { let a = &mut p.a; let _q = *p; *a = 2; }

fn columns(s: &mut [Pair; 2], i: usize, j: usize) { let a = &mut s[i].a; s[j].b = 1; *a = 2; }
fn bad_two_elements(s: &mut [u8], i: usize, j: usize) { let a = &mut s[i]; s[j] = 1; *a = 2; }

fn behind_shared(x: &u8, y: &u8) { let mut s = x; let p = &mut s; let r = &**p; s = y; read(r); read(s); }
fn bad_stored_local(out: &mut &u8) { let x = 1; *out = &x; }
fn bad_dangles() { let r; { let x = 1; r = &x; } read(r); }
fn bad_next_turn(c: bool, k: &u8) { let mut r = k; while c { let x = 1; read(r); r = &x; } }

impl Pair {
    fn set(&mut self, a: u8) { self.a = a; }
    fn get(&self) -> u8 { self.a }
    fn copy_from(&mut self, a: &u8) { self.a = *a; }
}

fn two_phases(mut p: Pair) { p.set(p.get()); }
fn bad_activation(mut p: Pair) { p.copy_from(&p.b); }
fn bad_write_while_reserved(mut p: Pair) { p.set({ p.b = 1; 2 }); }

fn bad_immutable(p: Pair) { p.set(1); }
fn bad_behind_shared(p: &&mut Pair) { p.a = 1; }
fn bad_guard(mut o: Option<u8>) { match o { None => {} _ if { o = None; false } => {} _ => {} } }

// In these, a loan has to be followed path by path.

fn returned_on_one_path(p: &mut Pair, c: bool) -> &mut u8 {
    let a = &mut p.a;
    if c { return a; }
    p.a = 1;
    &mut p.b
}

fn bad_returned_on_both(p: &mut Pair, c: bool) -> &mut u8 {
    let a = &mut p.a;
    if c { p.a = 1; }
    a
}

fn reused<'a>(k: &'a u8) -> &'a u8 { let x = 1; let mut r = &x; read(r); r = k; r }
fn bad_through_alias(k: &u8) { let mut x = 1; let mut s = k; let p = &mut s; *p = &x; x = 2; read(s); }

fn read(_: &u8) {}

fn truth() -> bool { true }
fn same(o: &Option<u8>) -> &Option<u8> { o }
fn copied(o: &Option<u8>) -> Option<u8> { *o }
fn bad_guard_on_a_temporary() { match truth() { false => {} mut x if { x = false; false } => {} true => {} } }
fn match_in_a_guard(o: &Option<u8>) { match same(o) { Some(_) if match copied(o) { Some(_) => true, None => false } => {} _ => {} } }
fn bad_guard_that_leaves(mut o: Option<&u8>) -> u8 { match o { Some(r) if { o = None; return *r } => 1, _ => 2 } }
fn bad_guard_that_only_fails(mut c: bool) -> u8 { match c { false => 1, _ if { c = false; false } && return 0 => 2, true => 3 } }
fn guard_returns(o: Option<Box<u8>>, c: bool) -> u8 { match o { Some(_) if c || return 0 => 1, _ => 2 } }
fn bad_guard_moves_pointer<'a>(mut p: &'a u8, q: &'a u8) -> u8 { match *p { ref r if { p = q; true } => *r, _ => 2 } }
