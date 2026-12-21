// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a closure captures, as the order of drops and the values that are left show.

pub const RULES: &str = "
part:
    $items*1 pub fn scenario(flag: bool) { $variables*1 $block*2 say($N); $look*2 }
run:
    scenario(true); scenario(false);
items:
    struct R { x: Loud, n: u8, y: (Loud, u8), z: Option<Loud> } fn record() -> R { R { x: loud(1), n: 1, y: (loud(2), 2), z: Some(loud(3)) } } $nothing*0 struct D(Loud, u8); impl Drop for D { fn drop(&mut self) { say(11) } } $nothing*0 enum One { Only(Loud, Loud, u8) } use One::Only; $nothing*0 fn once(f: impl FnOnce()) { f(); say(12) } fn twice(mut f: impl FnMut()) { f(); f(); say(13) } fn shared(f: &dyn Fn()) { f() }
variables:
    let mut i = 1u8; let mut l = loud(1); let mut r = $holder; let mut d = D(loud(4), 4); let mut e = Only(loud(5), loud(6), 5); let mut a = [loud(7), loud(8)]; let mut t = (loud(1), loud(2), 3u8);
holder: record() record() record() Box::new(record()) Guard(record()) leak(record()) &record()
    &mut record()
look: show(&$byte); show(&$byte); show(&$loud);
byte: i l.key r.n r.y.1 r.x.key d.1 t.2 t.0.key a[0].key
loud: l r.x r.y.0 d.0 t.0 t.1 a[1]
whole: $loud r *r r.y r.z d e a t

block:
    { let mut f = $closure; say($N); $using*1 }
    { let mut f = $closure; $look*1 $using*1 }
    $calling($closure);
    let _f = $closure;
closure:
    $capture|| { $use*2 }
    $capture|| { $use*3 }
capture: $nothing move move
calling: once twice
using: $nothing f(); f();f(); once(f); twice(f); shared(&f); f.clone()(); drop(f.clone());
    if flag { f(); }
    let g: Box<dyn FnOnce()> = Box::new(f); if flag { g(); } say($N);
use: show(&$loud); show_value($byte); show(&$byte); $byte+=1; drop($whole); $whole; $byte; &$whole; $loud=loud(9); r.z.take(); _=$whole; (t.1,$byte)=(loud(9),9); same(&$whole,&$whole);
    let $pattern = $whole;
    let $pattern = $whole;
    let _: Loud = $loud;
    let ($pattern, $pattern, $pattern) = t;
    let (.., $pattern) = $through t;
    let R { z: $pattern, x: $pattern, .. } = $record;
    let R { y: ($pattern, $pattern), .. } = $record;
    let Only($pattern, $pattern, $pattern) = $through e;
    let D(_, $pattern) = d;
    let [$pattern, $pattern] = $through a;
    let _v = R { x: loud(9), n: 9, ..$record };
    let _v = &raw const $loud;
    if let Some($pattern) = $through r.z { say($N) }
    if let (_, $pattern, 3) = t { say($N) }
    if let Only($pattern, _, 0..=5) = e { say($N) }
    if let Loud { key: 0..=255, .. } = $loud { say($N) }
    let R { z: Some(_), .. } = $record else { return };
    match $whole { $pattern => say($N) }
    match t { (_, $pattern, _) if flag => say($N), ($pattern, ..) => say($N) }
    if flag { $use }
    if false { $use }
    let _g = $capture|| { $use };
    ($capture|| { $use })();
    let _g = async $capture { $use };
record: r *r
through: $nothing $nothing &
pattern: _ _ _v$N _v$N
    ref _v$N
    ref mut _v$N
";
