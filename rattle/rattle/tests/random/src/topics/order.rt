// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! When things are evaluated and dropped around operator traits, indexing, `for`, `?` and formatting.
//!
//! Each rule for a kind of value takes its name from the variable that holds one.

pub const RULES: &str = "
part:
    $items*1 pub fn scenario(flag: bool) -> Result<Loud, Failure> { $variables*1 $statement*5 $look*3 $tail }
run:
    show(&scenario(true)); $nothing*0 show(&scenario(false));
items:
    pub struct Failure(Loud); impl Show for Failure { fn name() -> String { String::new() } } impl From<Loud> for Failure { fn from(cause: Loud) -> Failure { Failure(loud(cause.key)) } } $nothing*0 #[derive(Clone, Default)] struct R { x: Loud, y: Loud, z: Loud } $nothing*0 struct Here(usize); impl Drop for Here { fn drop(&mut self) { show(&(self.0 == self as *mut Here as usize)) } } $nothing*0 $dropper*1
dropper:
    struct D(Loud, Option<Loud>); impl Drop for D { fn drop(&mut self) { $in_drop*2 } }
    enum E { C, D(Loud, Option<Loud>) } use E::D; impl Drop for E { fn drop(&mut self) { if let D(x, y) = self { *x = y.take().unwrap_or_default(); } } }
in_drop: self.1.take(); self.0=loud(1); self.1=Some(loud(2)); show(&self.0);
    let _v = loud(3);
    if self.1.is_some() { return; }
    let D(x, _) = self; show(x);
    let this = self; this.1 = None;
    (|| self.0 = loud(4))();
    for _ in source(vec![loud(5), loud(6)]) { return; }
variables:
    let (mut i, mut j, mut spare) = (0u8, 1u8, 7u8); let mut k = 0usize; let mut p = leak(5u8); let mut l = loud(1); let mut s = String::new(); let mut n = $holder-byte; let mut h = $holder-fresh; let mut q = leak($holder-byte); let mut b = Box::new((loud(2), loud(3))); let mut c = (Box::new((Box::new((loud(4), loud(5))), Some(loud(6)))), loud(7));
byte: 1u8 2u8
fresh: loud(0) loud(1) loud(2)
holder: $favorite_holder-~
favorite_holder: vec![$~,$~] vec![$~,$~] [$~,$~] Table($~,$~) Guard([$~,$~]) Guard(vec![$~,$~]) Guard(Table($~,$~)) Box::new([$~,$~]) leak([$~,$~])
look: show(&(i,j,k)); show(&(n[0],n[1],*p)); show(&(&h[0],&h[1])); show(&l); show(&s); show(&(q[0],q[1],spare));
tail: Ok($l) Ok($l) $fallible.map_err(Failure::from) Ok($fallible?)

test: flag !flag flag !flag flag !flag note($N,flag) $l_place==$l_operand $l_operand<$l_operand &$l_operand!=&$l_operand $i<$i ($test)&&($test) ($test)||($test) ($i,$l)<($i,$l) [$l]==[$l] $s==$s
fallible:
    (if $test { Ok($l) } else { Err($l) })
effect: i^=1 j^=1 k^=1 k^=1 l=$l n[$k]^=1 *p^=1 p=leak(9) q=leak($holder-byte) n=$holder-byte s.push('e') say($N) $fallible?
    if $test { return Ok($l); }
    p = &mut spare
jump: break continue
k: k k 0 1 note($N,k) {$effect;$k} {$effect;k}
    $i as usize % 2
i: i i j 1 1 $i_place $i_place {$effect;$i} {$effect;$i} note($N,$i) ($i$arithmetic$i) ($i+&$i) (&{$i}+$i) $l_operand.key $i_place.max($i) $i_place.wrapping_add($i)
arithmetic: + ^ | *
i_place: i j (*p) (*p) n[$k] q[$k] l.key h[$k].key b.0.key (*Guard($i)) [$i,$i][$k] n[$k..][0]
    (*note($N, &mut i))
l: $fresh $fresh $fresh $fresh $fresh $fresh $fresh $fresh $fresh $fresh $fresh $fresh loud($i) $l_place.clone() ($l+$l) (&$l_operand+&$l_operand) (-$l) {$effect;$l} $fallible? $moved $l.max($l) R{y:$l,..$record}.x (*Box::new($l))
    (if $test { $l } else { $l })
    (match $l_operand { ref v if $test => v.clone(), _ => $l })
    (loop { let _v = $l; break $l; })
    ('b: { let _v = $l; if $test { break 'b $l; } $l })
moved: l b.0 b.1 $fresh $fresh $fresh $fresh $fresh $fresh
l_place: l h[$k] h[$k] b.0 (*Guard($l)) Table($l,$l)[$l] vec![$l,$l][$k] (**Guard(Box::new($l))) Table(Guard($l),Guard($l))[$k].0
l_operand: $l $l_place
record: R::default() R{z:$l,x:$l,y:$l} R{x:$l,..Default::default()}
s: s.clone() $i.to_string() ($s+&$s) {$effect;$s} format!(\"{}{}{i}\",{$i},$l_operand) format!(\"{1}{0}\",$l,{$i}) format!(\"{v}{:w`}\",$l,w={$k},v=$i)

statement: $assignment $assignment $assignment $binding $binding $looping $looping $matching $capturing $calling $unboxing $favorite_statement $favorite_statement $favorite_statement show(&($test)); show(&$s); $l;
favorite_statement: $assignment $binding $looping $matching $capturing $calling $unboxing $unboxing
assignment:
    $i_place $arithmetic= $i;
    $i_place $arithmetic= &$i;
    $i_place = $i;
    $l_place += $l;
    $l_place = $l;
    s += &$s;
    ($l_place, $i_place) = ($l, $i);
    ($i_place, ($i_place, $l_place)) = ($i, ($i, $l));
    ($l_place, _, ..) = ($l, $l, $l);
    [$i_place, $i_place] = [$i, $i];
    R { y: $l_place, x: _, .. } = $record;
    _ = $l_operand;
    std::mem::swap(&mut $l_place, &mut $l_operand);
    h.swap($k, $k);
    q.swap($k, $k);
    n.push($i);
    *b = ($l, $l);
binding:
    let _v = &$l_operand;
    let _v = &mut $l_operand;
    let _v = &$l_operand.key;
    let _v = &vec![$l, $l][$k..];
    let _v = &[$l, $l][$k..];
    let _v: &[Loud] = &$holder-l;
    let _v: &Loud = &Guard(Guard($l));
    let _v = &$l..&$l;
    let _v = $l..=$l;
    let _v = &$l + &$l;
    let _v = vec![$l; $k];
    let _v = D($l, Some($l));
    let _ = $l_operand;
    let _: Loud = $l_operand;
    let ($pattern, _) = *b;
    let r = $record; let _v = R { y: $l, ..r };
    let _v = R { z: $l, ..*Box::new($record) };
    let mut v = $place_holder; v.0.0 = &raw const v.0 as usize;
    let mut v = $listed; v[0].0.0 = &raw const v[0].0 as usize;
    let _v = Box::new(($l, $l)).1;
    let _v: Box<dyn FnOnce() -> Loud> = { let v = $l; Box::new(move || v) };
place_holder: $located $located Box::new($located)
located: Guard(Here(0)) (Here(0),) Table(Here(0),Here(0))
listed: [$located] vec![$located] Guard([$located])
capturing:
    let mut v = $capture|| { $statement*1 Ok::<_, Failure>($l) }; say($N); if flag { show(&v()); }
unboxing:
    let _v = $boxed_part;
    $boxed_part = $l;
    let ($pattern, $pattern) = *$inner_box;
    $inner_box = Box::new(($l, $l));
    *$inner_box = ($l, $l);
    drop($inner_box);
    show(&$boxed_part);
    if let (_, Some($pattern)) = *c.0 { $unboxing }
    match *c.0 { (_v, None) => say($N), (_, Some($pattern)) if $test => say($N), _ => {} }
    if $test { $unboxing } else { $unboxing }
    if $test { $unboxing }
    for _ in 0..2 { $unboxing $unboxing }
    let _v = $capture|| { $unboxing Ok::<_, Failure>($l) };
    match (i, j) { (v, _) | (_, v) if let Some(_w) = (v > 0).then_some($l) => say($N), _ => {} }
inner_box: b c.0.0
boxed_part: b.0 b.1 c.0.0.0 c.0.0.1 c.1
calling:
    show(&$called);
    let _v = $called;
    let _v = &$called;
    let _v = ($called, $l);
    $l_place = $called?;
    match $called { _ => say($N) }
called:
    ($capture|| $closure_body)()
    ($capture|_v: Loud| $closure_body)($l)
    ($capture|_: Loud, _: u8| $closure_body)($l, $i)
    ($capture|_v: &Loud| $closure_body)(&$l_operand)
    ({ let l = $l; move |_v: u8| $closure_body })($i)
closure_body:
    { $effect; Ok::<_, Failure>($l) }
    { $assignment Ok::<_, Failure>($l) }
    { $effect; Ok::<_, Failure>($moved) }
    { l.key ^= 1; $called }
capture: $nothing move
looping:
    for $pattern in $iterable { $statement*2 }
    for $pattern in $iterable { say($N); if $test { $jump; } $statement*1 }
    'o: for $pattern in $iterable { for $pattern in $iterable { if $test { $jump 'o; } } }
    for v in $i$dots$i { show(&v); $effect; }
    let mut v = source(vec![$l, $l]); while let Some($pattern) = Guard(&mut v).next() { $statement*1 }
dots: .. ..=
iterable: [$l,$l] vec![$l,$l] source(vec![$l,$l]) &[$l,$l] Guard(vec![$l,$l]).iter() Some($l) source(vec![$l_operand.clone()]) h.iter() (0..2).map(loud)
pattern: _ _v _v Loud{key:_,..}
    ref _v
matching:
    match [$l, $l, $l] { $array_pattern => { $statement*1 } }
    match &vec![$l, $l, $l][$k..] { $array_pattern if $test => say($N), [_, v @ ..] => show(&v), _ => {} }
    let $array_pattern = [$l, $l, $l];
    let v = [$l, $l, $l]; if $test { let $array_pattern = v; say($N); }
    if let Some($pattern) = $optional { $statement*1 } else { $statement*1 }
    if let Some($pattern) = $optional && $test && let Some(_w) = $optional { say($N); } else { say($N); }
    let Some($pattern) = $optional else { return Ok($l) };
    match $l_operand { $pattern => say($N) }
    match *b { (_, $pattern) => say($N) }
    let Loud { key: 0..=2, .. } = $l_operand else { return Ok($l) };
    match *Box::new(($l, $l)) { ($pattern, _) => say($N) }
    match $s.as_str() { \"1\" | \"\" if $test => say($N), v => show(&v) }
    match $l_operand.key { 0 | 1 if $test => say($N), 1..=9 => say($N), _ => {} }
    match $i_place { v if { $effect; v > 0 } => show(&v), v => show(&v) }
array_pattern: [_v,..] [..,_v] [_,_v,_] [_w,_,_v] [..]
    [_, _v @ ..]
    [_v @ .., _w]
optional: Some($l) ($test).then_some($l) $fallible.ok() Guard(Some($l)).take()
";
