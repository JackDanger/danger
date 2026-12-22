// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an async function or block evaluates and drops, when it finishes and when it is canceled.
//!
//! A case runs its scenario several times, and drops it after one more poll each time.

pub const RULES: &str = "
part:
    $items*1 $callee*1 pub async fn scenario(flag: bool, $parameter, mut l: Loud) -> Result<Loud, Loud> { $variables*1 $statement*4 $tail }
run:
    for polls in [0, 1, 2, 3, 4, 5, 7, 40] { for flag in [true, false] { run_for(polls, scenario(flag, (loud(1), loud(2)), loud(3))); } }
items:
    use std::{future::Future, pin::Pin, task::{Context, Poll, Waker}}; $nothing*0 struct Pause(Option<Loud>, bool); fn pause(value: Loud) -> Pause { Pause(Some(value), false) } $nothing*0 impl Future for Pause { type Output = Loud; fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Loud> { if std::mem::replace(&mut self.1, true) { Poll::Ready(self.0.take().unwrap()) } else { Poll::Pending } } } $nothing*0 impl Drop for Pause { fn drop(&mut self) { say(11) } } $nothing*0 pub fn run_for<F: Future>(polls: u32, future: F) where F::Output: Show { let mut future = Box::pin(future); say(12); for _ in 0..polls { if let Poll::Ready(value) = future.as_mut().poll(&mut Context::from_waker(Waker::noop())) { show(&value); break; } } say(13); } $nothing*0 struct R { x: Loud, y: Loud, z: Loud } fn record() -> R { R { x: loud(1), y: loud(2), z: loud(3) } } $nothing*0 fn second<A, B>(_: A, b: B) -> B { b }
callee:
    async fn callee($parameter, mut l: Loud, flag: bool, $pattern: Loud) -> Result<Loud, Loud> { $variables*1 $statement*1 $tail }
    fn callee($parameter, mut l: Loud, flag: bool, $pattern: Loud) -> impl Future<Output = Result<Loud, Loud>> { $variables*1 async move { $statement*1 $tail } }
    fn callee($parameter, mut l: Loud, flag: bool, $pattern: Loud) -> Pin<Box<dyn Future<Output = Result<Loud, Loud>>>> { $variables*1 Box::pin(async move { $statement*1 $tail }) }
    async fn callee<A, B>(($pattern, $pattern): (A, A), l: B, flag: bool, _: impl Show) -> Result<B, B> { pause(loud(1)).await; if flag { Ok(l) } else { Err(l) } }
parameter:
    $pair_pattern: (Loud, Loud)
pair_pattern: _ _p (_a,_) (_,_b) (_a,_b) (_,_)
    (ref _a, _b)
    ref _p
variables:
    let mut t = (loud(4), loud(5)); let mut b = Box::new(loud(6)); let mut n = [1u8, 2]; let mut i = 0u8; let late: Loud;
tail: Ok($l) Ok($l) $fallible Ok($fallible?)

fresh: loud(0) loud(1) loud(2)
l: $fresh $fresh $fresh $fresh $awaited $awaited $awaited $awaited $awaited $moved $place.clone() ($l+$l) (&$operand+&$operand) second($l,$l) second(&$operand,$l) $fallible? ($l,$l).1 R{y:$l,x:$l,..record()}.x $l.max($l) loud($i)
    (if $test { $l } else { $l })
    (match $operand { ref v if $test => v.clone(), _ => $l })
    ({ let _v = $l; $l })
    ('b: { let _v = $l; if $test { break 'b $l; } $l })
awaited: pause($fresh).await pause($l).await pause($l).await pause($l).await Box::pin(pause($l)).await std::pin::pin!(pause($l)).await std::future::ready($l).await
    (&mut pause($l)).await
moved: l t.0 t.1 (*b) $fresh $fresh $fresh
place: l t.0 t.1 (*b) (*Guard($l)) Table($l,$l)[$l] [$l,$l][$k]
operand: $l $place
i: i 1 $operand.key ($i^$i) n[$k] {i^=1;$i}
k: 0 1
    $i as usize % 2
test: flag !flag flag !flag $operand==$operand $operand<$operand ($test)&&($test) ($test)||($test)
fallible:
    (if $test { Ok::<Loud, Loud>($l) } else { Err($l) })
    $future.await
    $future.await
future:
    callee((loud(1), loud(2)), loud(3), flag, loud(4))
    callee(($l, $l), $l, $test, $l)
    (async $capture { $simple Ok::<Loud, Loud>($l) })
    (async $capture { $simple Ok::<Loud, Loud>($l) })
    (async $capture |$pattern: Loud| { $simple Ok::<Loud, Loud>($l) })($l)
capture: $nothing $nothing move
optional: Some($l) ($test).then_some($l) $fallible.ok() Guard(Some($l)).take()
pattern: _ _v$N _v$N
    ref _v$N
jump: break continue
    return Ok($l)

simple: $l; show(&$operand); $place=$l; $place+=$l; n[$k]^=$i; i^=$i; late=$l; drop($moved); (t.1,l)=($l,$l);
    let $pattern = $l;
    let $pattern = $operand;
    let _v = &$operand;
    let _v = ($l, $l, $l);
    let _v = [$l, $l];
    let _v = vec![$l, $l];
    let _v = (&$l, $l);
    let _v = R { z: $l, x: $l, y: $l };
    let ($pattern, $pattern) = t;
    let ($pattern, $pattern) = ($l, $l);
    let _v = $future;
statement: $simple $simple $simple $simple $simple $simple $simple $simple show(&(i,n));
    if $test { $statement*2 } else { $statement*1 }
    { $statement*2 }
    let v = $future; $statement*1 show(&v.await);
    if let Some($pattern) = $optional { $statement*1 } else { $statement*1 }
    if let Some($pattern) = $optional && $test && let Some($pattern) = $optional { $statement*1 } else { $statement*1 }
    let Some($pattern) = $optional else { return Ok($l) };
    match $operand { $pattern => { $statement*1 } }
    match ($l, $optional) { ($pattern, Some($pattern)) if $test => { $statement*1 } ($pattern, _) => { $statement*1 } }
    for $pattern in $iterable { $statement*1 if $test { $jump; } $statement*1 }
    let mut v = source(vec![$l, $l]); while let Some($pattern) = Guard(&mut v).next() { $statement*1 if $test { $jump; } }
    let v; if $test { v = $l; } $statement*1
iterable: [$l,$l] &[$l,$l] source(vec![$l,$l]) Guard(vec![$l,$l]).iter()
";
