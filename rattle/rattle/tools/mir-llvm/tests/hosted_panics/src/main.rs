use std::hint::black_box;
use std::io::Write;
use std::panic::{self, AssertUnwindSafe};
use std::sync::{Arc, Mutex};
use std::thread;

unsafe extern "C" {
    fn native_add(x: i32) -> i32;
    fn native_call(f: extern "C" fn(i32) -> i32, x: i32) -> i32;
    fn native_sort(p: *mut i32, n: usize);
}

struct Loud(&'static str);
impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {} (panicking {})", self.0, thread::panicking());
    }
}

/// Danger's `core` panics with a `String` where Rust's has a `&'static str`.
fn text(e: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = e.downcast_ref::<&str>() {
        format!("str {s}")
    } else if let Some(s) = e.downcast_ref::<String>() {
        let is_fixed = s.starts_with("called `Option::unwrap()`") || s.starts_with("attempt to ");
        let kind = if is_fixed { "str" } else { "String" };
        format!("{kind} {s}")
    } else {
        "other".into()
    }
}

fn show<T: std::fmt::Debug>(name: &str, r: thread::Result<T>) {
    match r {
        Ok(v) => println!("{name}: ok {v:?}"),
        Err(e) => println!("{name}: caught {}", text(&*e)),
    }
}

fn catch<T: std::fmt::Debug>(name: &str, f: impl FnOnce() -> T) {
    show(name, panic::catch_unwind(AssertUnwindSafe(f)));
}

extern "C" fn calls_panic(x: i32) -> i32 {
    let _loud = Loud("in extern C");
    if x > 0 { panic!("in a callback {x}") }
    x
}

struct PanicsInDrop;
impl Drop for PanicsInDrop {
    fn drop(&mut self) {
        panic!("second panic");
    }
}

fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap()
}

fn bad(n: usize) -> u32 {
    let v = vec![1u32, 2, 3];
    v[black_box(n)]
}

fn run(case: &str) {
    match case {
        "ok" => {
            let mut v = [3, 1, 2];
            unsafe { native_sort(v.as_mut_ptr(), v.len()) };
            println!("{:?} {}", v, unsafe { native_add(4) });
        }
        "panic" => panic!("plain {}", black_box(7)),
        "literal" => panic!("literal"),
        "unwrap" => {
            black_box(None::<u32>).unwrap();
        }
        "expect" => {
            black_box(None::<u32>).expect("wanted a number");
        }
        "result" => {
            black_box(Err::<u32, String>("broken".into())).unwrap();
        }
        "index" => println!("{}", bad(9)),
        "slice" => println!("{:?}", &black_box(&[1u8, 2, 3][..])[black_box(2)..black_box(9)]),
        "utf8" => println!("{}", &black_box("héllo")[..black_box(2)]),
        "divide" => println!("{}", 10 / black_box(0)),
        "add" => println!("{}", black_box(250u8) + black_box(10)),
        "assert" => assert_eq!(black_box(1), 2, "numbers"),
        "refcell" => {
            let c = std::cell::RefCell::new(1);
            let _a = c.borrow_mut();
            let _b = c.borrow_mut();
        }
        "stdout" => {
            for i in 0..100000 {
                println!("line {i}");
            }
        }
        "exit" => std::process::exit(3),
        "abort" => std::process::abort(),
        "catch" => {
            catch("panic", || -> u32 { panic!("caught {}", black_box(1)) });
            catch("literal", || -> u32 { panic!("caught") });
            catch("ok", || 5);
            catch("native", || unsafe { native_add(1) });
            println!("after");
        }
        "core" => {
            catch("unwrap", || black_box(None::<u32>).unwrap());
            catch("expect", || black_box(None::<u32>).expect("wanted"));
            catch("result", || black_box(Err::<u32, u8>(4)).unwrap());
            catch("index", || bad(black_box(9)));
            catch("slice", || black_box(&[1u8, 2, 3][..])[black_box(2)..black_box(9)].len());
            catch("divide", || 10 / black_box(0));
            catch("add", || black_box(250u8) + black_box(10));
            catch("utf8", || black_box("héllo")[..black_box(2)].len());
            catch("any", || -> u32 { panic::panic_any(5u32) });
        }
        "drop" => {
            catch("drops", || {
                let _a = Loud("a");
                let v = vec![Loud("b"), Loud("c")];
                let b = Box::new(Loud("d"));
                if black_box(true) { panic!("with drops") }
                drop(v);
                drop(b);
            });
        }
        "join" => {
            let h = thread::spawn(|| -> u32 { let _l = Loud("thread"); panic!("in a thread") });
            show("join", h.join());
            let h = thread::Builder::new().name("named".into()).spawn(|| -> u32 { panic!("in a named thread") }).unwrap();
            show("join", h.join());
            show("join", thread::spawn(|| 4).join());
            let r = panic::catch_unwind(|| thread::scope(|s| { s.spawn(|| panic!("scoped")); }));
            show("scope", r);
        }
        "poison" => {
            let m = Arc::new(Mutex::new(1));
            let n = m.clone();
            let _ = thread::spawn(move || { let _g = n.lock().unwrap(); panic!("holding") }).join();
            println!("poisoned {}", m.is_poisoned());
            println!("value {}", *m.lock().unwrap_or_else(|e| e.into_inner()));
        }
        "hook" => {
            let old = panic::take_hook();
            panic::set_hook(Box::new(move |info| {
                let at = info.location().unwrap();
                println!("hook {} {}:{}", text(info.payload()), at.file(), at.line());
                old(info);
            }));
            catch("hooked", || -> u32 { panic!("hook me {}", black_box(2)) });
            catch("hooked core", || black_box(None::<u32>).unwrap());
            catch("resumed", || -> u32 { panic::resume_unwind(Box::new("silent")) });
            let _ = panic::take_hook();
            panic!("no hook");
        }
        "nested" => {
            let _ = panic::catch_unwind(|| {
                let _p = PanicsInDrop;
                panic!("first panic");
            });
            println!("not reached");
        }
        "extern" => {
            println!("ok {}", unsafe { native_call(calls_panic, 0) });
            let r = panic::catch_unwind(|| unsafe { native_call(calls_panic, 1) });
            println!("not reached {}", r.is_err());
        }
        "sort" => {
            catch("sort", || {
                let mut v = vec![3, 1, 2, 9, 4];
                v.sort_by(|a, b| if *a == 9 || *b == 9 { panic!("no nines") } else { a.cmp(b) });
                v
            });
        }
        "map" => catch("map", || (0..5).map(|i| if i == 3 { panic!("at 3") } else { i }).collect::<Vec<i32>>()),
        "retain" => catch("retain", || { let mut v = vec![1, 2, 3]; v.retain(|x| if *x == 2 { panic!("at 2") } else { true }); v }),
        "entry" => catch("entry", || { let mut m = std::collections::HashMap::new(); m.entry(1).or_insert_with(|| -> i32 { panic!("entry") }); m }),
        "btree" => catch("btree", || { let mut m = std::collections::BTreeMap::new(); m.entry(1).or_insert_with(|| -> i32 { panic!("btree") }); m }),
        "for_each" => catch("for_each", || vec![1, 2].into_iter().for_each(|x| if x == 2 { panic!("each") })),
        "boxed" => catch("boxed", || { let f: Box<dyn Fn(i32) -> i32> = Box::new(|x| if x == 1 { panic!("boxed") } else { x }); f(1) }),
        "local" => {
            thread_local!(static T: std::cell::Cell<i32> = const { std::cell::Cell::new(1) });
            catch("local", || T.with(|t| -> i32 { t.set(2); panic!("local") }));
        }
        "once" => catch("once", || { static O: std::sync::OnceLock<i32> = std::sync::OnceLock::new(); *O.get_or_init(|| panic!("once")) }),
        "lazy" => {
            static LAZY: std::sync::LazyLock<u32> = std::sync::LazyLock::new(|| if black_box(true) { panic!("lazy") } else { 1 });
            catch("lazy", || *LAZY);
            panic::set_hook(Box::new(|_| {}));
            println!("again {}", panic::catch_unwind(|| *LAZY).is_err());
        }
        "waiting" => {
            let (cell, runs) = (std::sync::OnceLock::new(), std::sync::atomic::AtomicU32::new(0));
            let make = || {
                thread::sleep(std::time::Duration::from_millis(20));
                if runs.fetch_add(1, std::sync::atomic::Ordering::SeqCst) == 0 { panic!("the first") }
                7
            };
            let made = thread::scope(|s| {
                let all: Vec<_> = (0..4).map(|_| s.spawn(|| *cell.get_or_init(make))).collect();
                all.into_iter().filter_map(|it| it.join().ok()).sum::<u32>()
            });
            println!("{made} {:?}", cell.get());
        }
        "extend" => catch("extend", || { let mut v = vec![1]; v.extend((0..3).map(|i| if i == 2 { panic!("extend") } else { i })); v }),
        "fmt" => catch("fmt", || { struct B; impl std::fmt::Display for B { fn fmt(&self, _: &mut std::fmt::Formatter) -> std::fmt::Result { panic!("fmt") } } format!("{B}") }),
        "main_drop" => {
            let _l = Loud("main");
            panic!("out of main");
        }
        "task" => {
            let rt = runtime();
            rt.block_on(async {
                let h = tokio::spawn(async { let _l = Loud("task"); if black_box(true) { panic!("in a task") } 1 });
                let e = h.await.unwrap_err();
                println!("panic {} cancelled {}", e.is_panic(), e.is_cancelled());
                println!("{}", text(&*e.into_panic()));
                println!("still {}", tokio::spawn(async { 8 }).await.unwrap());
            });
        }
        "later" => {
            let rt = runtime();
            rt.block_on(async {
                let h = tokio::spawn(async {
                    let _l = Loud("later");
                    tokio::time::sleep(std::time::Duration::from_millis(2)).await;
                    let _m = Loud("later 2");
                    if black_box(true) { panic!("after an await") }
                    1
                });
                println!("{}", text(&*h.await.unwrap_err().into_panic()));
                println!("still {}", tokio::spawn(async { 8 }).await.unwrap());
            });
        }
        "blocking" => {
            let rt = runtime();
            rt.block_on(async {
                let e = tokio::task::spawn_blocking(|| -> u32 { let _l = Loud("blocking"); panic!("blocking work") }).await.unwrap_err();
                println!("panic {} {}", e.is_panic(), text(&*e.into_panic()));
                let e = tokio::task::spawn_blocking(|| bad(black_box(7))).await.unwrap_err();
                println!("panic {} {}", e.is_panic(), text(&*e.into_panic()));
                println!("still {}", tokio::task::spawn_blocking(|| 9).await.unwrap());
            });
        }
        "block_on" => {
            let rt = runtime();
            catch("block_on", || rt.block_on(async { tokio::task::yield_now().await; if black_box(true) { panic!("in block_on") } 1 }));
            println!("again {}", rt.block_on(async { 3 }));
        }
        "many" => {
            panic::set_hook(Box::new(|_| {}));
            let mut n = 0u64;
            for i in 0..200_000u64 {
                if panic::catch_unwind(|| if black_box(i) % 2 == 0 { panic!("n") }).is_err() { n += 1 }
            }
            let hs: Vec<_> = (0..8).map(|_| thread::spawn(|| (0..20_000).filter(|&i| panic::catch_unwind(|| if black_box(i) % 2 == 0 { panic!("n") }).is_err()).count())).collect();
            println!("{n} {}", hs.into_iter().map(|h| h.join().unwrap()).sum::<usize>());
        }
        other => println!("no case {other}"),
    }
}

fn main() {
    let case = std::env::args().nth(1).unwrap_or_default();
    run(&case);
    println!("end");
    std::io::stdout().flush().unwrap();
}
