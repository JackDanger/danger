// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The door as a caller meets it: frames written by hand (docs/kernel/wire.md), and what is answered.

use antt_judge::{Door, Kernel};

enum T {
    Var(u64),
    Type(u64),
    Def(u64),
    Data(u64),
    Con(u64, u64, Vec<T>),
    Elim(u64),
    Record(u64),
    /// a numeral below 256
    Lit(u8),
    /// the field of the one name
    Proj(Box<T>),
    /// the record type with no fields
    Unit,
    Top,
    Symbol(u64),
    Star,
    /// `[φ]`, `λ[φ]. t` and `A [φ ↦ u]`
    Proof(Box<T>),
    Under(Box<T>, Box<T>),
    Sub(Box<[T; 3]>),
    Pi(Box<T>, Box<T>),
    Lam(Box<T>),
    App(Box<T>, Box<T>),
    /// the type of a definition, past so many binders
    Stated(u64, u64),
}
use T::*;

fn pi(a: T, b: T) -> T {
    Pi(a.into(), b.into())
}

fn lam(b: T) -> T {
    Lam(b.into())
}

fn app(f: T, args: impl IntoIterator<Item = T>) -> T {
    args.into_iter().fold(f, |f, a| App(f.into(), a.into()))
}

fn put(out: &mut Vec<u8>, numbers: &[u64]) {
    for mut n in numbers.iter().copied() {
        while n >= 128 {
            out.push(n as u8 | 128);
            n >>= 7;
        }
        out.push(n as u8);
    }
}

#[derive(Debug, PartialEq)]
enum Answer {
    Yes,
    Differ,
    No(String),
    Limit(u8),
    NoFrame,
}

const STACK: u8 = 1;
const STEPS: u8 = 2;
const BODY: u8 = 4;
const NAT: u64 = 7;

/// A door, with what it has been told: one name, and the levels below `levels`.
struct Caller {
    door: Door,
    named: bool,
    levels: u64,
    steps: u64,
    /// bytes of stack
    room: usize,
    /// of the last yes or difference: table × 4 + kind, and id
    reads: Vec<(u8, u8)>,
}

impl Caller {
    fn at(kernel: &Kernel) -> Caller {
        let door = kernel.connect();
        Caller {
            door,
            named: false,
            levels: 0,
            steps: u64::MAX,
            room: 1 << 20,
            reads: Vec::new(),
        }
    }

    fn name(&mut self, out: &mut Vec<u8>) {
        out.extend(if self.named { &b"\0"[..] } else { b"\0\x01x" });
        self.named = true;
    }

    fn level(&mut self, out: &mut Vec<u8>, n: u64) {
        assert!(n <= self.levels, "the levels come in order");
        put(out, &[n]);
        if n == self.levels {
            put(out, &[n, 0]);
            self.levels += 1;
        }
    }

    /// Writes the term, and gives the number of its node.
    fn node(&mut self, out: &mut Vec<u8>, count: &mut u64, t: &T) -> u64 {
        let kids: Vec<&T> = match t {
            Con(_, _, fields) => fields.iter().collect(),
            Pi(a, b) | App(a, b) | Under(a, b) => vec![a, b],
            Lam(b) | Proof(b) | Proj(b) => vec![b],
            Sub(parts) => parts.iter().collect(),
            _ => vec![],
        };
        let kids = Vec::from_iter(kids.into_iter().map(|kid| self.node(out, count, kid)));
        match *t {
            Var(x) => put(out, &[0, x]),
            Def(d) => put(out, &[1, d, 0]),
            Data(d) => put(out, &[11, d, 0, 0]),
            Con(d, c, _) => put(out, &[12, d, c, kids.len() as u64]),
            App(..) => put(out, &[7]),
            Record(r) => put(out, &[15, r, 0]),
            Lit(n) => out.extend(
                [
                    &b"\x30\x03nat"[..],
                    &[u8::from(n > 0), n][..1 + usize::from(n > 0)],
                ]
                .concat(),
            ),
            Proj(_) => put(out, &[10]),
            Unit => put(out, &[8, 0]),
            Top => put(out, &[23]),
            Symbol(p) => put(out, &[49, p]),
            Star => put(out, &[26]),
            Proof(_) => put(out, &[25]),
            Under(..) => put(out, &[30]),
            Sub(_) => put(out, &[35]),
            Stated(d, past) => put(out, &[53, d, past]),
            Type(n) => {
                put(out, &[4]);
                self.level(out, n);
            }
            Elim(d) => {
                put(out, &[13, d, 0, 1]);
                self.level(out, 0);
            }
            Pi(..) | Lam(_) => {
                put(out, &[if kids.len() == 2 { 5 } else { 6 }]);
                self.name(out);
            }
        }
        put(out, &Vec::from_iter(kids.iter().map(|kid| *count - kid)));
        if let Proj(_) = t {
            self.name(out);
        }
        *count += 1;
        *count - 1
    }

    /// A part: `head`, the nodes of `terms`, `middle`, and the terms' numbers.
    fn part(&mut self, head: &[u64], terms: &[&T], middle: &[u64]) -> Answer {
        let (mut nodes, mut count, mut frame) = (Vec::new(), 0, Vec::new());
        let roots = Vec::from_iter(terms.iter().map(|t| self.node(&mut nodes, &mut count, t)));
        put(&mut frame, &[self.steps, 1 << 30]);
        put(&mut frame, head);
        put(&mut frame, &[count]);
        frame.extend(nodes);
        put(&mut frame, middle);
        put(&mut frame, &roots);
        self.send(&frame)
    }

    fn send(&mut self, frame: &[u8]) -> Answer {
        let mut answer = Vec::new();
        let floor = (&raw const answer) as usize - self.room;
        if !self.door.exchange(frame, floor, &mut answer) {
            return Answer::NoFrame;
        }
        // (past the class and the cost's four numbers; the ids are small)
        let mut ends = (1..answer.len()).filter(|&k| answer[k] < 128);
        let reads = &answer[ends.nth(3).map_or(answer.len(), |k| k + 1)..];
        self.reads = reads
            .as_chunks()
            .0
            .iter()
            .map(|&[what, id]| (what, id))
            .collect();
        match answer[..] {
            [0, ..] => Answer::Yes,
            [1, ..] => Answer::Differ,
            [2, n, ref rest @ ..] => Answer::No(String::from_utf8_lossy(&rest[..n.into()]).into()),
            [3, limit, ..] => Answer::Limit(limit),
            _ => panic!("no answer: {answer:?}"),
        }
    }

    fn define(&mut self, id: u64, ty: &T, body: &T) -> Answer {
        self.part(&[1, id], &[ty, body], &[0, id, 0])
    }

    fn promise(&mut self, id: u64, ty: &T) -> Answer {
        self.part(&[1, id], &[ty], &[0, id, 4])
    }

    fn add(&mut self, [tag, id, kind]: [u64; 3], ty: T) -> Answer {
        self.part(&[tag, id], &[&ty], &[0, id, kind])
    }

    fn give(&mut self, id: u64, body: &T) -> Answer {
        self.part(&[4, id], &[body], &[])
    }

    fn equal(&mut self, a: &T, b: &T) -> Answer {
        self.part(&[5], &[a, b, &Data(NAT)], &[0, 0, 2])
    }

    /// data ℕ where zero : ℕ; suc : ℕ → ℕ
    fn naturals(&mut self) -> Answer {
        let one_sort = [0, 0, 0, 0, 1, 0];
        let zero = [0, 0, 0, 0, 0];
        let suc = [1, 1, 1, b'n'.into(), 0, 0, 0, 0, 0, 0, 0];
        self.part(&[2, NAT], &[], &[&one_sort[..], &[2], &zero, &suc].concat())
    }
}

fn nat(n: usize) -> T {
    (0..n).fold(Con(NAT, 0, vec![]), |t, _| Con(NAT, 1, vec![t]))
}

/// λ n. elim ℕ (λ _. ℕ) zero (λ _ h. suc (suc h)) n
fn double() -> T {
    let step = lam(lam(Con(NAT, 1, vec![Con(NAT, 1, vec![Var(0)])])));
    lam(app(Elim(NAT), [lam(Data(NAT)), nat(0), step, Var(0)]))
}

fn with_naturals() -> (Kernel, Caller) {
    let kernel = Kernel::open();
    let mut caller = Caller::at(&kernel);
    assert_eq!(caller.naturals(), Answer::Yes);
    (kernel, caller)
}

#[test]
fn a_definition_is_admitted_at_its_type_alone() {
    let (_kernel, mut caller) = with_naturals();
    let identity = pi(Type(0), pi(Var(0), Var(1)));
    assert_eq!(caller.define(3, &identity, &lam(lam(Var(0)))), Answer::Yes);
    let refused = caller.define(4, &identity, &lam(lam(Var(1))));
    assert_eq!(refused, Answer::No("TypeMismatch".into()));
    assert_eq!(
        caller.define(5, &Type(0), &Type(0)),
        Answer::No("TypeMismatch".into())
    );
}

#[test]
#[cfg(target_os = "linux")]
fn a_frame_with_no_limits_does_not_take_the_largest_heap() {
    let open = |_| {
        let (kernel, mut frame) = (Kernel::open(), Vec::new());
        // an axiom of type `Type 0`
        put(
            &mut frame,
            &[u64::MAX, u64::MAX, 1, 9, 1, 4, 0, 0, 0, 0, 0, 1, 0],
        );
        assert_eq!(Caller::at(&kernel).send(&frame), Answer::Yes);
        kernel
    };
    let _all = Vec::from_iter((0..40).map(open));
    let pages = std::fs::read_to_string("/proc/self/statm").expect("it is there");
    let pages = pages
        .split(' ')
        .next()
        .and_then(|it| it.parse::<u64>().ok());
    assert!(pages.expect("a number") < 1 << 31);
}

#[test]
fn a_judgment_computes() {
    let (_kernel, mut caller) = with_naturals();
    assert_eq!(
        caller.define(3, &pi(Data(NAT), Data(NAT)), &double()),
        Answer::Yes
    );
    assert_eq!(caller.equal(&app(Def(3), [nat(2)]), &nat(4)), Answer::Yes);
    assert_eq!(
        caller.equal(&app(Def(3), [nat(2)]), &nat(5)),
        Answer::Differ
    );
}

#[test]
fn what_one_door_admits_another_sees_and_a_refused_item_does_not_stand() {
    let (kernel, mut caller) = with_naturals();
    assert_eq!(caller.define(3, &Data(NAT), &nat(1)), Answer::Yes);
    assert_ne!(caller.define(4, &Data(NAT), &Type(0)), Answer::Yes);
    let mut other = Caller::at(&kernel);
    drop(kernel);
    let ask = move || [other.equal(&Def(3), &nat(1)), other.equal(&Def(4), &nat(1))];
    let answers = std::thread::spawn(ask)
        .join()
        .expect("a door never unwinds");
    assert_eq!(answers, [Answer::Yes, Answer::NoFrame]);
}

#[test]
fn a_body_that_comes_later_is_waited_for_and_closes_no_circle() {
    let (_kernel, mut caller) = with_naturals();
    assert_eq!(caller.promise(3, &Data(NAT)), Answer::Yes);
    assert_eq!(caller.define(4, &Data(NAT), &Def(3)), Answer::Yes);
    assert_eq!(caller.equal(&Def(4), &nat(1)), Answer::Limit(BODY));
    assert!(matches!(caller.give(3, &Def(4)), Answer::No(_)));
    assert_eq!(caller.give(3, &nat(1)), Answer::Yes);
    assert_eq!(caller.equal(&Def(4), &nat(1)), Answer::Yes);
}

/// `f` is sealed over `holder *`, whose body never comes, and `g` is `f`. (The plain way unfolds what it meets.)
#[test]
#[cfg_attr(
    antt_plain_way,
    ignore = "the plain way unfolds what this asks to be left"
)]
fn an_open_seal_is_its_term_though_the_holder_has_no_body() {
    const P: u64 = 1;
    let [double, holder, f, g]: [fn() -> T; 4] =
        [|| Def(2), || app(Def(3), [Star]), || Def(4), || Def(5)];
    let function = || pi(Data(NAT), Data(NAT));
    let opened = || pi(Proof(Symbol(P).into()), function());
    let under = |t: T| Under(Symbol(P).into(), t.into());
    for rank in [3, 4] {
        let (_kernel, mut caller) = with_naturals();
        let sealed = Sub([function(), Symbol(P), holder()].into());
        let added = [
            caller.part(&[1, P], &[&Top], &[0, 0, 3]),
            caller.define(2, &function(), &self::double()),
            caller.part(&[1, 3], &[&opened()], &[0, rank, 4]),
            caller.part(&[1, 4], &[&sealed], &[0, 7 - rank, 2]),
            caller.define(5, &function(), &f()),
        ];
        assert!(added.iter().all(|it| *it == Answer::Yes), "{added:?}");
        let mut equal = |a, b| caller.part(&[5], &[&under(a), &under(b), &opened()], &[0, 0, 2]);
        let at = |h: T| lam(app(h, [Var(0)]));
        let twice = |h: T| lam(app(double(), [app(h, [Var(0)])]));
        let closed = |h: T| lam(app(double(), [app(h, [nat(2)])]));
        for (a, b) in [(f, holder), (g, f), (g, holder)] {
            for side in [&(|h| h) as &dyn Fn(T) -> T, &at, &twice, &closed] {
                assert_eq!(equal(side(a()), side(b())), Answer::Yes);
                assert_eq!(equal(side(b()), side(a())), Answer::Yes);
            }
            assert_eq!(equal(at(a()), b()), Answer::Yes);
        }
        assert_eq!(equal(f(), double()), Answer::Limit(BODY));
    }
}

#[test]
fn a_term_is_checked_against_the_type_of_a_definition_and_does_not_stay() {
    let (_kernel, mut caller) = with_naturals();
    let endo = pi(Data(NAT), Data(NAT));
    assert_eq!(caller.part(&[1, 3], &[&endo], &[0, 3, 5]), Answer::Yes);
    assert_eq!(caller.part(&[9, 3], &[&double()], &[]), Answer::Yes);
    caller.read(&[(DATA + TYPE_OF, NAT as u8)]);
    assert!(!caller.reads.contains(&(TYPE_OF, 3)));
    assert_eq!(caller.define(5, &endo, &Def(3)), Answer::Yes);
    for wrong in [nat(1), lam(lam(Var(0))), lam(Data(NAT)), Def(3), Def(5)] {
        assert!(matches!(
            caller.part(&[9, 3], &[&wrong], &[]),
            Answer::No(_)
        ));
    }
    let six = app(Def(3), [nat(3)]);
    assert_eq!(caller.equal(&six, &nat(6)), Answer::Limit(BODY));
    assert_eq!(caller.part(&[17, 4], &[&endo], &[0, 4, 5]), Answer::Yes);
    assert_eq!(caller.part(&[9, 4], &[&double()], &[]), Answer::NoFrame);
}

/// `5 ℕ` is a type by the body of 2, and `6 ℕ` only where 3 opens.
#[test]
fn the_statement_of_a_seal_is_a_type_where_nothing_is_assumed() {
    const P: u64 = 1;
    let of = |universe: u64| app(Def(universe + 3), [Data(NAT)]);
    let opened = |a: T| pi(Proof(Symbol(P).into()), a);
    let mut said = Vec::new();
    for tag in [1, 17] {
        let (_kernel, mut caller) = with_naturals();
        let universe = Sub([Type(1), Symbol(P), Def(2)].into());
        let added = [
            caller.part(&[1, P], &[&Top], &[0, 0, 3]),
            caller.define(4, &Type(0), &Data(NAT)),
            caller.define(2, &Type(1), &Type(0)),
            caller.part(&[1, 3], &[&universe], &[0, 3, 2]),
            caller.part(&[1, 5], &[&pi(Def(2), Type(0))], &[0, 5, 1]),
            caller.part(&[1, 6], &[&pi(Def(3), Type(0))], &[0, 6, 1]),
            caller.part(&[tag, 8], &[&opened(of(2))], &[0, 8, 5]),
            caller.part(&[tag, 9], &[&opened(of(3))], &[0, 9, 5]),
        ];
        assert!(added.iter().all(|it| *it == Answer::Yes), "{added:?}");
        let mut seal = |id, a: T, face: T, u: T| {
            caller.part(&[1, id], &[&Sub([a, face, u].into())], &[0, id, 2])
        };
        let at_star = |held| app(Def(held), [Star]);
        for (a, face, u) in [
            (of(3), Symbol(P), at_star(9)),
            (of(3), Symbol(P), at_star(8)),
            (of(2), Top, at_star(8)),
            (of(2), Symbol(P), Def(8)),
            (Data(NAT), Symbol(P), at_star(8)),
        ] {
            assert!(matches!(seal(10, a, face, u), Answer::No(_)));
        }
        assert_eq!(seal(11, opened(of(3)), Top, Def(9)), Answer::Yes);
        assert_eq!(seal(10, of(2), Symbol(P), at_star(8)), Answer::Yes);
        caller.read(&[(BODY_OF, 2), (TYPE_OF, 8)]);
        caller.reads.sort();
        said.push(caller.reads);
    }
    assert_eq!(said[0], said[1]);
}

/// 3 is ℕ where 1 holds, so `4 zero` is a type there alone; the statement of 13 takes some hundreds of steps.
#[test]
fn a_statement_that_goes_by_name_is_refused_or_typed_again() {
    let (kernel, mut c) = with_naturals();
    let (n, u, no) = (|| Data(NAT), || Type(0), |it: &str| Answer::No(it.into()));
    let opened = |a: T| pi(Proof(Symbol(1).into()), a);
    let large = (0..7).fold(nat(4), |n, _| app(Def(5), [n]));
    let two_levels = [2, 1, 97, 1, 98, 10, 1];
    let added = [
        c.add([1, 1, 3], Top),
        c.add([1, 2, 3], Top),
        c.add([1, 3, 2], Sub([u(), Symbol(1), n()].into())),
        c.add([1, 4, 1], pi(Def(3), u())),
        c.define(5, &pi(n(), n()), &double()),
        c.add([1, 6, 1], pi(n(), u())),
        c.add([1, 8, 1], pi(app(Def(6), [nat(512)]), u())),
        c.add([1, 9, 1], pi(n(), app(Def(6), [Var(0)]))),
        c.part(&[1, 10], &[&opened(u())], &two_levels),
        c.add([1, 11, 1], opened(u())),
        c.add([1, 12, 5], opened(app(Def(4), [nat(0)]))),
        c.add(
            [1, 13, 5],
            opened(pi(app(Def(6), [large]), app(Def(8), [Var(0)]))),
        ),
    ];
    assert!(added.iter().all(|it| *it == Answer::Yes), "{added:?}");
    let seal = |held| Sub([Stated(held, 1), Symbol(1), app(Def(held), [Star])].into());
    assert_eq!(c.add([1, 20, 2], seal(12)), no("ExpectedDataType"));
    for (steps, said) in [(40, Answer::Limit(STEPS)), (u64::MAX, Answer::Yes)] {
        c.steps = steps;
        assert_eq!(c.add([1, 21, 2], seal(13)), said);
    }
    assert_eq!(c.add([1, 22, 1], Stated(10, 1)), no("LevelScope"));
    assert_eq!(
        c.part(&[1, 22], &[&Stated(10, 1)], &two_levels),
        Answer::Yes
    );
    for head in [[1, 23, 4], [1, 23, 5], [17, 23, 5]] {
        assert_eq!(c.add(head, opened(app(Def(11), [Var(0)]))), no("IllSorted"));
    }
    for t in [
        Stated(23, 0),
        Stated(9, 1),
        pi(n(), Stated(9, 1)),
        Stated(11, 2),
    ] {
        assert_eq!(Caller::at(&kernel).add([1, 24, 1], t), Answer::NoFrame);
    }
    let refused = Caller::at(&kernel).part(&[9, 23], &[&nat(0)], &[]);
    assert_eq!(refused, Answer::NoFrame);
    // one text of variables alone, `k (k … x)` with `x : 3`, under two pairs of hypotheses
    let face = |p| Box::new(if p == 0 { Top } else { Symbol(p) });
    let text = || (0..8).fold(Var(4), |t, _| app(Var(3), [t]));
    let under = |[p, q]: [u64; 2]| Under(face(p), Under(face(q), text().into()).into());
    let of = |[p, q]: [u64; 2]| pi(Proof(face(p)), pi(Proof(face(q)), n()));
    for (id, a, b) in [
        (30, [1, 0], [0, 1]),
        (31, [1, 0], [0, 0]),
        (32, [1, 2], [2, 2]),
    ] {
        let ty = pi(Def(3), pi(pi(n(), n()), pi(pi(of(a), pi(of(b), n())), n())));
        let said = c.define(id, &ty, &lam(lam(lam(app(Var(0), [under(a), under(b)])))));
        assert_eq!(said == Answer::Yes, b.contains(&1), "{id}");
    }
}

/// The body of 4 names 3, which is given 4 while 4 gets that body.
#[test]
fn of_two_gifts_after_part_9_one_is_refused() {
    for _ in 0..200 {
        let (kernel, mut c) = with_naturals();
        let added = [c.promise(3, &Data(NAT)), c.add([1, 4, 5], Data(NAT))];
        assert_eq!(added, [Answer::Yes, c.part(&[9, 4], &[&Def(3)], &[])]);
        let give = |to, body| Caller::at(&kernel).part(&[20, to], &[&Def(body)], &[]);
        let said = std::thread::scope(|s| {
            [(3, 4), (4, 3)]
                .map(|it| s.spawn(move || give(it.0, it.1)))
                .map(|it| it.join())
        });
        assert_eq!(
            said.iter()
                .flatten()
                .filter(|it| **it == Answer::Yes)
                .count(),
            1
        );
    }
}

#[test]
fn a_circle_through_later_items_is_refused() {
    let (_kernel, mut caller) = with_naturals();
    for id in [3, 4, 5] {
        assert_eq!(caller.promise(id, &Data(NAT)), Answer::Yes);
    }
    assert_eq!(caller.define(6, &Data(NAT), &Def(5)), Answer::Yes);
    assert_eq!(caller.give(3, &Def(6)), Answer::Yes);
    assert_eq!(caller.give(4, &Def(3)), Answer::Yes);
    assert!(matches!(caller.give(5, &Def(4)), Answer::No(_)));
    assert!(matches!(caller.give(5, &Def(3)), Answer::No(_)));
    assert_eq!(caller.give(5, &nat(0)), Answer::Yes);
}

/// A body is judged, its definition is promised and used on trust, and the body is given on trust.
#[test]
fn a_gift_on_trust_closes_no_circle() {
    let (_kernel, mut caller) = with_naturals();
    let ty = Data(NAT);
    assert_eq!(caller.part(&[17, 3], &[&ty], &[0, 3, 4]), Answer::Yes);
    assert_eq!(
        caller.part(&[17, 4], &[&ty, &Def(3)], &[0, 4, 0]),
        Answer::Yes
    );
    for body in [Def(3), Def(4)] {
        assert_eq!(caller.part(&[5], &[&ty, &body], &[0, 0, 0]), Answer::Yes);
        assert!(matches!(
            caller.part(&[20, 3], &[&body], &[]),
            Answer::No(_)
        ));
    }
    assert_eq!(caller.part(&[20, 3], &[&nat(1)], &[]), Answer::Yes);
}

#[test]
fn no_refusal_rests_on_a_type_whose_body_has_not_come() {
    let kernel = Kernel::open();
    let mut caller = Caller::at(&kernel);
    assert_eq!(caller.promise(3, &Type(0)), Answer::Yes);
    let (from, to) = (app(Var(2), [Var(1)]), app(Var(3), [Var(1)]));
    let carry = pi(pi(Def(3), Type(0)), pi(Def(3), pi(Def(3), pi(from, to))));
    let same = lam(lam(lam(lam(Var(0)))));
    assert_eq!(caller.define(4, &carry, &same), Answer::Limit(BODY));
    assert_eq!(caller.give(3, &Unit), Answer::Yes);
    assert_eq!(caller.define(4, &carry, &same), Answer::Yes);
}

#[test]
fn a_limit_is_an_answer_and_the_door_goes_on() {
    let (_kernel, mut caller) = with_naturals();
    assert_eq!(
        caller.define(3, &pi(Data(NAT), Data(NAT)), &double()),
        Answer::Yes
    );
    let large = |last| (0..22).fold(nat(last), |t, _| app(Def(3), [t]));
    caller.steps = 1000;
    assert_eq!(caller.equal(&large(1), &large(2)), Answer::Limit(STEPS));
    caller.steps = u64::MAX;
    caller.room = 16 << 10;
    assert_eq!(
        caller.define(4, &Data(NAT), &nat(500)),
        Answer::Limit(STACK)
    );
    caller.room = 1 << 20;
    assert_eq!(caller.equal(&app(Def(3), [nat(1)]), &nat(2)), Answer::Yes);
}

#[test]
fn bytes_that_are_cut_short_are_no_frame() {
    let (kernel, _caller) = with_naturals();
    let limits = [255, 255, 1, 255, 255, 255, 1];
    let an_axiom = [1, 3, 1, 11, NAT as u8, 0, 0, 0, 3, 1, 0];
    let whole = [&limits[..], &an_axiom].concat();
    for end in (0..whole.len()).filter(|&end| end != limits.len()) {
        let answer = Caller::at(&kernel).send(&whole[..end]);
        assert_eq!(answer, Answer::NoFrame, "{end} bytes");
    }
    assert_eq!(Caller::at(&kernel).send(&whole), Answer::Yes);
}

#[test]
fn each_side_of_a_judgment_is_typed_first() {
    let (_kernel, mut caller) = with_naturals();
    let zero = lam(nat(0));
    assert_eq!(
        caller.define(3, &pi(Data(NAT), Data(NAT)), &zero),
        Answer::Yes
    );
    let family = pi(Data(NAT), Type(0));
    assert_eq!(caller.define(4, &family, &lam(Data(NAT))), Answer::Yes);
    let (term, ty) = (app(Def(3), [Type(0)]), app(Def(4), [Type(0)]));
    let no = Answer::No("TypeMismatch".into());
    assert_eq!(caller.equal(&term, &nat(0)), no);
    assert_eq!(caller.equal(&nat(0), &term), no);
    assert_eq!(caller.part(&[5], &[&ty, &Data(NAT)], &[0, 0, 1]), no);
    assert_eq!(caller.part(&[5], &[&Data(NAT), &ty], &[0, 0, 1]), no);
    assert_eq!(caller.part(&[5], &[&nat(0), &nat(0), &ty], &[0, 0, 2]), no);
    let ty = app(Def(4), [nat(1)]);
    assert_eq!(
        caller.part(&[5], &[&ty, &Data(NAT)], &[0, 0, 1]),
        Answer::Yes
    );
    assert_eq!(
        caller.part(&[5], &[&nat(0), &nat(0), &ty], &[0, 0, 2]),
        Answer::Yes
    );
}

#[test]
fn a_comparison_that_met_a_limit_leaves_nothing_behind() {
    let (_kernel, mut caller) = with_naturals();
    let endo = pi(Data(NAT), Data(NAT));
    assert_eq!(caller.define(3, &endo, &double()), Answer::Yes);
    assert_eq!(caller.define(4, &endo, &double()), Answer::Yes);
    // unit n : {}, and both u n = n
    let unit = lam(app(Def(9), [Var(0)]));
    assert_eq!(
        caller.part(&[1, 9], &[&pi(Data(NAT), Unit)], &[0, 9, 1]),
        Answer::Yes
    );
    assert_eq!(caller.define(5, &pi(Data(NAT), Unit), &unit), Answer::Yes);
    let both = pi(Unit, pi(Data(NAT), Data(NAT)));
    assert_eq!(caller.define(6, &both, &lam(lam(Var(0)))), Answer::Yes);
    let large = |d, last| (0..22).fold(nat(last), |t, _| app(Def(d), [t]));
    let side = |d, last| app(Def(6), [app(Def(5), [large(d, last)]), large(d, last)]);
    for steps in (1..400).chain([1000, 5000]) {
        caller.steps = steps;
        assert_eq!(caller.equal(&side(3, 1), &side(4, 2)), Answer::Limit(STEPS));
        caller.steps = u64::MAX;
        let small = |d, n| app(Def(6), [app(Def(5), [nat(n)]), app(Def(d), [nat(n)])]);
        assert_eq!(
            caller.equal(&small(3, 1), &small(4, 1)),
            Answer::Yes,
            "{steps}"
        );
        assert_eq!(
            caller.equal(&small(3, 1), &small(4, 2)),
            Answer::Differ,
            "{steps}"
        );
        assert_eq!(caller.equal(&small(3, 2), &nat(4)), Answer::Yes, "{steps}");
    }
}

const TYPE_OF: u8 = 0;
const BODY_OF: u8 = 1;
const ANSWER_OF: u8 = 2;
const RANK_OF: u8 = 3;
const DATA: u8 = 4;
const RECORD: u8 = 8;

impl Caller {
    fn read(&self, all: &[(u8, u8)]) {
        for it in all {
            assert!(
                self.reads.contains(it),
                "{it:?} is not among {:?}",
                self.reads
            );
        }
    }
}

#[test]
fn the_bodies_that_were_unfolded_are_read_and_no_others() {
    let (_kernel, mut caller) = with_naturals();
    let endo = pi(Data(NAT), Data(NAT));
    assert_eq!(caller.define(3, &endo, &double()), Answer::Yes);
    let twice = lam(app(Def(3), [app(Def(3), [Var(0)])]));
    assert_eq!(caller.define(4, &endo, &twice), Answer::Yes);
    caller.read(&[(TYPE_OF, 3), (DATA + TYPE_OF, NAT as u8)]);
    assert!(!caller.reads.contains(&(BODY_OF, 3)));
    let first = pi(Data(NAT), pi(Data(NAT), Data(NAT)));
    assert_eq!(caller.define(5, &first, &lam(lam(Var(1)))), Answer::Yes);
    assert_eq!(caller.define(6, &Data(NAT), &nat(1)), Answer::Yes);
    let both = app(Def(5), [app(Def(4), [nat(3)]), Def(6)]);
    assert_eq!(caller.equal(&both, &nat(12)), Answer::Yes);
    caller.read(&[(BODY_OF, 5), (BODY_OF, 4), (BODY_OF, 3), (TYPE_OF, 6)]);
    assert!(!caller.reads.contains(&(BODY_OF, 6)));
    // and nothing of it is owed to the frame before
    assert_eq!(caller.equal(&both, &nat(11)), Answer::Differ);
    caller.read(&[(BODY_OF, 5), (BODY_OF, 4), (BODY_OF, 3)]);
}

#[test]
fn a_seal_is_read_where_it_opens() {
    let (_kernel, mut caller) = with_naturals();
    assert_eq!(caller.part(&[1, 3], &[&Top], &[0, 3, 3]), Answer::Yes);
    assert_eq!(caller.define(4, &Data(NAT), &nat(1)), Answer::Yes);
    let sealed = Sub([Data(NAT), Symbol(3), Def(4)].into());
    assert_eq!(caller.part(&[1, 5], &[&sealed], &[0, 5, 2]), Answer::Yes);
    assert_eq!(caller.equal(&Def(5), &nat(1)), Answer::Differ);
    caller.read(&[(TYPE_OF, 5)]);
    assert!(!caller.reads.contains(&(BODY_OF, 4)));
    let under = |t| Under(Symbol(3).into(), Box::new(t));
    let partial = pi(Proof(Symbol(3).into()), Data(NAT));
    let sides = [&under(Def(5)), &under(nat(1)), &partial];
    assert_eq!(caller.part(&[5], &sides, &[0, 0, 2]), Answer::Yes);
    caller.read(&[(TYPE_OF, 3), (BODY_OF, 3), (TYPE_OF, 5), (BODY_OF, 4)]);
}

#[test]
fn ranks_declarations_and_native_answers_are_read() {
    let (_kernel, mut caller) = with_naturals();
    assert_eq!(caller.define(3, &Data(NAT), &nat(1)), Answer::Yes);
    assert_eq!(caller.define(4, &Data(NAT), &Def(3)), Answer::Yes);
    assert_eq!(caller.equal(&Def(4), &Def(3)), Answer::Yes);
    if !cfg!(antt_plain_way) {
        caller.read(&[(RANK_OF, 3), (RANK_OF, 4)]);
    }
    // record R where x : ℕ, and an axiom of it
    let record = [0, 0, 0, 0, 1, 1, b'x'.into()];
    assert_eq!(caller.part(&[3, 2], &[&Data(NAT)], &record), Answer::Yes);
    assert_eq!(caller.part(&[1, 5], &[&Record(2)], &[0, 5, 1]), Answer::Yes);
    assert_eq!(
        caller.define(6, &Data(NAT), &Proj(Def(5).into())),
        Answer::Yes
    );
    caller.read(&[(TYPE_OF, 5), (RECORD + TYPE_OF, 2)]);
    // the sum, bound to a definition whose body is not looked at
    let binary = pi(Data(NAT), pi(Data(NAT), Data(NAT)));
    let sum = lam(lam(app(
        Elim(NAT),
        [
            lam(Data(NAT)),
            Var(0),
            lam(lam(Con(NAT, 1, vec![Var(0)]))),
            Var(1),
        ],
    )));
    assert_eq!(caller.define(8, &binary, &sum), Answer::Yes);
    assert_eq!(
        caller.send(b"\x7f\xff\xff\xff\x01\x06\x03nat\x07\x07\x03nat\x00\x08"),
        Answer::Yes
    );
    assert_eq!(
        caller.equal(&app(Def(8), [Lit(2), Lit(3)]), &Lit(5)),
        Answer::Yes
    );
    caller.read(&[(ANSWER_OF, 8), (DATA + ANSWER_OF, NAT as u8)]);
}

/// How the arguments of an eliminator are cut goes by its declaration, also where nothing is computed.
#[test]
fn the_declaration_of_a_stuck_eliminator_is_read() {
    let (_kernel, mut caller) = with_naturals();
    assert_eq!(caller.define(3, &Type(0), &Unit), Answer::Yes);
    assert_eq!(caller.part(&[1, 4], &[&Data(NAT)], &[0, 4, 1]), Answer::Yes);
    let cases = [lam(Type(0)), Def(3), lam(lam(Var(0))), Def(4)];
    let stuck = app(Elim(NAT), cases);
    assert_eq!(
        caller.part(&[17, 5], &[&Type(0), &stuck], &[0, 5, 0]),
        Answer::Yes
    );
    assert_eq!(
        caller.part(&[5], &[&Def(5), &Def(3)], &[0, 0, 1]),
        Answer::Differ
    );
    caller.read(&[(BODY_OF, 5), (DATA + TYPE_OF, NAT as u8)]);
}

/// An attempt on the arguments is given up long before the recursion comes to its last case.
#[test]
fn the_last_case_of_a_recursion_that_is_cut_is_not_read() {
    let (_kernel, mut caller) = with_naturals();
    let endo = || pi(Data(NAT), Data(NAT));
    let binary = pi(Data(NAT), endo());
    assert_eq!(caller.define(8, &binary, &lam(lam(Var(0)))), Answer::Yes);
    let power = b"\x7f\xff\xff\xff\x01\x06\x03nat\x07\x07\x03nat\x06\x08";
    assert_eq!(caller.send(power), Answer::Yes);
    assert_eq!(caller.promise(3, &endo()), Answer::Yes);
    let next = Con(NAT, 1, vec![Var(0)]);
    let cases = [
        lam(endo()),
        lam(app(Def(3), [Var(0)])),
        lam(lam(lam(app(Var(1), [next])))),
    ];
    let looped = lam(lam(app(app(Elim(NAT), cases), [Var(1), Var(0)])));
    assert_eq!(caller.define(4, &binary, &looped), Answer::Yes);
    assert_eq!(caller.define(5, &endo(), &lam(Lit(1))), Answer::Yes);
    let long = app(Def(4), [app(Def(8), [Lit(2), Lit(40)]), Lit(0)]);
    let sides = [app(Def(5), [long]), app(Def(5), [Lit(0)])];
    assert_eq!(caller.equal(&sides[0], &sides[1]), Answer::Yes);
    assert!(!caller.reads.contains(&(BODY_OF, 3)));
}

fn tree(depth: u32) -> T {
    match depth {
        0 => nat(0),
        _ => app(tree(depth - 1), [tree(depth - 1)]),
    }
}

/// A long gift that is refused is read while another gift to that id comes and stands.
#[test]
fn two_gifts_to_one_id_leave_no_circle() {
    let long = tree(17);
    for round in 0..10 {
        let (kernel, mut caller) = with_naturals();
        for id in [3, 4] {
            assert_eq!(caller.promise(id, &Data(NAT)), Answer::Yes);
        }
        let (mut other, gate) = (Caller::at(&kernel), std::sync::Barrier::new(2));
        let (mut nodes, mut count, mut frame) = (Vec::new(), 0, Vec::new());
        let root = other.node(&mut nodes, &mut count, &long);
        put(&mut frame, &[u64::MAX, 1 << 30, 4, 4, count]);
        frame.extend(nodes);
        put(&mut frame, &[root]);
        std::thread::scope(|s| {
            s.spawn(|| {
                gate.wait();
                assert_ne!(other.send(&frame), Answer::Yes);
            });
            gate.wait();
            std::thread::sleep(std::time::Duration::from_micros(300 + 200 * round));
            assert_eq!(caller.give(4, &Def(3)), Answer::Yes);
        });
        assert_ne!(caller.give(3, &Def(4)), Answer::Yes);
    }
}

/// Each of them has a new name to be told.
#[test]
fn frames_that_get_no_stack_do_not_fill_the_store() {
    let kernel = Kernel::open();
    for k in 0..40_000 {
        let (name, mut answer) = (format!("x{k}"), Vec::new());
        let head = [100, 100, 5, 2, 4, 0, 0, 0, 8, 1, 0, name.len() as u8];
        let frame = [&head, name.as_bytes(), &[1, 0, 0, 1, 1, 1]].concat();
        let floor = (&raw const answer) as usize - (1 << 16);
        assert!(kernel.connect().exchange(&frame, floor, &mut answer));
        assert_eq!(answer[..2], [3, STACK]);
    }
}

#[test]
fn a_part_that_is_checked_or_judged_stands_alone() {
    // `Type 1` and `Type 0`: an axiom, checked or on trust, and a judgment
    let axiom = |tag: u8, id: u8| [tag, id, 1, 4, 0, 1, 0, 0, 0, 1, 0];
    let again = |tag: u8, id: u8| [tag, id, 1, 4, 0, 0, 0, 1, 0];
    let judged = [5, 1, 4, 0, 1, 0, 0, 0, 1, 0, 0];
    let kernel = Kernel::open();
    let frame = |parts: &[&[u8]]| [&[127, 127][..], &parts.concat()].concat();
    let ask = |parts: &[&[u8]]| Caller::at(&kernel).send(&frame(parts));
    assert_eq!(ask(&[&judged]), Answer::Yes);
    assert_eq!(ask(&[&axiom(17, 1), &again(17, 2)]), Answer::Yes);
    assert_eq!(ask(&[&judged, &again(17, 3)]), Answer::NoFrame);
    assert_eq!(ask(&[&axiom(1, 3), &again(17, 4)]), Answer::NoFrame);
    assert_eq!(ask(&[&axiom(17, 5), &again(1, 6)]), Answer::NoFrame);
    for id in [3, 4, 6] {
        assert_eq!(ask(&[&axiom(1, id)]), Answer::Yes);
    }
}

/// Nodes that may be shared, and their number.
struct Graph<'a>(&'a mut Caller, Vec<u8>, u64);

impl Graph<'_> {
    fn node(&mut self, head: &[u64], kids: &[u64]) -> u64 {
        put(&mut self.1, head);
        if let [5 | 6 | 27 | 28] = head {
            self.0.name(&mut self.1);
        }
        put(
            &mut self.1,
            &Vec::from_iter(kids.iter().map(|k| self.2 - k)),
        );
        self.2 += 1;
        self.2 - 1
    }

    fn app(&mut self, f: u64, args: impl Iterator<Item = u64>) -> u64 {
        args.fold(f, |f, x| self.node(&[7], &[f, x]))
    }

    fn lams(&mut self, n: u64, t: u64) -> u64 {
        (0..n).fold(t, |t, _| self.node(&[6], &[t]))
    }

    /// `t` under so many pairs of binders, of a term and of a dimension, which share it.
    fn pairs(&mut self, n: u64, head: u64, t: u64) -> u64 {
        (0..n).fold(t, |t, _| {
            let sides = [self.node(&[6], &[t]), self.node(&[28], &[t])];
            self.app(head, sides.into_iter())
        })
    }

    /// `[⊥] → s` and `λ[⊥]. t`, so that neither s nor t is typed.
    fn define(mut self, id: u64, bytes: u64, [s, t]: [u64; 2]) -> Answer {
        let bottom = self.node(&[24], &[]);
        let proof = self.node(&[25], &[bottom]);
        let roots = [self.node(&[5], &[proof, s]), self.node(&[30], &[bottom, t])];
        let mut frame = Vec::new();
        put(&mut frame, &[self.0.steps, bytes, 1, id, self.2]);
        frame.extend(self.1);
        put(&mut frame, &[0, id, 0]);
        put(&mut frame, &roots);
        self.0.send(&frame)
    }
}

fn with_two_axioms() -> (Kernel, Caller) {
    let (kernel, mut caller) = with_naturals();
    for id in [3, 4] {
        assert_eq!(caller.add([1, id, 1], Data(NAT)), Answer::Yes);
    }
    (kernel, caller)
}

#[test]
fn each_term_is_read_under_the_limits_of_the_frame() {
    let (_kernel, mut caller) = with_two_axioms();
    for (id, steps, bytes, pairs, due) in [
        (5, 1000, 1 << 30, [11, 11], Answer::Yes),
        (6, 1000, 1 << 30, [1, 12], Answer::Limit(STEPS)),
        (6, 1 << 26, 1 << 24, [1, 12], Answer::Limit(0)),
        (6, 1 << 26, 1 << 30, [1, 12], Answer::Yes),
    ] {
        caller.steps = steps;
        let mut g = Graph(&mut caller, Vec::new(), 0);
        let terms = [(3, pairs[0]), (4, pairs[1])].map(|(head, pairs)| {
            let head = g.node(&[1, head, 0], &[]);
            let vars = Vec::from_iter((0..pairs).map(|x| g.node(&[0, x], &[])));
            let long = g.app(head, vars.into_iter().cycle().take(10_000));
            g.pairs(pairs, head, long)
        });
        assert_eq!(g.define(id, bytes, terms), due);
    }
}

/// The variable is bound outside the pairs, or by the innermost pair.
#[test]
fn a_far_variable_is_held_to_its_own_class_alone() {
    let (_kernel, mut caller) = with_two_axioms();
    caller.steps = 1000;
    for (id, [inside, outside], var, due) in [
        (5, [0, 70], 109, Answer::Yes),
        (6, [70, 0], 70, Answer::No("IllSorted".into())),
    ] {
        let mut g = Graph(&mut caller, Vec::new(), 0);
        let (head, var) = (g.node(&[1, 3, 0], &[]), g.node(&[0, var], &[]));
        let applied = g.app(var, [head].into_iter());
        let shared = g.lams(inside, applied);
        let paired = g.pairs(40, head, shared);
        let whole = g.lams(outside, paired);
        assert_eq!(g.define(id, 1 << 30, [head, whole]), due);
    }
}

/// The line is met first as a plain application, where a dimension may be an argument and the 63rd variable is one.
#[test]
fn a_shared_line_is_walked_once_as_a_line() {
    let (_kernel, mut caller) = with_two_axioms();
    caller.steps = 1000;
    for (bare, due) in [(true, Answer::No("IllSorted".into())), (false, Answer::Yes)] {
        let mut g = Graph(&mut caller, Vec::new(), 0);
        let (head, dim) = (g.node(&[1, 3, 0], &[]), g.node(&[0, 0], &[]));
        let (family, end) = (g.node(&[11, NAT, 0, 0], &[]), g.node(&[17], &[]));
        let point = g.node(&[34, 2], &[head, dim]);
        let mut args = [if bare { dim } else { point }; 600];
        args[0] = g.node(&[0, 70], &[]);
        let mut plain = g.app(family, args.into_iter());
        for terms in [62, 7] {
            plain = g.node(&[28], &[plain]);
            plain = g.lams(terms, plain);
        }
        let line = g.node(&[50, 601], &[&[family][..], &args].concat());
        let line = g.node(&[27], &[line]);
        let mut terms = vec![head];
        (0..250).for_each(|k| terms.push(g.node(&[7], &[head, terms[k]])));
        let mut whole = g.app(head, [plain].into_iter());
        for (&a, &b) in terms.iter().flat_map(|a| terms.iter().map(move |b| (a, b))) {
            let moved = g.node(&[41, 5], &[end, end, line, a, b]);
            whole = g.app(whole, [moved].into_iter());
        }
        let whole = g.lams(70, whole);
        assert_eq!(g.define(5, 1 << 30, [head, whole]), due);
    }
}

#[test]
fn a_numeral_of_thirty_million_bytes_is_read() {
    let (_kernel, mut caller) = with_naturals();
    assert_eq!(
        caller.send(b"\x7f\xff\xff\xff\x01\x06\x03nat\x07"),
        Answer::Yes
    );
    for (bytes, due) in [(30_000_000, Answer::Yes), (34_000_000, Answer::Limit(5))] {
        let mut frame = Vec::new();
        put(&mut frame, &[1 << 30, 1 << 30, 5, 2, 11, NAT, 0, 0, 48, 3]);
        frame.extend(b"nat");
        put(&mut frame, &[bytes]);
        frame.resize(frame.len() + bytes as usize, 1);
        put(&mut frame, &[0, 0, 0, 0, 1]);
        assert_eq!(caller.send(&frame), due);
    }
}
