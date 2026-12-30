use super::*;
use crate::proofs::{FnProofFacts, IntRange, ParamFact};
use crate::target::Target;
use crate::tv::sym::{Param, Sig};

fn scalar_spec() -> Spec {
    Spec {
        id: 1,
        path: "sample::f".into(),
        sig: Sig {
            name: "f".into(),
            params: vec![Param::Int {
                bits: 32,
                signed: true,
            }],
            ret: 32,
            signed: true,
        },
        comparisons: vec![],
        facts: FnProofFacts::default(),
    }
}

fn ir(text: &str, spec: &Spec) -> Vec<Exit> {
    let body = format!("define i32 @f(i32 %x) {{\nentry:\n{text}\n}}");
    ir_tv::lift(&body, &spec.sig, &spec.sig.args(), Target::Aarch64, true).unwrap()
}

fn compare(spec: &Spec, left: &[Exit], right: &[Exit]) -> Result<(), String> {
    scalar(
        spec,
        &spec.domain(&spec.sig.args())?,
        left,
        right,
        "tamper",
        &mut Checker::default(),
    )
}

fn rejected(spec: &Spec, left: &[Exit], right: &[Exit]) {
    let error = compare(spec, left, right).unwrap_err();
    assert!(error.contains("translation counterexample"), "{error}");
}

#[test]
fn no_wrap_signedness_and_assumed_domains() {
    let mut spec = scalar_spec();
    let add = ir("%a = add i32 %x, 1\nret i32 %a", &spec);
    let signed = ir("%a = add nsw i32 %x, 1\nret i32 %a", &spec);
    let unsigned = ir("%a = add nuw i32 %x, 1\nret i32 %a", &spec);
    // The unbounded source is wrapping. Either extra promise is invalid.
    rejected(&spec, &add, &signed);
    rejected(&spec, &add, &unsigned);
    spec.facts.param_facts.push((
        0,
        ParamFact::Range(IntRange {
            lo: -8,
            hi_incl: 8,
            signed: true,
        }),
    ));
    compare(&spec, &add, &signed).unwrap();
    rejected(&spec, &signed, &unsigned); // -1 + 1 carries in unsigned arithmetic.
    spec.facts.param_facts.push((
        0,
        ParamFact::Range(IntRange {
            lo: 10,
            hi_incl: 12,
            signed: true,
        }),
    ));
    assert!(
        Checker::default()
            .feasible(&spec.domain(&spec.sig.args()).unwrap())
            .unwrap_err()
            .contains("inconsistent")
    );
}

#[test]
fn rejects_stronger_and_weaker_branches_and_deleted_paths() {
    let spec = scalar_spec();
    let branch = |limit| {
        ir(
            &format!(
                "%c = icmp ult i32 %x, {limit}
br i1 %c, label %yes, label %no
yes:
ret i32 23
no:
ret i32 29"
            ),
            &spec,
        )
    };
    let original = branch(100);
    compare(&spec, &original, &branch(100)).unwrap();
    for limit in [99, 101] {
        rejected(&spec, &original, &branch(limit));
    }
    rejected(&spec, &original, &original[..1]);
    let mut duplicate = original.clone();
    duplicate.push(original[0].clone());
    rejected(&spec, &original, &duplicate);
}

#[test]
fn missing_extension_changes_the_calling_convention() {
    for (signed, attribute) in [(false, "zeroext"), (true, "signext")] {
        let sig = Sig {
            name: "f".into(),
            params: vec![Param::Int { bits: 8, signed }],
            ret: 8,
            signed,
        };
        let text = format!("define {attribute} i8 @f(i8 {attribute} %a) {{\nentry:\nret i8 %a\n}}");
        for (arch, darwin) in [(Target::Aarch64, true), (Target::X86_64, false)] {
            let decode = |ir: &str| ir_tv::lift(ir, &sig, &sig.args(), arch, darwin);
            let plain = text.replace(&format!("i8 {attribute} %a"), "i8 %a");
            let (good, wrong_argument) = if darwin {
                (&text, &plain)
            } else {
                (&plain, &text)
            };
            decode(good).unwrap();
            assert!(decode(wrong_argument).is_err());
            assert!(decode(&good.replacen(attribute, "", 1)).is_err());
            assert!(
                decode(&good.replacen(attribute, if signed { "zeroext" } else { "signext" }, 1))
                    .is_err()
            );
        }
    }
}

#[test]
fn wrong_machine_immediates_are_counterexamples_on_both_targets() {
    // Bound disassembly rows. Byte/symbol binding has separate object tests.
    let spec = scalar_spec();
    let reference = ir("ret i32 1", &spec);
    let arm = "\0E 0 0 _f\n\0k.o: file format mach-o arm64
Disassembly of section __TEXT,__text:
0000000000000000 <_f>:
0: 52800020\tmov\tw0, #1
4: d65f03c0\tret";
    let x86 = "\0E 0 0 f\n\0k.o: file format elf64-x86-64
Disassembly of section .text:
0000000000000000 <f>:
0: b8 01 00 00 00\tmov\teax, 1
5: c3\tret";
    for (arch, text, tamper) in [
        (
            Target::Aarch64,
            arm,
            arm.replace("52800020", "52800040").replace("#1", "#2"),
        ),
        (
            Target::X86_64,
            x86,
            x86.replace("b8 01", "b8 02").replace("eax, 1", "eax, 2"),
        ),
    ] {
        let decode = |s| {
            asm_tv::lift(
                s,
                &spec.sig,
                &spec.sig.args(),
                arch,
                arch == Target::Aarch64,
            )
            .unwrap()
        };
        compare(&spec, &reference, &decode(text)).unwrap();
        rejected(&spec, &reference, &decode(&tamper));
    }
    rejected(&spec, &reference, &ir("ret i32 2", &spec));
}

#[test]
fn a_matching_return_cannot_hide_a_store_or_poison() {
    let spec = scalar_spec();
    let source = ir("ret i32 0", &spec);
    let mut written = source.clone();
    written[0]
        .state
        .mem
        .store(&Bv::lit(64, 717), &Bv::lit(8, 255));
    rejected(&spec, &source, &written);
    let mut bad = source.clone();
    bad[0].state.require(&Bv::bool(false));
    rejected(&spec, &source, &bad);
    rejected(&spec, &bad, &bad);
}

#[test]
fn bounded_machine_loop_must_exhaust_its_residual_path() {
    let spec = scalar_spec();
    let arm = "\0E 0 0 _f\n\0k.o: file format mach-o arm64
Disassembly of section __TEXT,__text:
0000000000000000 <_f>:
0: 52800080\tmov\tw0, #4
4: 71000400\tsubs\tw0, w0, #1
8: 54ffffe1\tb.ne\t0x4 <_f+0x4>
c: d65f03c0\tret";
    let run = |s| asm_tv::lift(s, &spec.sig, &spec.sig.args(), Target::Aarch64, true).unwrap();
    let source = ir("ret i32 0", &spec);
    compare(&spec, &source, &run(arm)).unwrap();
    let err = compare(
        &spec,
        &source,
        &run(&arm.replace("52800080", "52800800").replace("#4", "#64")),
    )
    .unwrap_err();
    assert!(
        err.contains("unverified path reaches assembly expansion limit"),
        "{err}"
    );
    assert!(!err.contains("translation counterexample"));
}

#[test]
fn unchanged_heap_is_extensional_across_different_store_sequences() {
    let spec = scalar_spec();
    let mut source = ir("ret i32 0", &spec);
    let mut target = source.clone();
    let a = Bv::var(64, "a");
    let b = Bv::var(64, "b");
    let byte = Bv::var(8, "byte");
    source[0].state.mem.store(&a, &byte);
    source[0].state.mem.store(&b, &byte);
    target[0].state.mem.store(&b, &byte);
    target[0].state.mem.store(&a, &byte);
    compare(&spec, &source, &target).unwrap();
    target[0].state.mem.store(&b, &byte);
    compare(&spec, &source, &target).unwrap();
    target[0].state.mem.store(&a, &byte.not());
    rejected(&spec, &source, &target);
}

#[test]
fn exclusive_monotonic_byte_update_preserves_the_old_byte_and_final_memory() {
    let mut spec = scalar_spec();
    spec.sig.signed = false;
    spec.sig.params = vec![
        Param::Ptr {
            len: 1,
            writable: true,
        },
        Param::Int {
            bits: 64,
            signed: false,
        },
        Param::Int {
            bits: 32,
            signed: false,
        },
    ];
    use crate::mir::{Ordering, Statement};
    use crate::proofs::ProvedAtomicOrder;
    use crate::tv::atomic_case::private_update;
    use crate::tv::contract::private_atomics;
    let mono = ProvedAtomicOrder::Monotonic;
    let fun = private_update(7, Ordering::AcquireRelease);
    let mut shared = spec.sig.clone();
    shared.params[0] = Param::Ptr {
        len: 1,
        writable: false,
    };
    assert!(private_atomics(&shared, &fun.body, mono).is_err());
    assert!(private_atomics(&spec.sig, &private_update(7, Ordering::SeqCst).body, mono).is_err());
    assert!(private_atomics(&spec.sig, &fun.body, ProvedAtomicOrder::Release).is_err());
    assert!(private_atomics(&spec.sig, &[], mono).is_err());
    let mut escaped = fun.body.clone();
    escaped.push(Statement::Assign(2, crate::mir::Rvalue::StaticPointer(42)));
    assert!(private_atomics(&spec.sig, &escaped, mono).is_err());
    private_atomics(&spec.sig, &fun.body, mono).unwrap();
    let mut program = Program::load(&[]).unwrap();
    program.functions.insert(spec.id, (spec.path.clone(), fun));
    let contracts = Contracts {
        specs: Default::default(),
        lowering: Default::default(),
    };
    let evaluate = |s: &Spec| mir_tv::lift(&program, &contracts, s, &s.sig.args(), 1);
    assert!(evaluate(&spec).is_err());
    spec.facts.atomic_order = Some(mono);
    let mir = evaluate(&spec).unwrap();
    let args = spec.sig.args();
    let raw = "define i32 @f(ptr noalias %a, i64 %n, i32 %v) {
entry:
%empty = icmp eq i64 %n, 0
br i1 %empty, label %none, label %some
none:
ret i32 0
some:
%p = getelementptr inbounds i8, ptr %a, i64 0
%old = load atomic i8, ptr %p monotonic, align 1
%r = zext i8 %old to i32
%new = trunc i32 %v to i8
store atomic i8 %new, ptr %p monotonic, align 1
ret i32 %r
}";
    let optimized = raw
        .replace("%p = getelementptr inbounds i8, ptr %a, i64 0\n", "")
        .replace("%p monotonic", "%a monotonic");
    // The two instruction streams are llc -O3 output. A store using the
    // return register instead of the replacement byte leaves the return
    // value intact. Only the heap comparison can detect that error.
    let arm = "\0E 0 0 _f\n\0k.o: file format mach-o arm64
Disassembly of section __TEXT,__text:
0000000000000000 <_f>:
0: b40000a1\tcbz\tx1, 0x14 <_f+0x14>
4: aa0003e8\tmov\tx8, x0
8: 39400000\tldrb\tw0, [x0]
c: 39000102\tstrb\tw2, [x8]
10: d65f03c0\tret
14: 2a1f03e0\tmov\tw0, wzr
18: d65f03c0\tret";
    let x86 = "\0E 0 0 f\n\0k.o: file format elf64-x86-64
Disassembly of section .text:
0000000000000000 <f>:
0: 48 85 f6\ttest\trsi, rsi
3: 74 09\tje\t0xe <f+0xe>
5: 0f b6 07\tmovzx\teax, byte ptr [rdi]
8: 0f b6 c0\tmovzx\teax, al
b: 88 17\tmov\tbyte ptr [rdi], dl
d: c3\tret
e: 31 c0\txor\teax, eax
10: c3\tret";
    for (target, text, wrong) in [
        (
            Target::Aarch64,
            arm,
            arm.replace("39000102", "39000100").replace("w2,", "w0,"),
        ),
        (
            Target::X86_64,
            x86,
            x86.replace("88 17", "88 07").replace(", dl", ", al"),
        ),
    ] {
        let darwin = target == Target::Aarch64;
        let ir = |s: &str| ir_tv::lift(s, &spec.sig, &args, target, darwin).unwrap();
        let machine = |s| asm_tv::lift(s, &spec.sig, &args, target, darwin).unwrap();
        compare(&spec, &mir, &ir(raw)).unwrap();
        rejected(
            &spec,
            &mir,
            &ir(&raw.replace("store atomic i8 %new", "store atomic i8 %old")),
        );
        let reference = ir(&optimized);
        compare(&spec, &ir(raw), &reference).unwrap();
        compare(&spec, &reference, &machine(text)).unwrap();
        rejected(&spec, &reference, &machine(&wrong));
        rejected(
            &spec,
            &reference,
            &ir(&optimized.replace("icmp eq", "icmp ne")),
        );
    }
}

#[test]
fn narrow_macos_arm_result_must_extend_through_bit_31() {
    // A sign/zero extension bug leaves the low byte identical on *every*
    // input. Darwin callers observe the extended 32-bit result as well.
    let mut spec = scalar_spec();
    spec.sig.ret = 8;
    let arm = "\0E 0 0 _f\n\0k.o: file format mach-o arm64
Disassembly of section __TEXT,__text:
0000000000000000 <_f>:
0: 13001c00\tsxtb\tw0, w0
4: d65f03c0\tret";
    let other = arm.replace("13001c00", "53001c00").replace("sxtb", "uxtb");
    for (signed, attr, right, wrong) in [
        (true, "signext", arm, other.as_str()),
        (false, "zeroext", other.as_str(), arm),
    ] {
        spec.sig.signed = signed;
        let sig = &spec.sig;
        let args = sig.args();
        let body = format!(
            "define {attr} i8 @f(i32 %x) {{\nentry:\n%b = trunc i32 %x to i8\nret i8 %b\n}}"
        );
        let source = ir_tv::lift(&body, sig, &args, Target::Aarch64, true).unwrap();
        let machine = |s| asm_tv::lift(s, sig, &args, Target::Aarch64, true).unwrap();
        compare(&spec, &source, &machine(right)).unwrap();
        rejected(&spec, &source, &machine(wrong));
        rejected(
            &spec,
            &source,
            &machine(&arm.replace("13001c00\tsxtb\tw0, w0", "d503201f\tnop")),
        );
    }
}

#[test]
fn narrow_x86_write_does_not_define_a_wider_result() {
    let mut spec = scalar_spec();
    spec.sig.signed = false;
    let text = "\0E 0 0 f\n\0k.o: file format elf64-x86-64
Disassembly of section .text:
0000000000000000 <f>:
0: b0 07\tmov\tal, 7
2: c3\tret";
    let run = |s: &Sig| asm_tv::lift(text, s, &s.args(), Target::X86_64, false).unwrap();
    rejected(&spec, &ir("ret i32 7", &spec), &run(&spec.sig));
    spec.sig.ret = 8;
    let sig = &spec.sig;
    let source = ir_tv::lift(
        "define zeroext i8 @f(i32 %x) {\nentry:\nret i8 7\n}",
        sig,
        &sig.args(),
        Target::X86_64,
        false,
    )
    .unwrap();
    compare(&spec, &source, &run(sig)).unwrap();
}

#[test]
fn unsupported_instruction_is_an_error_only_if_its_path_is_reachable() {
    let mut spec = scalar_spec();
    let source = ir("ret i32 %x", &spec);
    let text = "\0E 0 0 _f\n\0k.o: file format mach-o arm64
Disassembly of section __TEXT,__text:
0000000000000000 <_f>:
0: 34000040\tcbz\tw0, 0x8
4: d65f03c0\tret
8: d4200000\tbrk\t#0";
    let machine = asm_tv::lift(text, &spec.sig, &spec.sig.args(), Target::Aarch64, true).unwrap();
    let error = compare(&spec, &source, &machine).unwrap_err();
    assert!(
        error.contains("unverified path reaches brk at 0x8"),
        "{error}"
    );
    spec.facts.param_facts.push((0, ParamFact::NonZero));
    compare(&spec, &source, &machine).unwrap();
}

#[test]
fn trip_hint_is_checked_and_falls_back_for_an_unrelated_loop() {
    let mut spec = scalar_spec();
    spec.facts.param_facts.push((
        0,
        ParamFact::Range(IntRange {
            lo: 0,
            hi_incl: 2,
            signed: true,
        }),
    ));
    let args = spec.sig.args();
    let domain = spec.domain(&args).unwrap();
    let text = "define i32 @f(i32 %x) {
entry:
br label %loop
loop:
%i = phi i32 [ 0, %entry ], [ %next, %body ]
%more = icmp ult i32 %i, %x
br i1 %more, label %body, label %done
body:
%next = add nuw i32 %i, 1
br label %loop
done:
ret i32 %i
}";
    let count = |code: &str, expected: &[u32]| {
        let attempts = std::cell::RefCell::new(Vec::new());
        let exits = expand(&spec, &domain, |k| {
            attempts.borrow_mut().push(k);
            ir_tv::lift_bounded(code, &spec.sig, &args, Target::Aarch64, true, k)
        })
        .unwrap();
        assert_eq!(attempts.into_inner(), expected);
        exits
    };
    let short = count(text, &[2]);
    // A wrong result at the boundary must still be rejected.
    compare(&spec, &ir("ret i32 %x", &spec), &short).unwrap();
    rejected(&spec, &ir("ret i32 1", &spec), &short);
    let mut proof = Checker::pending();
    scalar(
        &spec,
        &domain,
        &short,
        &ir("ret i32 %x", &spec),
        "loop",
        &mut proof,
    )
    .unwrap();
    assert!(
        proof
            .obligations()
            .iter()
            .any(|q| q.label.starts_with("loop-coverage-"))
    );
    let longer = count(
        &text.replace("%i, %x", "%i, 5"),
        &[2, super::super::MAX_BACKEDGES],
    );
    compare(&spec, &ir("ret i32 5", &spec), &longer).unwrap();
}

#[test]
fn trip_hint_respects_strict_slice_bounds() {
    let limit = |op: &str, n: u32| {
        let mut spec = scalar_spec();
        spec.comparisons
            .push(vec![["len0".into(), op.into(), format!("const{n}")]]);
        trip_hint(&spec)
    };
    assert_eq!(limit("<", 0), None);
    assert_eq!(limit("<", 1), Some(0));
    assert_eq!(limit("<=", 4), Some(4));
    assert_eq!(limit("==", 4), Some(4));
    assert_eq!(limit(">", 4), None);
    assert_eq!(limit("<=", super::super::MAX_BACKEDGES), None);
}

#[test]
fn vector_entry_must_be_unreachable_on_the_entire_domain() {
    let mut spec = scalar_spec();
    spec.facts.param_facts.push((
        0,
        ParamFact::Range(IntRange {
            lo: 0,
            hi_incl: 4,
            signed: true,
        }),
    ));
    let source = ir("ret i32 %x", &spec);
    let code = "%small = icmp ult i32 %x, 8
br i1 %small, label %scalar, label %vector
vector:
%acc = insertelement <8 x i32> zeroinitializer, i32 %x, i64 0
ret i32 %x
scalar:
ret i32 %x";
    let guarded = ir(code, &spec);
    compare(&spec, &source, &guarded).unwrap();
    // The return values alone still agree at x = 4. Moving that input
    // into an unsupported block must invalidate the certificate.
    let changed = ir(&code.replace("%x, 8", "%x, 4"), &spec);
    let error = compare(&spec, &source, &changed).unwrap_err();
    assert!(
        error.contains("unverified path reaches unsupported LLVM vector operation"),
        "{error}"
    );
    spec.facts.param_facts.clear();
    let error = compare(&spec, &source, &guarded).unwrap_err();
    assert!(
        error.contains("unverified path reaches unsupported LLVM vector operation"),
        "{error}"
    );
}

#[test]
fn path_reduction_preserves_duplicates_and_poison_on_either_branch() {
    let t = Bv::bool(true);
    let x = Bv::var(1, "branch");
    let y = Bv::var(1, "inner");
    let prefix = t.and(&x);
    let a = prefix.and(&y);
    let b = t.and(&x.not());
    let c = prefix.and(&y.not());
    let d = t.and(&x.not().not().not());
    let other = t.and(&Bv::var(1, "unrelated"));
    let mut checker = Checker::default();
    let rows = [&a, &b, &c];
    assert_eq!(fold_paths(rows.into_iter()), vec![&t]);
    assert_eq!(fold_paths([&d, &c, &a].into_iter()), vec![&t]);
    assert_eq!(fold_paths([&a, &other].into_iter()).len(), 2);
    checker
        .exclude("disjoint", &wrong_coverage(rows.into_iter()))
        .unwrap();
    checker
        .feasible(&wrong_coverage([&a, &b].into_iter()))
        .unwrap();
    checker
        .feasible(&wrong_coverage([&a, &b, &c, &a].into_iter()))
        .unwrap();
    checker
        .feasible(&wrong_coverage([&a, &b, &c, &d].into_iter()))
        .unwrap();
    for (i, fault) in rows.iter().enumerate() {
        let mut states = rows.map(|path| State {
            path: path.clone(),
            ..State::new()
        });
        states[i].bad = Bv::bool(true);
        let wrong = wrong_partition(states.iter());
        checker
            .exclude("path retains fault", &wrong.ne(fault))
            .unwrap();
        checker.feasible(&wrong).unwrap();
    }

    // Compare the exact multiplicity for every subset of a multiset.
    // The count cannot overflow, even with duplicate leaves present.
    let jump = a.and(&t).and(&t);
    assert_eq!(fold_paths([&jump, &b, &c].into_iter()), vec![&t]);
    let paths = [&a, &b, &c, &jump, &d, &prefix, &other];
    let count = |items: Vec<&Bv>| {
        items
            .into_iter()
            .fold(Bv::lit(8, 0), |n, p| n.add(&p.zext(8)))
    };
    let mut different = Bv::bool(false);
    for mask in 0..(1 << paths.len()) {
        let subset = paths
            .into_iter()
            .enumerate()
            .filter_map(|(i, p)| (mask & (1 << i) != 0).then_some(p))
            .collect::<Vec<_>>();
        let reduced = fold_paths(subset.iter().copied());
        different = different.or(&count(subset).ne(&count(reduced)));
    }
    checker.exclude("multiplicity", &different).unwrap();
}

#[test]
fn lane_local_overlap_and_faults_match_the_scalar_partition() {
    let prefix = Bv::var(1, "prefix");
    let test = Bv::var(1, "test");
    let paths = [
        prefix.and(&test),
        prefix.and(&test.not()),
        prefix.not(),
        Bv::var(1, "extra"),
    ];
    let states = paths
        .into_iter()
        .enumerate()
        .map(|(i, path)| State {
            path,
            bad: Bv::var(1, &format!("bad{i}")),
            ..State::new()
        })
        .collect::<Vec<_>>();
    let mut wrong = Bv::bool(false);
    for n in 0..=states.len() {
        let s = states[..n].iter();
        wrong = wrong.or(&wrong_vector_partition(s.clone()).ne(&wrong_partition(s)));
    }
    Checker::default()
        .exclude("interleaved safety", &wrong)
        .unwrap();
}

#[test]
fn exact_signed_division_domain_contains_both_halves_of_the_disjunction() {
    let mut spec = scalar_spec();
    spec.sig.params.push(spec.sig.params[0].clone());
    let [x, y]: [Bv; 2] = spec.sig.args().try_into().unwrap();
    let clause = vec![
        ["arg0".into(), "!=".into(), "const-2147483648".into()],
        ["arg1".into(), "!=".into(), "const-1".into()],
    ];
    spec.comparisons.push(clause);
    spec.facts.param_facts.push((1, ParamFact::NonZero));
    let args = [x.clone(), y.clone()];
    let domain = spec.domain(&args).unwrap();
    let min = x.eqv(&Bv::lit(32, 1 << 31));
    let neg = y.eqv(&Bv::lit(32, u128::MAX));
    let fault = y.eqv(&Bv::lit(32, 0)).or(&min.and(&neg));
    let mut check = Checker::default();
    check
        .exclude("signed divide exact guards", &domain.eqv(&fault))
        .unwrap();
    check.feasible(&domain.and(&neg)).unwrap();
    check.feasible(&domain.and(&min)).unwrap();
    spec.comparisons[0][1][2] = "const-2147483649".into();
    assert!(spec.domain(&args).is_err());
    spec.comparisons[0].clear();
    assert!(spec.domain(&args).is_err());
}

// Preserve the upstream ir_tv and asm_tv regression cases. The assembly
// fixtures additionally bind the words to the canonical operands.
fn wal() -> Spec {
    let mut spec = scalar_spec();
    spec.sig.name = "sqlite_wal_hash".into();
    spec
}

fn lifted(spec: &Spec, text: &str) -> Vec<Exit> {
    ir_tv::lift(text, &spec.sig, &spec.sig.args(), Target::Aarch64, true).unwrap()
}

#[test]
fn ir_tv_proves_valid_wal_hash_optimization() {
    let unopt = r#"
define i32 @sqlite_wal_hash(i32 %arg0) {
start:
  %v1 = zext i32 %arg0 to i64
  %v2 = mul i64 %v1, 383
  %v3 = and i64 %v2, 8191
  %v4 = trunc i64 %v3 to i32
  ret i32 %v4
}
"#;
    let opt = r#"
define range(i32 0, 8192) i32 @sqlite_wal_hash(i32 %arg0) {
start:
  %0 = mul i32 %arg0, 383
  %1 = and i32 %0, 8191
  ret i32 %1
}
"#;
    let spec = wal();
    compare(&spec, &lifted(&spec, unopt), &lifted(&spec, opt)).unwrap();
}

#[test]
fn ir_tv_rejects_wrong_constant_tamper() {
    let unopt = r#"
define i32 @sqlite_wal_hash(i32 %arg0) {
start:
  %v1 = mul i32 %arg0, 383
  %v2 = and i32 %v1, 8191
  ret i32 %v2
}
"#;
    let tampered = r#"
define i32 @sqlite_wal_hash(i32 %arg0) {
start:
  %v1 = mul i32 %arg0, 384
  %v2 = and i32 %v1, 8191
  ret i32 %v2
}
"#;
    let spec = wal();
    rejected(&spec, &lifted(&spec, unopt), &lifted(&spec, tampered));
}

#[test]
fn ir_tv_rejects_unsound_nsw_without_precondition_and_proves_with_pfacts() {
    let unopt = r#"
define i32 @inc(i32 %arg0) {
start:
  %r = add i32 %arg0, 1
  ret i32 %r
}
"#;
    let with_nsw = r#"
define i32 @inc(i32 %arg0) {
start:
  %r = add nsw i32 %arg0, 1
  ret i32 %r
}
"#;
    let mut spec = scalar_spec();
    spec.sig.name = "inc".into();
    let (a, b) = (lifted(&spec, unopt), lifted(&spec, with_nsw));
    rejected(&spec, &a, &b);
    spec.facts.param_facts.push((
        0,
        ParamFact::Range(IntRange {
            lo: 0,
            hi_incl: 1000,
            signed: true,
        }),
    ));
    compare(&spec, &a, &b).unwrap();
}

#[test]
fn asm_tv_proves_arm64_hex_to_int_and_catches_abi_and_constant_tamper() {
    let opt_ir = r#"
define zeroext i8 @danger_hex_to_int(i32 %arg0) {
start:
  %0 = and i32 %arg0, 64
  %.not = icmp eq i32 %0, 0
  %v32 = select i1 %.not, i32 0, i32 9
  %v41 = add i32 %v32, %arg0
  %1 = trunc i32 %v41 to i8
  %v47 = and i8 %1, 15
  ret i8 %v47
}
"#;
    let mut spec = scalar_spec();
    spec.sig.name = "danger_hex_to_int".into();
    spec.sig.ret = 8;
    spec.sig.signed = false;
    let reference = lifted(&spec, opt_ir);
    let good = "\0E 0 0 _danger_hex_to_int\n\0k.o: file format mach-o arm64
Disassembly of section __TEXT,__text:
0000000000000000 <_danger_hex_to_int>:
0: 13061808\tsbfx\tw8, w0, #6, #1
4: 121d7508\tand\tw8, w8, #-7
8: 0b000108\tadd\tw8, w8, w0
c: 12000d00\tand\tw0, w8, #15
10: d65f03c0\tret";
    let bad_abi = good.replace(
        "8: 0b000108\tadd\tw8, w8, w0\nc: 12000d00\tand\tw0, w8, #15\n10:",
        "8: 0b000100\tadd\tw0, w8, w0\nc:",
    );
    let bad_const = good.replace("121d7508", "121d7108").replace("#-7", "#-8");
    let asm = |text: &str| {
        asm_tv::lift(text, &spec.sig, &spec.sig.args(), Target::Aarch64, true).unwrap()
    };
    compare(&spec, &reference, &asm(good)).unwrap();
    rejected(&spec, &reference, &asm(&bad_abi));
    rejected(&spec, &reference, &asm(&bad_const));
}
