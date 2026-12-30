use super::super::smt::Checker;
use super::*;

fn scalar() -> Sig {
    Sig {
        name: "f".into(),
        params: vec![Param::Int {
            bits: 32,
            signed: false,
        }],
        ret: 32,
        signed: false,
    }
}
fn body(ops: &str) -> String {
    format!("define i32 @f(i32 %x) {{\nentry:\n{ops}\n}}")
}
fn decode(ir: &str, sig: &Sig) -> Result<Vec<Exit>> {
    lift(ir, sig, &sig.args(), Target::Aarch64, true)
}
fn bad(ir: &str, sig: &Sig) -> Bv {
    let exits = decode(ir, sig).unwrap();
    let mut covered = Bv::bool(false);
    let mut invalid = Bv::bool(false);
    for exit in exits {
        let state = exit.state;
        covered = covered.or(&state.path);
        invalid = invalid.or(&state.path.and(&state.bad));
    }
    sig.valid(&sig.args()).and(&invalid.or(&covered.not()))
}

#[test]
fn poison_is_lazy_but_division_ub_is_immediate() {
    let mut checker = Checker::default();
    let s = scalar();
    let guarded = body(
        "%p = add nuw i32 %x, 1
        %safe = icmp ne i32 %x, -1
        %r = select i1 %safe, i32 %p, i32 0
        ret i32 %r",
    );
    checker
        .exclude("masked overflow", &bad(&guarded, &s))
        .unwrap();
    for op in [
        "add nuw i32 %x, 1",
        "sub nsw i32 %x, 1",
        "mul nsw i32 %x, 2",
        "lshr exact i32 %x, 1",
        "shl i32 1, %x",
        "or disjoint i32 %x, 1",
        "udiv exact i32 %x, 3",
        "shl nuw i32 %x, 1",
        "select i1 true, i32 poison, i32 0",
    ] {
        checker
            .feasible(&bad(&body(&format!("%r = {op}\nret i32 %r")), &s))
            .unwrap();
    }
    for ops in [
        "%c = icmp samesign ult i32 %x, 10\n%r = zext i1 %c to i32\nret i32 %r",
        "%a = trunc nuw i32 %x to i8\n%r = zext i8 %a to i32\nret i32 %r",
        "%a = zext nneg i32 %x to i64\n%r = trunc i64 %a to i32\nret i32 %r",
        "%a = srem i32 %x, -1\nret i32 0",
        "%a = udiv i32 2, %x\nret i32 0",
        "br i1 poison, label %yes, label %no\nyes:\nret i32 1\nno:\nret i32 0",
    ] {
        checker.feasible(&bad(&body(ops), &s)).unwrap();
    }
}

#[test]
fn ranges_assumptions_and_helper_bodies_are_obligations() {
    let mut checker = Checker::default();
    let s = scalar();
    let ir = format!(
        "{}\n{}",
        body("%a = call i32 @helper(i32 %x)\nret i32 %a"),
        "define internal range(i32 -1, 1) i32 @helper(i32 %v) {
        first:
        %low = and i32 %v, 1
        %r = sub i32 0, %low
        ret i32 %r
        }"
    );
    checker.exclude("wrapping range", &bad(&ir, &s)).unwrap();
    checker
        .feasible(&bad(&ir.replace("sub i32", "add i32"), &s))
        .unwrap();
    checker
        .feasible(&bad(&ir.replace("i32 %v)", "i32 range(i32 0, 8) %v)"), &s))
        .unwrap();
    let assumed = format!(
        "declare void @llvm.assume(i1 noundef)\n{}",
        body(
            "%guard = icmp ne i32 %x, 0
        call void @llvm.assume(i1 %guard)
        ret i32 1"
        )
    );
    checker.feasible(&bad(&assumed, &s)).unwrap();
    assert!(decode(&assumed.replace("i1 noundef", "i1 range(i1 0, 1)"), &s).is_err());
    assert!(decode(&ir.replace("@helper(i32 %x)", "@missing(i32 %x)"), &s).is_err());
}

#[test]
fn branches_switches_and_duplicate_phi_edges() {
    let s = scalar();
    let ir = body(
        "switch i32 %x, label %other [
        i32 0, label %end
        i32 1, label %end
        ]
        other:
        br label %end
        end:
        %v = phi i32 [ 1, %entry ], [ 1, %entry ], [ 0, %other ]
        ret i32 %v",
    );
    let exits = decode(&ir, &s).unwrap();
    assert_eq!(exits.len(), 3);
    let expected = s.args()[0].ult(&Bv::lit(32, 2)).zext(32);
    let mut wrong = bad(&ir, &s);
    for exit in exits {
        wrong = wrong.or(&exit.state.path.and(&exit.value.ne(&expected)))
    }
    Checker::default().exclude("switch", &wrong).unwrap();
    assert!(decode(&ir.replacen("[ 1, %entry ]", "[ 0, %entry ]", 1), &s).is_err());
}

#[test]
fn reject_unmodeled_effects_abi_and_private_stack_misuse() {
    let s = scalar();
    for op in [
        "%p = alloca [4 x i8], align 4\n%v = load i32, ptr %p, align 4",
        "%p = alloca [1 x i8], align 4\nstore i32 %x, ptr %p, align 4",
        "%p = alloca [4 x i8], align 4\nstore atomic i32 %x, ptr %p seq_cst, align 4",
        "%p = alloca [4 x i8], align 4\nstore volatile i32 %x, ptr %p, align 4",
        "fence seq_cst",
        "%v = freeze i32 %x",
        "%v = add i32 %x, 1, !range !0",
    ] {
        assert!(
            decode(&body(&format!("{op}\nret i32 %x")), &s).is_err(),
            "{op}"
        );
    }
    let s = Sig {
        name: "f".into(),
        params: vec![Param::Int {
            bits: 8,
            signed: true,
        }],
        ret: 8,
        signed: true,
    };
    let ir = "define signext i8 @f(i8 signext %x) {\nentry:\nret i8 %x\n}";
    assert!(decode(ir, &s).is_ok());
    assert!(decode(&ir.replacen("signext", "zeroext", 1), &s).is_err());
    assert!(decode(&ir.replace("i8 signext", "i8 zeroext"), &s).is_err());
    let linux = ir.replace("signext ", "");
    assert!(lift(&linux, &s, &s.args(), Target::Aarch64, false).is_ok());
    assert!(lift(&linux, &s, &s.args(), Target::X86_64, false).is_err());
}

fn slices(writable: bool) -> Sig {
    let len = Param::Int {
        bits: 64,
        signed: false,
    };
    Sig {
        name: "f".into(),
        params: vec![
            Param::Ptr { len: 1, writable },
            len.clone(),
            Param::Ptr {
                len: 3,
                writable: false,
            },
            len,
        ],
        ret: 32,
        signed: false,
    }
}

#[test]
fn adjacent_borrow_cannot_authorize_out_of_bounds_pointer() {
    let s = slices(false);
    let args = [
        Bv::lit(64, 100),
        Bv::lit(64, 1),
        Bv::lit(64, 101),
        Bv::lit(64, 1),
    ];
    let ir = "define i32 @f(ptr %a, i64 %n, ptr %b, i64 %m) {
        entry:
        %p = getelementptr inbounds i8, ptr %a, i64 1
        %v = load i8, ptr %p, align 1
        %r = zext i8 %v to i32
        ret i32 %r
        }";
    let run = |text: &str| {
        lift(text, &s, &args, Target::Aarch64, true)
            .unwrap()
            .remove(0)
            .state
            .bad
    };
    let mut checker = Checker::default();
    checker.feasible(&s.valid(&args).and(&run(ir))).unwrap();
    checker
        .exclude("first byte", &run(&ir.replace("i64 1", "i64 0")))
        .unwrap();
    checker
        .feasible(&run(&ir
            .replace("i64 1", "i64 0")
            .replace("align 1", "align 8")))
        .unwrap();
}

#[test]
fn vector_poison_is_per_lane_and_masked() {
    let s = slices(true);
    let ir = "define i32 @f(ptr %a, i64 %n, ptr %b, i64 %m) {
        entry:
        %v = load <8 x i8>, ptr %b, align 1
        %safe = icmp ult <8 x i8> %v, splat (i8 255)
        %next = add nuw <8 x i8> %v, splat (i8 1)
        %result = select <8 x i1> %safe, <8 x i8> %next, <8 x i8> %v
        store <8 x i8> %result, ptr %a, align 1
        ret i32 0
        }";
    let args = [
        Bv::lit(64, 128),
        Bv::lit(64, 8),
        Bv::lit(64, 256),
        Bv::lit(64, 8),
    ];
    let run = |text: &str| {
        lift(text, &s, &args, Target::Aarch64, true)
            .unwrap()
            .remove(0)
            .state
    };
    let mut checker = Checker::default();
    let st = run(ir);
    checker.exclude("masked lanes", &st.bad).unwrap();
    assert_eq!(st.mem.writes.len(), 8);
    checker
        .feasible(&run(&ir.replace("icmp ult", "icmp ule")).bad)
        .unwrap();
}

#[test]
fn loop_edges_use_actual_phis_and_drop_unproved_live_ins() {
    let s = Sig {
        name: "f".into(),
        params: vec![Param::Int {
            bits: 64,
            signed: false,
        }],
        ret: 32,
        signed: false,
    };
    let args = s.args();
    let plan = Plan {
        n: args[0].clone(),
        reverse: None,
    };
    let ir = "define i32 @f(i64 %n) {
        entry:
        %empty = icmp eq i64 %n, 0
        br i1 %empty, label %exit, label %body
        body:
        %pos = phi i64 [ 0, %entry ], [ %next, %body ]
        %next = add nuw i64 %pos, 1
        %last = icmp eq i64 %next, %n
        br i1 %last, label %exit, label %body
        exit:
        ret i32 0
        }";
    let run = |text: &str| segments(text, &s, &args, Target::Aarch64, true, &plan);
    let wrong = |text: &str| {
        let segments = run(text).unwrap();
        let expected = plan.cursor().add(&Bv::lit(64, 1));
        let mut invalid = Bv::bool(false);
        for edge in &segments.bodies[0].edges {
            let error = match &edge.end {
                End::Ret(_) => expected.ne(&plan.n),
                End::Next { cursor, .. } => cursor.ne(&expected).or(&expected.eqv(&plan.n)),
            };
            invalid = invalid.or(&edge.state.path.and(&edge.state.bad.or(&error)));
        }
        plan.cursor().ult(&plan.n).and(&invalid)
    };
    let mut checker = Checker::default();
    checker.exclude("loop backedge", &wrong(ir)).unwrap();
    checker
        .feasible(&wrong(&ir.replace("%pos, 1", "%pos, 2")))
        .unwrap();
    checker
        .feasible(&wrong(&ir.replace("[ %next, %body ]", "[ %pos, %body ]")))
        .unwrap();
    assert!(run(&ir.replace("br i1 %last", "br i1 %empty")).is_err());
}

#[test]
fn monotonic_requires_exclusive_provenance_and_proved_alignment() {
    let ir = "define i32 @f(ptr noalias %a, i64 %n, ptr %b, i64 %m) {
        entry:
        %p = getelementptr inbounds i8, ptr %a, i64 4
        %old = load atomic i32, ptr %p monotonic, align 4
        %v = add i32 %old, 1
        store atomic i32 %v, ptr %p monotonic, align 4
        ret i32 %old
        }";
    let mut checker = Checker::default();
    let s = slices(true);
    let args = [
        Bv::lit(64, 128),
        Bv::lit(64, 8),
        Bv::lit(64, 256),
        Bv::lit(64, 8),
    ];
    let exit = lift(ir, &s, &args, Target::Aarch64, true)
        .unwrap()
        .remove(0);
    let addr = Bv::lit(64, 132);
    let old = Mem::input().load(&addr, 32);
    let expected = old.add(&Bv::lit(32, 1));
    let wrong = exit.state.bad.or(&exit.value.ne(&old)).or(&exit
        .state
        .mem
        .load(&addr, 32)
        .ne(&expected));
    checker
        .exclude("exclusive monotonic increment", &wrong)
        .unwrap();
    assert_eq!(exit.state.mem.writes.len(), 4);
    for (i, value) in [(0, 129), (1, 7), (2, 132)] {
        let mut invalid = args.clone();
        invalid[i] = Bv::lit(64, value);
        let exit = lift(ir, &s, &invalid, Target::Aarch64, true)
            .unwrap()
            .remove(0);
        checker.feasible(&exit.state.bad).unwrap();
    }
    let mut two = s.clone();
    two.params[2] = Param::Ptr {
        len: 3,
        writable: true,
    };
    assert!(decode(ir, &two).is_err());
    assert!(decode(ir, &slices(false)).is_err());
    for tampered in [
        ir.replace("noalias ", ""),
        ir.replace("i8, ptr %a", "i8, ptr %b"),
        ir.replace("align 4", "align 1"),
        ir.replace("atomic i32", "atomic volatile i32"),
        ir.replace("monotonic", "seq_cst"),
        ir.replacen("monotonic", "acquire", 1),
        ir.replace("%v, ptr %p monotonic", "%v, ptr %p release"),
        ir.replace("monotonic", "syncscope(\"singlethread\") monotonic"),
        ir.replace(
            "ret i32 %old",
            "%nxt = atomicrmw add ptr %p, i32 1 monotonic\nret i32 %old",
        ),
    ] {
        assert!(decode(&tampered, &s).is_err(), "{tampered}");
    }
}

#[test]
fn unreachable_ends_demand_infeasibility_even_inside_helpers() {
    let s = scalar();
    let ir = format!(
        "{}\n{}",
        body("call void @check(i32 %x)\nret i32 %x"),
        "declare void @unknown()
        define internal void @check(i32 %v) {
        entry:
        %ok = icmp ule i32 %v, -1
        br i1 %ok, label %yes, label %no
        no:
        call void @unknown()
        unreachable
        yes:
        ret void
        }"
    );
    let mut checker = Checker::default();
    checker.exclude("dead panic", &bad(&ir, &s)).unwrap();
    checker
        .feasible(&bad(&ir.replace("ule", "ult"), &s))
        .unwrap();
    assert!(decode(&ir.replace("unreachable", "ret void"), &s).is_err());
}

#[test]
fn neither_legacy_lane_lists_nor_lifetimes_are_ignored() {
    let s = slices(true);
    let ir = "define i32 @f(ptr %a, i64 %n, ptr %b, i64 %m) {
        entry:
        store <8 x i8> <i8 1, i8 1, i8 1, i8 1, i8 1, i8 2, i8 1, i8 1>, ptr %a, align 1
        ret i32 0
        }";
    let st = decode(ir, &s).unwrap().remove(0).state;
    let fifth = &st.mem.writes[5].1;
    Checker::default()
        .exclude("changed vector byte", &fifth.ne(&Bv::lit(8, 2)))
        .unwrap();

    let ir = body(
        "%p = alloca [4 x i8], align 4
        call void @llvm.lifetime.start.p0(i64 4, ptr %p)
        store i32 %x, ptr %p, align 4
        call void @llvm.lifetime.end.p0(i64 4, ptr %p)
        ret i32 1",
    );
    let ir = format!(
        "{ir}\ndeclare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture)\ndeclare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture)"
    );
    assert!(decode(&ir, &scalar()).is_ok());
    assert!(decode(&ir.replace("i64 4", "i64 3"), &scalar()).is_err());
    assert!(
        decode(
            &ir.replace("ret i32 1", "%v = load i32, ptr %p, align 4\nret i32 %v"),
            &scalar()
        )
        .is_err()
    );
}

#[test]
fn stack_loop_cannot_reuse_a_dropped_initializer() {
    let s = Sig {
        name: "f".into(),
        params: vec![Param::Int {
            bits: 64,
            signed: false,
        }],
        ret: 32,
        signed: false,
    };
    let args = s.args();
    let plan = Plan {
        n: args[0].clone(),
        reverse: None,
    };
    let ir = "define i32 @f(i64 %n) {
        entry:
        %counter = alloca [8 x i8], align 8
        %scratch = alloca [8 x i8], align 8
        store i64 0, ptr %counter
        store i64 1, ptr %scratch
        br label %test
        test:
        %i = load i64, ptr %counter
        %ok = icmp ult i64 %i, %n
        br i1 %ok, label %step, label %end
        step:
        store i64 1, ptr %scratch
        %v = load i64, ptr %scratch
        %pos = load i64, ptr %counter
        %next = add i64 %pos, %v
        store i64 %next, ptr %counter
        br label %test
        end:
        ret i32 0
        }";
    let run = |text: &str| segments(text, &s, &args, Target::Aarch64, true, &plan);
    assert!(run(ir).is_ok());
    // Reading scratch before overwriting it would introduce an extra carried
    // variable. It must never silently regain the original initializer.
    let tampered = ir.replace(
        "store i64 1, ptr %scratch\n        %v = load i64, ptr %scratch",
        "%v = load i64, ptr %scratch\n        store i64 2, ptr %scratch",
    );
    assert!(run(&tampered).is_err());
}

#[test]
fn bounded_loops_preserve_parallel_phis_and_must_really_finish() {
    let s = scalar();
    let ir = body(
        "%k = and i32 %x, 31
        %n = add i32 %k, 1
        br label %test
        test:
        %i = phi i32 [ 0, %entry ], [ %next, %step ]
        %a = phi i32 [ 0, %entry ], [ %b, %step ]
        %b = phi i32 [ 1, %entry ], [ %a, %step ]
        %continue = icmp ult i32 %i, %n
        br i1 %continue, label %step, label %done
        step:
        %next = add nuw i32 %i, 1
        br label %test
        done:
        ret i32 %a",
    );
    let mut checker = Checker::default();
    let expected = s.args()[0].add(&Bv::lit(32, 1)).and(&Bv::lit(32, 1));
    let wrong = |text: &str| {
        let mut error = bad(text, &s);
        for exit in decode(text, &s).unwrap() {
            error = error.or(&exit.state.path.and(&exit.value.ne(&expected)));
        }
        error
    };
    checker.exclude("bounded loop", &wrong(&ir)).unwrap();
    checker
        .feasible(&wrong(&ir.replace("[ %b, %step ]", "[ %a, %step ]")))
        .unwrap();
    // The changed loop can require 33 iterations. It must have a reachable
    // failing edge, even if all the shorter returning paths are well-defined.
    checker
        .feasible(&bad(&ir.replace("%k, 1", "%k, 2"), &s))
        .unwrap();
    checker
        .feasible(&bad(&body("br label %cycle\ncycle:\nbr label %cycle"), &s))
        .unwrap();
}

#[test]
fn narrow_helper_extensions_and_call_result_ranges_are_checked() {
    let sig = scalar();
    let mut checker = Checker::default();
    for attr in ["signext", "zeroext"] {
        let text = format!(
            "{}\ndefine hidden {attr} i8 @low(i8 {attr} %x) {{
entry:
%r = and i8 %x, 127
ret i8 %r
}}",
            body(&format!(
                "%v = trunc i32 %x to i8
%y = call {attr} range(i8 0, -128) i8 @low(i8 {attr} %v)
%result = zext i8 %y to i32
ret i32 %result"
            ))
        );
        checker
            .exclude("matching helper", &bad(&text, &sig))
            .unwrap();
        for broken in [
            text.replace(&format!("call {attr}"), "call"),
            text.replace(&format!("i8 {attr} %v"), "i8 %v"),
            text.replace(&format!("i8 {attr} %x"), "i8 %x"),
            text.replace(&format!("call {attr}"), "call signext zeroext"),
            text.replacen(
                attr,
                if attr == "signext" {
                    "zeroext"
                } else {
                    "signext"
                },
                1,
            ),
        ] {
            assert!(decode(&broken, &sig).is_err(), "{broken}");
        }
        checker
            .feasible(&bad(&text.replace("0, -128", "0, 127"), &sig))
            .unwrap();
        let linux = text.replace(&format!("{attr} "), "");
        lift(&linux, &sig, &sig.args(), Target::Aarch64, false).unwrap();
        assert!(decode(&linux, &sig).is_err());
    }
}

#[test]
fn returned_is_proved_for_every_reachable_return() {
    let text = "define i32 @f(i32 returned %x) {
entry:
  %zero = icmp eq i32 %x, 0
  br i1 %zero, label %a, label %b
a:
  ret i32 0
b:
  ret i32 %x
}";
    let sig = scalar();
    let mut checker = Checker::default();
    checker
        .exclude("argument returned", &bad(text, &sig))
        .unwrap();
    checker
        .feasible(&bad(&text.replace("ret i32 0", "ret i32 1"), &sig))
        .unwrap();
    for malformed in [
        text.replace("returned", "returned returned"),
        text.replace("define i32", "define returned i32"),
        text.replace("i32 returned %x", "i32 returned %x, i32 returned %y"),
    ] {
        assert!(decode(&malformed, &sig).is_err());
    }
}

#[test]
fn extrema_use_the_declared_signedness_and_width() {
    let sig = scalar();
    let x = &sig.args()[0];
    let zero = Bv::lit(32, 0);
    let mut checker = Checker::default();
    for (op, select) in [
        ("smin", x.slt(&zero)),
        ("smax", x.sgt(&zero)),
        ("umin", x.ult(&zero)),
        ("umax", x.ugt(&zero)),
    ] {
        let name = format!("@llvm.{op}.i32");
        let ir = format!(
            "declare i32 {name}(i32, i32)\n{}",
            body(&format!(
                "%r = tail call i32 {name}(i32 %x, i32 0)\nret i32 %r"
            ))
        );
        let exit = decode(&ir, &sig).unwrap().remove(0);
        checker
            .exclude(
                op,
                &exit.state.bad.or(&exit.value.ne(&select.ite(x, &zero))),
            )
            .unwrap();
        checker
            .feasible(&exit.value.ne(&select.not().ite(x, &zero)))
            .unwrap();
        assert!(decode(&ir.replace(".i32", ".i16"), &sig).is_err());
        assert!(decode(&ir.replace("i32, i32)", "i32, i32 noundef)"), &sig).is_err());
    }
}

#[test]
fn readonly_nocapture_helpers_must_preserve_private_storage() {
    let s = scalar();
    let ir = format!(
        "{}\n{}",
        body(
            "%p = alloca [4 x i8], align 4
             store i32 %x, ptr %p, align 4
             %r = call i32 @read(ptr %p)
             ret i32 %r"
        ),
        "define internal i32 @read(ptr nocapture readonly %arg) inlinehint {
        start:
        %v = load i32, ptr %arg, align 4
        ret i32 %v
        }"
    );
    for text in [&ir, &ir.replace("nocapture", "captures(none)")] {
        let exits = decode(text, &s).unwrap();
        assert_eq!(exits.len(), 1);
        assert_eq!(exits[0].value, s.args()[0]);
        Checker::default()
            .exclude("private copy", &bad(text, &s))
            .unwrap();
    }
    for changed in [
        ir.replace("nocapture", "nocapture captures(none)"),
        ir.replace("nocapture", "captures(address)"),
        ir.replace("readonly", "writeonly"),
        ir.replace("ret i32 %v", "store i32 1, ptr %arg, align 4\nret i32 %v"),
        ir.replace("ret i32 %v", "%p = ptrtoint ptr %arg to i64\nret i32 %v"),
    ] {
        assert!(decode(&changed, &s).is_err(), "{changed}");
    }
}

#[test]
fn elf_narrow_arguments_never_promise_incoming_register_padding() {
    let mut sig = scalar();
    sig.params[0] = Param::Int {
        bits: 16,
        signed: true,
    };
    let ir = "define hidden i32 @f(i16 %x) {
        entry:
        %v = sext i16 %x to i32
        ret i32 %v
        }";
    for target in [Target::X86_64, Target::Aarch64] {
        lift(ir, &sig, &sig.args(), target, false).unwrap();
        for forged in ["i16 signext %x", "i16 zeroext %x"] {
            let text = ir.replacen("i16 %x", forged, 1);
            assert!(lift(&text, &sig, &sig.args(), target, false).is_err());
        }
    }
    assert!(decode(ir, &sig).is_err());
    decode(&ir.replacen("i16 %x", "i16 signext %x", 1), &sig).unwrap();
}

#[test]
fn vector_reduction_does_not_mask_an_unreplaced_poison_lane() {
    let text = format!(
        "{}
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>)",
        body(
            "%v = insertelement <4 x i32> <i32 poison, i32 3, i32 5, i32 -8>, i32 %x, i64 0
        %y = tail call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %v)
        ret i32 %y"
        )
    );
    let s = scalar();
    let mut checker = Checker::default();
    let result = decode(&text, &s).unwrap().remove(0);
    checker
        .exclude(
            "four lanes",
            &bad(&text, &s).or(&result.value.ne(&s.args()[0])),
        )
        .unwrap();
    for index in [1, 4] {
        checker
            .feasible(&bad(&text.replace("i64 0", &format!("i64 {index}")), &s))
            .unwrap();
    }
    let changed = text.replace("i32 3", "i32 4");
    let other = decode(&changed, &s).unwrap().remove(0);
    checker.feasible(&result.value.ne(&other.value)).unwrap();
    assert!(
        decode(
            &text.replace("i32, i32", "i8, i32").replace("i32 3", "i8 3"),
            &s
        )
        .is_err()
    );
}

#[test]
fn population_count_checks_the_overload_the_result_range_and_all_input_bits() {
    let ir = format!(
        "{}
declare i32 @llvm.ctpop.i32(i32)",
        body(
            "%p = tail call range(i32 0, 33) i32 @llvm.ctpop.i32(i32 %x)
        ret i32 %p"
        )
    );
    let s = scalar();
    let mut c = Checker::default();
    c.exclude("range", &bad(&ir, &s)).unwrap();
    c.feasible(&bad(&ir.replace("0, 33", "0, 32"), &s)).unwrap();
    assert!(decode(&ir.replace("@llvm.ctpop.i32", "@llvm.ctpop.i64"), &s).is_err());
    assert!(decode(&ir.replace("declare i32", "declare i8"), &s).is_err());
    let got = decode(&ir, &s).unwrap().remove(0).value;
    let input = &s.args()[0];
    let expected = (0..32).fold(Bv::lit(32, 0), |sum, i| {
        sum.add(&input.extract(i, i).zext(32))
    });
    c.exclude("population", &expected.ne(&got)).unwrap();
    let two_or_more = got.uge(&Bv::lit(32, 2));
    let masked = input.and(&input.sub(&Bv::lit(32, 1)));
    c.exclude(
        "bit mask equivalence",
        &two_or_more.ne(&masked.ne(&Bv::lit(32, 0))),
    )
    .unwrap();
}

fn transfer_ir(op: &str, dest: &str, src: &str, count: &str) -> String {
    format!(
        "declare void @llvm.{op}.p0.p0.i64(ptr, ptr, i64, i1)
    define i32 @f(ptr %a, i64 %n, ptr %b, i64 %m) {{
    entry:
    %next = getelementptr inbounds i8, ptr %a, i64 1
    call void @llvm.{op}.p0.p0.i64(ptr {dest}, ptr {src}, i64 {count}, i1 false)
    ret i32 0
    }}"
    )
}

#[test]
fn slice_memmove_reads_a_snapshot_and_memcpy_requires_separation() {
    let sig = slices(true);
    let args = [128, 4, 256, 4].map(|n| Bv::lit(64, n));
    let run = |text: &str| {
        lift(text, &sig, &args, Target::Aarch64, true)
            .unwrap()
            .remove(0)
            .state
    };
    let mut checker = Checker::default();
    let read = |m: &Mem, a| m.load(&Bv::lit(64, a), 8);
    let before = Mem::input();
    // The same test covers the two directions of partial overlap. A
    // sequential read/write loop would repeat the leading or trailing byte.
    for (dst, src, d, s) in [("%next", "%a", 129, 128), ("%a", "%next", 128, 129)] {
        let ir = transfer_ir("memmove", dst, src, "3");
        let moved = run(&ir);
        assert_eq!(moved.mem.writes.len(), 3);
        let mut wrong = moved.bad.clone();
        for i in 127..=132 {
            let origin = if (d..d + 3).contains(&i) {
                s + (i - d)
            } else {
                i
            };
            wrong = wrong.or(&read(&moved.mem, i).ne(&read(&before, origin)));
        }
        checker.exclude("overlapping memmove", &wrong).unwrap();
        checker
            .feasible(&run(&ir.replace("memmove", "memcpy")).bad)
            .unwrap();
        checker
            .feasible(&run(&transfer_ir("memmove", dst, src, "4")).bad)
            .unwrap();
    }
    let copied = run(&transfer_ir("memcpy", "%a", "%b", "4"));
    assert_eq!(copied.mem.writes.len(), 4);
    let wrong = copied
        .bad
        .or(&copied.mem.load(&args[0], 32).ne(&before.load(&args[2], 32)));
    checker.exclude("disjoint memcpy", &wrong).unwrap();
    checker
        .feasible(&run(&transfer_ir("memcpy", "%a", "%b", "5")).bad)
        .unwrap();
    let zero = run(&transfer_ir("memmove", "%a", "%b", "0"));
    assert!(zero.mem.writes.is_empty());
    checker.exclude("empty transfer", &zero.bad).unwrap();
    // An alignment promise still applies even to an empty transfer.
    checker
        .feasible(&run(&transfer_ir("memmove", "align 2 %next", "%b", "0")).bad)
        .unwrap();
}

#[test]
fn transfer_declarations_and_memory_effects_are_checked() {
    let sig = slices(true);
    let call = transfer_ir("memcpy", "%a", "%b", "2");
    let signature = "ptr, ptr, i64, i1)";
    for (op, attrs) in [
        (
            "memcpy",
            "ptr noalias writeonly captures(none), ptr noalias readonly captures(none)",
        ),
        (
            "memcpy",
            "ptr noalias nocapture writeonly, ptr noalias nocapture readonly",
        ),
        (
            "memmove",
            "ptr writeonly captures(none), ptr readonly captures(none)",
        ),
        ("memmove", "ptr nocapture writeonly, ptr nocapture readonly"),
    ] {
        let ir = call
            .replace("memcpy", op)
            .replace(signature, &format!("{attrs}, i64, i1 immarg) #0"))
            + "\nattributes #0 = { nocallback nofree nounwind willreturn memory(argmem: readwrite) }";
        assert_eq!(decode(&ir, &sig).unwrap()[0].state.mem.writes.len(), 2);
        assert!(decode(&ir.replace("readwrite", "read"), &sig).is_err());
        assert!(decode(&ir.replace("writeonly", "writeonly nonnull"), &sig).is_err());
    }
    for ir in [
        call.replace("i1 false", "i1 true"),
        call.replace("i64 2,", "i64 %n,"),
        call.replace("i64 2,", "i64 17,"),
        call.replace("ptr %a, ptr %b", "ptr %b, ptr %a"),
        call.replace("ptr %a, ptr %b", "ptr readonly %a, ptr %b"),
        call.replace("ptr %a, ptr %b", "ptr %a, ptr writeonly %b"),
    ] {
        assert!(decode(&ir, &sig).is_err(), "{ir}");
    }
}

#[test]
fn empty_memcpy_inside_a_stack_cell_retains_that_value() {
    let ir = body(
        "%p = alloca [4 x i8], align 4
        store i32 %x, ptr %p, align 4
        %inside = getelementptr inbounds i8, ptr %p, i64 2
        call void @llvm.memcpy.p0.p0.i64(ptr %inside, ptr %p, i64 0, i1 false)
        %v = load i32, ptr %p, align 4
        ret i32 %v",
    ) + "\ndeclare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)";
    let sig = scalar();
    let exit = decode(&ir, &sig).unwrap().remove(0);
    Checker::default()
        .exclude(
            "empty memcpy",
            &exit.state.bad.or(&exit.value.ne(&sig.args()[0])),
        )
        .unwrap();
}

#[test]
fn helper_pointer_permissions_do_not_leak_through_caller_stack_cells() {
    let caller = body(
        "%a = alloca [4 x i8], align 4
        %b = alloca [8 x i8], align 8
        store i32 %x, ptr %a, align 4
        store ptr %a, ptr %b, align 8
        %r = call i32 @helper(ptr %b)
        ret i32 %r",
    );
    let helper = |instructions: &str| {
        format!(
            "{caller}
define internal i32 @helper(ptr %p) #0 {{
entry:
    {instructions}
    ret i32 %v
}}
attributes #0 = {{ memory(argmem: read) }}"
        )
    };
    let direct =
        helper("%v = load i32, ptr %p, align 4").replace("@helper(ptr %b)", "@helper(ptr %a)");
    assert_eq!(
        decode(&direct, &scalar()).unwrap()[0].value,
        scalar().args()[0]
    );
    let indirect = helper(
        "%q = load ptr, ptr %p, align 8
    %v = load i32, ptr %q, align 4",
    );
    let copied = format!("{}
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg)",
        helper("%copy = alloca [8 x i8], align 8
    call void @llvm.memcpy.p0.p0.i64(ptr %copy, ptr %p, i64 8, i1 false)
    %q = load ptr, ptr %copy, align 8
    %v = load i32, ptr %q, align 4"));
    let forwarded = format!(
        "{}
define internal i32 @read(ptr %r) {{
entry:
    %x = load i32, ptr %r, align 4
    ret i32 %x
}}",
        helper(
            "%q = load ptr, ptr %p, align 8
    %v = call i32 @read(ptr %q)"
        )
    );
    for ir in [indirect, copied, forwarded] {
        let error = decode(&ir, &scalar()).unwrap_err();
        assert!(error.contains("memory attribute violation"), "{error}");
    }
}

fn scalar_call_ir(name: &str, params: &str, args: &str) -> String {
    let instr = format!("%v = tail call i32 @llvm.{name}.i32({args})\nret i32 %v");
    format!("{}\ndeclare i32 @llvm.{name}.i32({params})", body(&instr))
}

#[test]
fn abs_minimum_depends_on_the_immarg_and_saturation_clamps() {
    let s = scalar();
    let x = &s.args()[0];
    let mut c = Checker::default();
    let ir = scalar_call_ir("abs", "i32, i1 immarg", "i32 %x, i1 false");
    let value = |ir: &str| decode(ir, &s).unwrap().remove(0).value;
    c.exclude("wrapping minimum", &bad(&ir, &s)).unwrap();
    let min = x.eqv(&Bv::lit(32, 1 << 31));
    c.exclude("abs minimum", &min.and(&value(&ir).ne(x)))
        .unwrap();
    let poison = bad(&ir.replace("i1 false", "i1 true"), &s);
    c.exclude("exact abs poison", &poison.ne(&min)).unwrap();
    c.feasible(&poison).unwrap();
    for invalid in [
        ir.replace("immarg", "noundef"),
        ir.replace("i1 false", "i32 0"),
        ir.replace("@llvm.abs.i32", "@llvm.abs.i032"),
        ir.replace("%v = ", "%p = icmp eq i32 %x, 0\n%v = ")
            .replace("i1 false", "i1 %p"),
        format!(
            "{ir} #0\nattributes #0 = {{ nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }}"
        ),
    ] {
        assert!(decode(&invalid, &s).is_err(), "{invalid}");
    }
    for (op, expected) in [
        ("usub.sat", x.zext(33).sub(&Bv::lit(33, 9))),
        ("uadd.sat", x.zext(33).add(&Bv::lit(33, 9))),
    ] {
        let ir = scalar_call_ir(op, "i32, i32", "i32 %x, i32 9");
        let edge = Bv::lit(32, if op == "usub.sat" { 0 } else { u32::MAX.into() });
        let clamped = expected.extract(32, 32).ite(&edge, &expected.trunc(32));
        c.exclude(op, &value(&ir).ne(&clamped)).unwrap();
        c.feasible(&value(&ir).ne(&expected.trunc(32))).unwrap();
    }
}

#[test]
fn funnel_shifts_read_both_words_and_reduce_counts_modulo_the_width() {
    let s = scalar();
    let x = &s.args()[0];
    let b = Bv::lit(32, 0x12345678);
    let joined = x.concat(&b);
    let mut c = Checker::default();
    for (op, left) in [("fshl", true), ("fshr", false)] {
        for count in [0, 1, 31, 32, 33, 255] {
            let ir = scalar_call_ir(
                op,
                "i32, i32, i32",
                &format!("i32 %x, i32 305419896, i32 {count}"),
            );
            let got = decode(&ir, &s).unwrap().remove(0).value;
            let lo = if left { 32 - (count % 32) } else { count % 32 };
            c.exclude(op, &got.ne(&joined.extract(lo + 31, lo)))
                .unwrap();
        }
        let ir = scalar_call_ir(op, "i32, i32, i32", "i32 %x, i32 0, i32 8");
        for invalid in [
            ir.replace(", i32 8", ", i16 8"),
            ir.replace(", i32 8", ""),
            ir.replace("i32, i32, i32", "i32, i32, i32 noundef"),
        ] {
            assert!(decode(&invalid, &s).is_err(), "{invalid}");
        }
    }
}

#[test]
fn byte_swap_permutations_preserve_every_bit() {
    let mut c = Checker::default();
    for w in [16, 32, 64] {
        let x = Bv::var(w, "x");
        let y = x.swap_bytes();
        for i in 0..w / 8 {
            let src = i * 8;
            let dst = w - src - 8;
            c.exclude(
                "swap bytes",
                &x.extract(src + 7, src).ne(&y.extract(dst + 7, dst)),
            )
            .unwrap();
        }
    }
    let ir = scalar_call_ir("bswap", "i32", "i32 %x");
    for invalid in [
        ir.replace("bswap.i32", "bswap.i8"),
        ir.replace("bswap.i32", "bswap.i64"),
        ir.replace("bswap.i32(i32 %x)", "bswap.i32(i32 %x, i32 0)"),
    ] {
        assert!(decode(&invalid, &scalar()).is_err());
    }
}

#[test]
fn assume_bundles_are_checked_even_when_their_values_are_unused() {
    let s = slices(true);
    let input = |base, size, count| {
        [
            Bv::lit(64, base),
            Bv::lit(64, size),
            Bv::lit(64, 256),
            Bv::lit(64, count),
        ]
    };
    let ir = r#"declare void @llvm.assume(i1 noundef)
define i32 @f(ptr noalias dereferenceable(4) %a, i64 %n, ptr %b, i64 %m) {
entry:
  %p = getelementptr inbounds i32, ptr %a, i32 1
  %q = getelementptr inbounds [8 x i8], ptr %p, i64 0, i32 -4
  call void @llvm.assume(i1 true) [ "align"(ptr %p, i64 8, i64 4), "dereferenceable"(ptr %q, i64 %m), "nonnull"(ptr %p), "noundef"(i64 %m) ]
  %v = load i32, ptr %q, align 1
  ret i32 %v
}"#;
    let run = |text: &str, args: &[Bv]| {
        let exit = lift(text, &s, args, Target::Aarch64, true)
            .unwrap()
            .remove(0);
        assert!(exit.state.incomplete.is_none());
        exit.state
            .bad
            .or(&exit.value.ne(&Mem::input().load(&args[0], 32)))
    };
    let mut c = Checker::default();
    let good = input(128, 4, 4);
    c.exclude("aligned base and one-past pointer", &run(ir, &good))
        .unwrap();
    let actual = s.args();
    let start = actual[0].and(&Bv::lit(64, 7)).eqv(&Bv::lit(64, 0));
    let fits = actual[1]
        .uge(&Bv::lit(64, 4))
        .and(&actual[3].ule(&actual[1]));
    let wrong = run(ir, &actual).ne(&fits.and(&start).not());
    c.exclude(
        "exact domain for align, n and m",
        &s.valid(&actual).and(&wrong),
    )
    .unwrap();
    for (text, args) in [
        (ir.to_owned(), input(132, 4, 4)),
        (ir.to_owned(), input(128, 4, 5)),
        (ir.replace("i64 8, i64 4", "i64 8, i64 0"), good.clone()),
        (ir.replace("i64 8, i64 4", "i64 0, i64 4"), good.clone()),
        (ir.replace("i64 8, i64 4", "i64 3, i64 4"), good.clone()),
        (
            ir.replace("dereferenceable(4)", "dereferenceable(5)"),
            good.clone(),
        ),
        (
            ir.replace("ptr %b,", "ptr dereferenceable_or_null(5) %b,"),
            good.clone(),
        ),
        (
            ir.replace("\"noundef\"(i64 %m)", "\"noundef\"(i64 poison)"),
            good.clone(),
        ),
    ] {
        c.feasible(&run(&text, &args)).unwrap();
    }
    for invalid in [
        ir.replace("noalias", "noalias readnone"),
        ir.replace("dereferenceable(4)", "dereferenceable(0)"),
        ir.replace(
            "dereferenceable(4)",
            "dereferenceable(4) dereferenceable(4)",
        ),
        ir.replace(
            "\"nonnull\"(ptr %p)",
            "\"separate_storage\"(ptr %p, ptr %b)",
        ),
        ir.replace("i1 true", "i1 false"),
        ir.replace("i64 8,", "i8 8,"),
        ir.replace("i64 4)", "i32 4)"),
        ir.replace("i64 0, i32 -4", "i64 1, i32 -12"),
    ] {
        assert!(decode(&invalid, &s).is_err(), "{invalid}");
    }
}

#[test]
fn scaled_gep_requires_every_nowrap_claim_before_dereferencing() {
    let s = slices(false);
    let args = [
        Bv::lit(64, 100),
        Bv::lit(64, 16),
        Bv::lit(64, 200),
        Bv::lit(64, 1),
    ];
    let ir = "define i32 @f(ptr %a, i64 %n, ptr %b, i64 %m) {
entry:
  %p = getelementptr inbounds i64, ptr %a, i64 2
  %q = getelementptr inbounds i32, ptr %p, i8 -1
  %v = load i32, ptr %q, align 4
  ret i32 %v
}";
    let run = |text: &str| {
        lift(text, &s, &args, Target::Aarch64, true)
            .unwrap()
            .remove(0)
    };
    let mut c = Checker::default();
    for form in ["inbounds i64", "nusw i64", "inbounds nuw [8 x i8]"] {
        let e = run(&ir.replace("inbounds i64", form));
        let expected = Mem::input().load(&Bv::lit(64, 112), 32);
        c.exclude(
            "signed negative index",
            &e.state.bad.or(&e.value.ne(&expected)),
        )
        .unwrap();
    }
    // All three oversized indices multiply to the same low byte offset.
    // Positive 2^61, -2^61 and the highest bit each lose high bits.
    for k in [
        "2305843009213693954",
        "-2305843009213693950",
        "-9223372036854775806",
    ] {
        let text = ir.replace("i64 2", &format!("i64 {k}"));
        c.feasible(&run(&text).state.bad).unwrap();
        c.exclude(
            "unflagged offset wrap",
            &run(&text.replacen("inbounds ", "", 1)).state.bad,
        )
        .unwrap();
    }
    c.feasible(
        &run(&ir.replace("inbounds i32", "inbounds nuw i32"))
            .state
            .bad,
    )
    .unwrap();
    c.feasible(
        &run(&ir.replace("i64 2", "i64 3").replace("i8 -1", "i8 -3"))
            .state
            .bad,
    )
    .unwrap();
}

#[test]
fn local_array_requires_a_live_initialized_byte_for_each_index() {
    let text = body(
        "%data = alloca [2 x i8], align 1
  store i8 83, ptr %data, align 1
  %second = getelementptr i8, ptr %data, i64 1
  store i8 27, ptr %second, align 1
  %p = getelementptr [1 x i8], ptr %data, i32 %x
  %v = load i8, ptr %p, align 1
  %r = zext i8 %v to i32
  ret i32 %r",
    );
    let sig = scalar();
    let x = sig.args()[0].clone();
    let mut c = Checker::default();
    for (ir, limit) in [
        (text.clone(), 2),
        (text.replace("store i8 27, ptr %second, align 1", ""), 1),
    ] {
        let row = decode(&ir, &sig).unwrap().remove(0);
        assert!(row.state.incomplete.is_none());
        let outside = x.uge(&Bv::lit(32, limit));
        let expected = x
            .eqv(&Bv::lit(32, 0))
            .ite(&Bv::lit(32, 83), &Bv::lit(32, 27));
        c.exclude(
            "initialized indices only",
            &row.state
                .bad
                .ne(&outside)
                .or(&outside.not().and(&row.value.ne(&expected))),
        )
        .unwrap();
        assert!(row.state.mem.writes.is_empty());
    }
    for ir in [
        text.replace("ptr %p, align 1", "ptr %p, align 4"),
        text.replace("load i8", "load volatile i8"),
        text.replace("%v = load", "store i8 3, ptr %p, align 1\n  %v = load"),
    ] {
        assert!(decode(&ir, &sig).is_err());
    }
}

#[test]
fn vector_assumptions_keep_the_checked_cursor_run() {
    // Each 'or disjoint' must contribute exactly its own poison guard
    // and one non-null check. Duplicating either used to hide the full
    // cursor run and exhaust the native case budget on Linux.
    let mut ir = String::from(
        "declare void @llvm.assume(i1 noundef)\ndefine i32 @f(ptr noalias nonnull %base, i64 %n, ptr %b, i64 %cursor) {\nentry:\n",
    );
    for i in 1..32 {
        ir += &format!(
            "  %i{i} = or disjoint i64 %cursor, {i}\n  %p{i} = getelementptr i8, ptr %base, i64 %i{i}\n  call void @llvm.assume(i1 true) [ \"nonnull\"(ptr %p{i}) ]\n"
        );
    }
    ir.push_str("  ret i32 0\n}");
    let s = slices(true);
    let row = decode(&ir, &s).unwrap().remove(0);
    assert!(row.state.incomplete.is_none());
    let source = super::super::native_cert::render_proof(&row.state.bad, true).unwrap();
    assert!(
        source
            .main
            .contains("from tv.TranslationValidation use cursor_fault")
    );
    assert!(source.main.contains(" || cursor_fault x"));
    assert!(source.main.contains(" 5)"));
    let mut c = Checker::default();
    let args = s.args();
    let mask = Bv::lit(64, 31);
    let aligned = args[3].and(&mask).eqv(&Bv::lit(64, 0));
    let nowrap = args[0]
        .add(&args[3])
        .ule(&Bv::lit(64, (u64::MAX - 31) as u128));
    c.exclude(
        "exact vector nonnull and poison",
        &s.valid(&args)
            .and(&row.state.bad.ne(&aligned.and(&nowrap).not())),
    )
    .unwrap();
}

#[test]
fn void_and_boolean_results_have_different_abis() {
    let unit = Sig { ret: 0, ..scalar() };
    let pred = Sig { ret: 1, ..scalar() };
    let text = "define void @f(i32 %x) {\nentry:\n  ret void\n}";
    let input = "define zeroext i1 @f(i32 %x) {\nentry:\n  ret i1 false\n}";
    assert_eq!(decode(text, &unit).unwrap()[0].value, Bv::bool(false));
    assert!(decode(input, &pred).is_ok());
    assert!(decode(text, &pred).is_err());
    assert!(decode(input, &unit).is_err());
    assert!(decode(&text.replace("define void", "define zeroext void"), &unit).is_err());
    assert!(decode(&text.replace("ret void", "ret i1 false"), &unit).is_err());
}

#[test]
fn load_range_is_a_union_and_noundef_is_immediate() {
    let ir = format!(
        "{}
!0 = !{{i32 -3, i32 2, i32 4, i32 7}}
!1 = !{{}}",
        body(
            "%a = alloca [4 x i8], align 4
              store i32 %x, ptr %a, align 4
              %y = load i32, ptr %a, align 4, !range !0
              ret i32 %y"
        )
    );
    let s = scalar();
    let x = &s.args()[0];
    let valid = x
        .sge(&Bv::lit(32, (-3i32) as u128))
        .and(&x.slt(&Bv::lit(32, 2)))
        .or(&x.uge(&Bv::lit(32, 4)).and(&x.ult(&Bv::lit(32, 7))));
    let mut checker = Checker::default();
    let error = bad(&ir, &s);
    checker.feasible(&error).unwrap();
    checker
        .exclude("union of two ranges", &error.ne(&valid.not()))
        .unwrap();
    let dead = ir.replace("ret i32 %y", "ret i32 %x");
    checker.exclude("unused poison", &bad(&dead, &s)).unwrap();
    for order in ["!range !0, !noundef !1", "!noundef !1, !range !0"] {
        let eager = dead.replace("align 4, !range !0", order);
        checker
            .exclude("load noundef", &bad(&eager, &s).ne(&error))
            .unwrap();
    }
    for invalid in [
        "i32 0, i32 0",
        "i32 1",
        "i32 1, i16 2",
        "i32 1, i32 2, i32 2, i32 3",
        "i32 1, i32 5, i32 3, i32 7",
        "i32 5, i32 6, i32 -3, i32 -2",
        "i32 -100, i32 0, i32 1, i32 -98",
        "i32 -5, i32 -8, i32 0, i32 3",
    ] {
        assert!(
            decode(&ir.replace("i32 -3, i32 2, i32 4, i32 7", invalid), &s).is_err(),
            "{invalid}"
        );
    }
    for bogus in [
        "!range !1",
        "!range !3",
        "!noundef !0",
        "!alias.scope !1",
        "!range !0, !range !0",
    ] {
        assert!(
            decode(&ir.replace("!range !0", bogus), &s).is_err(),
            "{bogus}"
        );
    }
    assert!(decode(&format!("{ir}\n!0 = !{{i32 -6, i32 2}}"), &s).is_err());
    assert!(decode(&ir.replace("%a, align 4\n", "%a, align 4, !range !0\n"), &s).is_err());
}

#[test]
fn range_on_one_vector_lane_poisons_only_that_lane() {
    let ir = format!(
        "{}
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>)
!0 = !{{i32 0, i32 5}}",
        body(
            "%a = alloca [16 x i8], align 16
              store <4 x i32> <i32 1, i32 2, i32 3, i32 5>, ptr %a, align 16
              %v = load <4 x i32>, ptr %a, align 16, !range !0
              %w = insertelement <4 x i32> %v, i32 4, i64 3
              %sum = call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %w)
              ret i32 %sum"
        )
    );
    let s = scalar();
    let exit = decode(&ir, &s).unwrap().remove(0);
    let mut checker = Checker::default();
    checker
        .exclude(
            "replaced poisoned lane",
            &exit.state.bad.or(&exit.value.ne(&Bv::lit(32, 10))),
        )
        .unwrap();
    checker
        .feasible(&bad(&ir.replace("i64 3", "i64 2"), &s))
        .unwrap();
    checker
        .feasible(&bad(
            &format!(
                "{}\n!2 = !{{}}",
                ir.replace("!range !0", "!range !0, !noundef !2")
            ),
            &s,
        ))
        .unwrap();
}

#[test]
fn call_range_cannot_replace_the_actual_result() {
    let ir = format!(
        "{}
define internal i32 @identity(i32 %a) {{
entry:
  ret i32 %a
}}
!0 = !{{i32 0, i32 16}}",
        body(
            "%masked = and i32 %x, 15
              %y = call i32 @identity(i32 %masked), !range !0
              ret i32 %y"
        )
    );
    let s = scalar();
    let mut checker = Checker::default();
    let result = decode(&ir, &s).unwrap().remove(0);
    let expected = s.args()[0].and(&Bv::lit(32, 15));
    checker
        .exclude(
            "call with valid range",
            &result.state.bad.or(&result.value.ne(&expected)),
        )
        .unwrap();
    let tightened = ir.replace("i32 16", "i32 15");
    checker.feasible(&bad(&tightened, &s)).unwrap();
    let intrinsic = format!(
        "{}\ndeclare i32 @llvm.ctpop.i32(i32)",
        body("%y = tail call i32 @llvm.ctpop.i32(i32 %x), !range !0\nret i32 %y")
    );
    checker
        .exclude(
            "ctpop range",
            &bad(&format!("{intrinsic}\n!0 = !{{i32 0, i32 33}}"), &s),
        )
        .unwrap();
    checker
        .feasible(&bad(&format!("{intrinsic}\n!0 = !{{i32 0, i32 32}}"), &s))
        .unwrap();
}

#[test]
fn overflow_tuples_match_mathematical_results_on_both_sides_of_each_boundary() {
    let mut checker = Checker::default();
    for w in [8, 16, 32, 64] {
        let modulus = 1u128 << w;
        let sign = modulus / 2;
        let edges = [0, 1, 2, sign - 1, sign, sign + 1, modulus - 1];
        let signed = |x: u128| (x ^ sign) as i128 - sign as i128;
        for op in ["add", "sub", "mul"] {
            let mut mismatch = Bv::bool(false);
            for x in edges {
                for y in edges {
                    let result = match op {
                        "add" => x + y,
                        "sub" => x.wrapping_sub(y),
                        _ => x * y,
                    };
                    let exact = match op {
                        "add" => signed(x) + signed(y),
                        "sub" => signed(x) - signed(y),
                        _ => signed(x) * signed(y),
                    };
                    for (prefix, overflow) in [
                        ("s", !(-(sign as i128)..sign as i128).contains(&exact)),
                        ("u", result >= modulus),
                    ] {
                        let args = [x, y].map(|n| Val::scalar(Bv::lit(w, n)));
                        let name = format!("@llvm.{prefix}{op}.with.overflow.i{w}");
                        let Val::Overflow(low, flag) =
                            intrinsic(&name, &args, Ty::Overflow(w)).unwrap()
                        else {
                            panic!("lost the overflow tuple");
                        };
                        mismatch = mismatch
                            .or(&low.ok.and(&flag.ok).not())
                            .or(&low.x.ne(&Bv::lit(w, result % modulus)))
                            .or(&flag.x.ne(&Bv::bool(overflow)));
                    }
                }
            }
            checker.exclude(&format!("{op} i{w}"), &mismatch).unwrap();
        }
    }
}

#[test]
fn overflow_requires_the_exact_declaration_and_propagates_poison_to_both_fields() {
    let sig = scalar();
    let valid = format!(
        "declare {{ i32, i1 }} @llvm.ssub.with.overflow.i32(i32, i32)\n{}",
        body(
            "%a = call {i32, i1} @llvm.ssub.with.overflow.i32(i32 %x, i32 1)
              %r = extractvalue {i32, i1} %a, 0
              ret i32 %r"
        )
    );
    let flag = valid.replace(
        "%r = extractvalue {i32, i1} %a, 0",
        "%b = extractvalue {i32, i1} %a, 1\n%r = zext i1 %b to i32",
    );
    let mut checker = Checker::default();
    for ir in [&valid, &flag] {
        checker.exclude("wrapping pair", &bad(ir, &sig)).unwrap();
        checker
            .feasible(&bad(
                &ir.replace("i32 %x, i32 1", "i32 %x, i32 poison"),
                &sig,
            ))
            .unwrap();
    }
    for invalid in [
        valid.replace("i32, i32)", "i32, i64)"),
        valid.replace("i32, i1 }", "i32, i8 }"),
        valid.replace("overflow.i32", "overflow.i64"),
        valid.replace("overflow.i32", "overflow.i32.extra"),
        valid.replace("ssub", "sdiv"),
        valid.replace("%a, 0", "%a, 2"),
        valid.replace("i32 %x, i32 1", "i32 %x, i8 1"),
    ] {
        assert!(decode(&invalid, &sig).is_err(), "{invalid}");
    }
}

#[test]
fn a_private_result_returns_only_the_bytes_written_on_that_path() {
    let sig = scalar();
    let caller = body(
        "%out = alloca [8 x i8], align 8
         store i32 99, ptr %out, align 4
         call void @helper(ptr %out, i32 %x)
         %r = load i32, ptr %out, align 4
         ret i32 %r",
    );
    let helper = |instructions: &str| {
        format!(
            "{caller}
define internal void @helper(ptr %out, i32 %arg) {{
entry:
    {instructions}
    ret void
}}"
        )
    };
    let store = "store i32 %arg, ptr %out, align 4";
    let direct = helper(store);
    let nested = format!(
        "{}
define internal void @write(ptr %s, i32 %v) {{
entry:
    store i32 %v, ptr %s, align 4
    ret void
}}",
        helper("call void @write(ptr %out, i32 %arg)")
    );
    for text in [&direct, &nested] {
        let exits = decode(text, &sig).unwrap();
        assert_eq!(exits.len(), 1);
        assert_eq!(exits[0].value, sig.args()[0]);
    }
    let split = helper(
        "%yes = icmp eq i32 %arg, 0
         br i1 %yes, label %replace, label %leave
         replace:
         store i32 %arg, ptr %out, align 4
         ret void
         leave:",
    );
    let exits = decode(&split, &sig).unwrap();
    assert_eq!(exits.len(), 2);
    let zero = Bv::lit(32, 0);
    let expected = sig.args()[0].eqv(&zero).ite(&zero, &Bv::lit(32, 99));
    let mut checker = Checker::default();
    for exit in exits {
        checker
            .exclude(
                "path-specific return slot",
                &exit
                    .state
                    .path
                    .and(&exit.value.ne(&expected).or(&exit.state.bad)),
            )
            .unwrap();
    }
    for invalid in [
        direct.replace("ptr %out, i32 %arg)", "ptr readonly %out, i32 %arg)"),
        direct.replace(
            "call void @helper(ptr %out",
            "call void @helper(ptr readonly %out",
        ),
        nested.replace(
            "@helper(ptr %out, i32 %arg)",
            "@helper(ptr readonly %out, i32 %arg)",
        ),
        direct.replace("align 4\n    ret void", "align 16\n    ret void"),
        helper("%p = getelementptr i8, ptr %out, i64 6\nstore i32 %arg, ptr %p, align 1"),
        helper("store i8 1, ptr %out, align 1"),
        helper("%local = alloca [1 x i8], align 1\nstore ptr %local, ptr %out, align 8"),
        helper("store ptr %out, ptr %out, align 8"),
        format!(
            "{}\ndeclare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)",
            helper(
                "%slot = alloca [8 x i8], align 8
                    store ptr %slot, ptr %slot, align 8
                    call void @llvm.memcpy.p0.p0.i64(ptr %out, ptr %slot, i64 8, i1 false)"
            )
        ),
        format!(
            "{}\ndeclare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture)",
            helper("call void @llvm.lifetime.end.p0(i64 8, ptr %out)")
        ),
    ] {
        assert!(decode(&invalid, &sig).is_err(), "{invalid}");
    }
}
