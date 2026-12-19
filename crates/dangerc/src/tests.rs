use crate::ast::Only;
use crate::{lexer, model, native, parser, sema};

fn compile(source: &str) -> Result<(String, String), String> {
    let tokens = lexer::lex(source).map_err(|e| e.to_string())?;
    let program = parser::parse(tokens).map_err(|e| e.to_string())?;
    let native_program = program.for_build(Only::Native);
    sema::analyze(&native_program).map_err(|e| e.to_string())?;
    let mut model_program = program.for_build(Only::Model);
    model_program.apply_model(None).map_err(|e| e.to_string())?;
    let (symbols, infos) = sema::analyze(&model_program).map_err(|e| e.to_string())?;
    let model_rs = model::generate(&model_program, &symbols, &infos, "test").map_err(|e| e.to_string())?;
    Ok((native::generate(&native_program, "test"), model_rs))
}

fn rejected(source: &str) -> String {
    compile(source).expect_err("the program should be rejected")
}

#[test]
fn a_shared_atomic_read_outside_an_atomic_operation_is_rejected() {
    let error = rejected("shared x: u64 = 0;\nproc p { let y: u64 = x + 1; }");
    assert!(error.contains("shared `x` is used outside an atomic operation"), "{error}");
}

#[test]
fn shared_state_that_is_neither_atomic_nor_locked_is_rejected() {
    let error = rejected("shared v: Vec<u64> = Vec::new();\nproc p { }");
    assert!(error.contains("shared state must be an atomic"), "{error}");
}

#[test]
fn mutex_data_is_only_reachable_inside_its_lock() {
    let error = rejected("shared m: Mutex<u64> = 0;\nproc p { let y: u64 = *m; }");
    assert!(error.contains("protected by its lock"), "{error}");
    compile("shared m: Mutex<u64> = 0;\nproc p { lock m { *m += 1; } }").expect("access inside the lock is fine");
}

#[test]
fn ghost_state_may_not_flow_into_real_code() {
    let error = rejected("ghost g: u64 = 0;\nproc p { let y: u64 = g; }");
    assert!(error.contains("ghost `g` is used by real code"), "{error}");
}

#[test]
fn ghost_code_may_not_assign_real_variables() {
    let error = rejected("shared x: u64 = 0;\nproc p { let y: u64 = load x; ghost { y = 3; } }");
    assert!(error.contains("ghost code assigns real variable `y`"), "{error}");
}

#[test]
fn a_local_living_across_an_interleaving_point_needs_a_type() {
    let error = rejected("shared x: u64 = 0;\nproc p { let y = 1; store x = y; }");
    assert!(error.contains("`let y` needs a type"), "{error}");
}

#[test]
fn leaving_a_lock_block_early_is_rejected() {
    let error = rejected("shared m: Mutex<u64> = 0;\nproc p { loop { lock m { break; } } }");
    assert!(error.contains("may not leave a `lock` block"), "{error}");
}

#[test]
fn ghost_code_is_erased_from_the_native_build_and_kept_in_the_model() {
    let (native_rs, model_rs) =
        compile("shared x: u64 = 0;\nghost seen: u64 = 0;\nproc p { store x = 1; ghost { seen += 1; } }").unwrap();
    assert!(!native_rs.contains("seen"), "native build mentions ghost state:\n{native_rs}");
    assert!(model_rs.contains("seen"), "model build lost ghost state");
}

#[test]
fn every_atomic_operation_begins_a_step_and_local_code_joins_it() {
    let (_, model_rs) = compile(
        "shared x: u64 = 0;\nproc p { let a: u64 = load x; let b: u64 = a + 1; store x = b; }",
    )
    .unwrap();
    let boundaries = model_rs.matches("if !__first { break 'run Status::Ran; }").count();
    assert_eq!(boundaries, 3, "entry, load and store should each start a step:\n{model_rs}");
}

#[test]
fn model_only_and_native_only_items_go_to_their_own_build() {
    let (native_rs, model_rs) = compile("#[model] const N: usize = 2;\n#[native] const N: usize = 64;\nproc p { }").unwrap();
    assert!(native_rs.contains("const N : usize = 64"), "{native_rs}");
    assert!(model_rs.contains("const N : usize = 2"), "{model_rs}");
}

#[test]
fn a_model_block_sets_constants_in_the_model_build_only() {
    let (native_rs, model_rs) = compile("const N: usize = 64;\nmodel { N = 2; }\nproc p { }").unwrap();
    assert!(native_rs.contains("const N : usize = 64"), "{native_rs}");
    assert!(model_rs.contains("const N : usize = 2"), "{model_rs}");
}

const MESSAGES: &str = "enum Msg { Ping, Pong }\n";

#[test]
fn a_message_no_arm_handles_is_a_failure_unless_deferred() {
    let source = format!("{MESSAGES}proc p daemon {{ receive {{ Msg::Ping => {{ }} defer Msg::Pong; }} }}");
    let (native_rs, model_rs) = compile(&source).unwrap();
    assert!(model_rs.contains("no arm handles"), "{model_rs}");
    assert!(native_rs.contains("Msg :: Pong => false"), "a deferred message must stay queued natively:\n{native_rs}");
}

#[test]
fn the_sender_of_a_message_in_an_unordered_mailbox_is_unknown() {
    let error = rejected(&format!("{MESSAGES}proc p mailbox(unordered) {{ receive {{ Msg::Ping from s => {{ }} }} }}"));
    assert!(error.contains("`from` needs the sender"), "{error}");
}

#[test]
fn message_loss_is_declared_by_the_receiver() {
    let error = rejected(&format!("{MESSAGES}proc p {{ send lossy Msg::Ping to p; }}"));
    assert!(error.contains("mailbox(lossy)"), "{error}");
}

#[test]
fn a_transition_may_not_read_process_state() {
    let error = rejected("shared x: u64 = 0;\nproc p { store x = 1; }\ntransition t: p[0].done();");
    assert!(error.contains("may read only shared and ghost state"), "{error}");
}

#[test]
fn forall_and_labels_are_sugar_for_iterators_and_label_methods() {
    let tokens = lexer::lex("forall n in node { !n.active } && w[0].at(cs)").unwrap();
    let rewritten = lexer::render(&crate::sugar::quantify(&tokens).unwrap());
    assert_eq!(rewritten, "( node ) . into_iter ( ) . all ( | n | { ! n . active } ) && w [ 0 ] . at_cs ( )");
}

#[test]
fn goto_must_end_its_block() {
    let error = rejected(&format!(
        "{MESSAGES}machine m daemon {{ start state A {{ on Msg::Ping => {{ goto B; send Msg::Pong to m; }} }} state B {{ }} }}"
    ));
    assert!(error.contains("must be the last statement"), "{error}");
}

#[test]
fn a_machine_needs_a_start_state() {
    let error = rejected(&format!("{MESSAGES}machine m {{ state A {{ on Msg::Ping => {{ }} }} }}"));
    assert!(error.contains("needs a `start state`"), "{error}");
}

#[test]
fn a_refinement_maps_every_spec_variable() {
    let error = rejected(
        "ghost g: u64 = 0;\nproc p { }\nspec S { var a: u64 = 0; var b: u64 = 0; action go() { a += 1; } }\nrefines S { a: g }",
    );
    assert!(error.contains("must map `b`"), "{error}");
}

#[test]
fn a_waiting_load_names_its_value() {
    let error = rejected("shared x: u64 = 0;\nproc p { load x until x > 0; }");
    assert!(error.contains("needs a name for the value"), "{error}");
}
