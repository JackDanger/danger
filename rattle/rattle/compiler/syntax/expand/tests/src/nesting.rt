// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name, Span};
use expansion::{Conditions, Configuration, Error, Expander, Macro, Scope, Tests};
use limits::{DEFAULT_MACRO_DEPTH, EffortConfig, Limit};
use syntax::{Input, Origin};

/// Every path names the same macro.
#[derive(Drop)]
struct Only<'m> {
    rules: &'m Macro,
    configuration: &'m Configuration,
}

impl<'m> Scope<'m> for Only<'m> {
    fn move_to(&mut self, _call: Span) {}

    fn find(&mut self, _path: Vec<(Name, Origin)>) -> Option<&'m Macro> {
        Some(self.rules)
    }

    fn macros_from(&self, _name: &str, _is_marked: bool) -> Vec<String> {
        Vec::new()
    }

    fn answer(&self, _question: &expansion::Question) -> Result<String, Error> {
        Err(Error::NeedsSource)
    }

    fn conditions(&self) -> Conditions<'m> {
        Conditions {
            configuration: self.configuration,
            allows_any: true,
        }
    }
}

/// The tokens that `m!` writes as items, with one space between them. A fragment's bracket is a `|`.
fn expand(rules: &str, arguments: &str) -> Result<String, Error> {
    let rules = Macro::new(ItemId::root("test"), Input::source(rules), false)?;
    let configuration = Configuration::without_features(Tests::Erased);
    let text = format!("m! {{ {arguments} }}");
    let file = syntax::parse_file(&text);
    let calls = file.items().get(0).expect("it is there").calls();
    match Expander::item(
        &mut Only {
            rules: &rules,
            configuration: &configuration,
        },
        file.input(),
        syntax::TokenBuf::new(),
        0,
        &calls,
        &EffortConfig::default(),
    ) {
        Ok((expanded, _)) => {
            let mut words = Vec::new();
            for text in expanded.file().input().texts() {
                words.push(if text == " " { "|" } else { text });
            }
            words.retain(|word| *word != "\n");
            Ok(words.join(" "))
        }
        Err((_, error)) => Err(error),
    }
}

fn nested(open: &str, inner: &str, close: &str, depth: usize) -> String {
    format!("{}{inner}{}", open.repeat(depth), close.repeat(depth))
}

#[test]
fn a_matcher_nests_deeply() {
    let depth = 100_000;
    let matcher = nested("$( a ", "$name:ident", " )?", depth);
    let rules = format!("{{ ({matcher}) => {{ struct S; }} }}");
    let arguments = format!("{} b", "a ".repeat(depth));
    assert_eq!(expand(&rules, &arguments), Ok("struct S ;".to_string()));
}

#[test]
fn a_built_in_macro_finds_a_deep_value() {
    let depth = 100_000;
    let matcher = nested("$( a ", "$name:ident", " )?", depth);
    let rules = format!(
        "{{ (start $($t:tt)*) => {{ type T = [u8; {{ m!($($t)*); }}]; }}; ({matcher}) => {{ builtin # stringify fmt }} }}"
    );
    let arguments = format!("start {} b", "a ".repeat(depth));
    assert_eq!(
        expand(&rules, &arguments),
        Ok("type T = [ u8 ; { \"b\" ; } ] ;".to_string())
    );
}

#[test]
fn a_body_nests_deeply() {
    // A repetition costs a step per token in it, so the limit on steps allows little more than this.
    let depth = 1_000;
    let matcher = nested("$( a ", "$($name:ident),*", " )?", depth);
    let body = nested("$( ", "$(struct $name);*", " )?", depth);
    let rules = format!("{{ ({matcher}) => {{ {body}; }} }}");
    let arguments = format!("{} B, C", "a ".repeat(depth));
    assert_eq!(
        expand(&rules, &arguments),
        Ok("struct B ; struct C ;".to_string())
    );
}

#[test]
fn calls_nest_up_to_the_limit() {
    let rules = "{ () => {}; (a $($rest:tt)*) => { struct A; m! { $($rest)* } struct B; } }";
    let depth = DEFAULT_MACRO_DEPTH - 1;
    let expected = nested("struct A ; ", "", "struct B ; ", depth);
    assert_eq!(
        expand(rules, &"a ".repeat(depth)),
        Ok(expected.trim_end().to_string())
    );
    assert_eq!(
        expand(rules, &"a ".repeat(depth + 1)),
        Err(Error::Reached(Limit::MacroDepth))
    );
}

#[test]
fn a_bound_in_parentheses_picks_no_other_rule() {
    let rules = "{ ($t:ty) => { struct Type; }; ($($rest:tt)*) => { struct Other; } }";
    for arguments in ["dyn (A)", "impl (A)", "dyn A + (B)", "my_dyn(A)"] {
        assert_eq!(expand(rules, arguments), Ok("struct Type ;".to_string()));
    }
    assert_eq!(expand(rules, "[A] (B)"), Ok("struct Other ;".to_string()));
}

#[test]
fn nothing_runs_on_after_a_statement() {
    let rules = "{ ($s:stmt, $t:tt) => { fn f() { $s $t } } }";
    for arguments in ["let a = b, (c)", "b, (c)"] {
        assert_eq!(expand(rules, arguments), Err(Error::UnsupportedInput));
    }
    for arguments in [";, a", "union U { a: u8 }, a", "m! {} + 1, a"] {
        assert!(expand(rules, arguments).is_err());
    }
    assert!(expand(rules, "let a = b, ;").is_ok());
    assert!(expand(rules, "struct A {}, (c)").is_ok());
}

#[test]
fn repetitions_follow_their_own_variables() {
    let rules =
        "{ ($($m:ident [$($a:ident)*] [$($b:ident)*])*) => { $(mod $m { $(type $a = ($m, $b);)* })* } }";
    assert_eq!(
        expand(rules, "x [A B] [C D] y [] []"),
        Ok("mod x { type A = ( x , C ) ; type B = ( x , D ) ; } mod y { }".to_string())
    );
    assert_eq!(
        expand(rules, "x [A] [C] y [A] []"),
        Err(Error::MismatchedRepetition)
    );
}

#[test]
fn a_macro_writes_calls_in_any_position() {
    let rules =
        "{ (start $p:path) => { a::m!(item); const A: m<u8>!(A) = { let m![A] = (m!(A)); $p! { A } }; }; (item) => { struct S; }; ($a:ident) => { $a } }";
    assert_eq!(
        expand(rules, "start m"),
        Ok("struct S ; const A : | A | = { let | A | = ( | A | ) ; A } ;".to_string())
    );
}

#[test]
fn a_comment_in_a_claim_hides_no_item() {
    let rules =
        "{ () => { prove! {\n -- {{\n } } } #![total] m! { () => { prove! {\n -- }}\n } } }";
    assert_eq!(expand(rules, ""), Err(Error::UnbalancedBrackets));
}

#[test]
fn a_variable_named_prove_starts_no_claim() {
    let rules = "{ ($prove:ident) => { $prove! { 1 } }; (1) => { struct One; } }";
    assert_eq!(expand(rules, "m"), Ok("struct One ;".to_string()));
}

#[test]
fn a_macro_takes_no_inner_mark() {
    let rules = "{ ($($any:tt)*) => {} }";
    assert_eq!(expand(rules, "#![total]"), Err(Error::TakesContract));
}
