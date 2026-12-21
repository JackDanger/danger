// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::SourceFile;
use format::Error;

fn source(text: &str) -> SourceFile {
    SourceFile::new(String::from(text)).expect("it is small")
}

fn format_text(text: &str) -> Result<SourceFile, Error> {
    format::format(&source(text))
}

fn assert_layout(text: &str, expected: &str) {
    let once = format_text(text).expect("it formats");
    assert_eq!(once.as_str(), expected);

    let twice = format_text(expected).expect("it formats again");
    assert_eq!(twice.as_str(), expected);
}

#[test]
fn lays_out_the_hard_cases() {
    let messy = std::str::from_utf8(MESSY.as_bytes());
    let tidy = std::str::from_utf8(TIDY.as_bytes());
    assert_layout(messy.expect("it is text"), tidy.expect("it is text"));
}

#[test]
fn accepts_a_file_with_no_items() {
    assert_layout(" \n", "");
    assert_layout("\n  // Alone.", "// Alone.\n");
}

#[test]
fn keeps_the_text_of_an_import() {
    assert_layout("ghost{ from A  use b } ;", "ghost { from A  use b };\n");
}

#[test]
fn a_bound_in_parentheses_is_no_list() {
    assert_layout("trait A:(B) {}", "trait A: (B) {}\n");
}

#[test]
fn puts_no_comma_after_an_assigned_rest() {
    let text =
        "fn f() {\n    S {\n        first_field,\n        second_field,\n        ..\n    } = s;\n}\n";
    assert_layout(text, text);
}

#[test]
fn keeps_block_comments_and_raw_strings() {
    assert_layout(
        "/* a  /* \" */\n  } */ fn  f() {}",
        "/* a  /* \" */\n  } */\nfn f() {}\n",
    );
    assert_layout(
        "const A: B=(r\"\\\" ,br#\" \" ,\"#,1.); // \"",
        "const A: B = (r\"\\\", br#\" \" ,\"#, 1.); // \"\n",
    );
}

#[test]
fn accepts_deep_nesting() {
    let depth = 100_000;
    for (open, close) in [
        ("(", ")"),
        ("!", ""),
        ("|| ", ""),
        ("", "[0]"),
        ("", " + a"),
        ("", ".b()"),
    ] {
        let expression = format!("{}a + a{}", open.repeat(depth), close.repeat(depth));
        let once = format_text(&format!("fn f() {{ {expression} }}")).expect("it formats");
        assert_layout(once.as_str(), once.as_str());
    }
}

#[test]
fn places_an_error_within_its_body() {
    let outcome = format_text("fn f() {} fn g() { let }");
    assert!(matches!(outcome, Err(Error::Syntax { origin: 17, span, .. }) if span.start() == 6));
}

#[test]
fn keeps_what_the_tree_leaves_out() {
    let text = "\
extern crate a as _;

#[allow(a)] m!(x);

struct S<T, const N: usize = 2>(T, A<-1>)
where
    T: I<X: Copy>;

fn f(#[allow(a)] &x: &u8, g: fn(n: u8)) -> impl Copy + use<'a, T> {
    #[allow(a::b, c)]
    let y = const { 1 };
    match y {
        #[allow(a)]
        _ => h(#[inline(always)] |z| z),
    }
}
";
    assert_layout(text, text);
}

#[test]
fn refuses_to_turn_a_field_into_a_fraction() {
    assert!(matches!(
        format_text("fn f() { 1 .0 }"),
        Err(Error::WouldChangeProgram)
    ));
}

#[test]
fn some_spaces_and_commas_matter() {
    for (left, right) in [
        ("impl A { fn f() { (a,) } }", "impl A { fn f() { (a) } }"),
        ("mod a { fn f() { a & &b } }", "mod a { fn f() { a &&b } }"),
        ("fn f() ensures { a + b };", "fn f() ensures { a+b };"),
    ] {
        let (left, right) = (source(left), source(right));
        assert!(syntax::is_same_program(&left, &left) && syntax::is_same_program(&right, &right));
        assert!(!syntax::is_same_program(&left, &right));
    }
}

const MESSY: &str = "\
\n
//! What the parser's tree leaves out, or the lexer can't split alone.
use a::{b,c,};   // A trailing comment.
use d::*;
fn split_tokens(x:Vec<Vec<u8> >,y:& &u8)-> <<A as B>::C as D>::E{let z:Vec<u8>=pair.0 .1;let f=| |&&z;- -1}
fn parentheses((a):(u8),(b,):(u8,)){f((a),((b,)),);match(a){|(1|2)=>(),(|3|4)if(b)=>{}}(a+b)*c}
fn comments(a:u8 // Before a comma.
,b:u8, // After a trailing comma.
){ // After a brace.


let text=\"// Not a comment, \"; let quote='\"'; // A \"comment.

// A paragraph.

// Another.
x // Before a dot.
.f();
g(
// Alone in a list.
);
// Last in a block.

}
fn antt_text() requires{
 a ,b  \"}\" -- }
 } total_if{ x'  {- } -} } ensures* owns{
      a
        b
} {if total_if{a;b}prove!{a;b};let f=|x|ensures{a;b}{x};}
async fn pinned_async(&pin mut self)always{a}{let pin mut f=async move{1};do{f.await}finally{g()}}
macro_rules!pair{($a:expr,)=>{ ($a ,$a) // A comment in the rules.
}}
#[derive(Clone,a::Mine)]struct Kept{a:Vec<Vec<u8> >}
#[derive(Clone,Copy)]struct Tidied{a:u8}
pair!(1 ,);pair!{ 2 }
fn macros_and_constants(a:[u8;2*N+1],b:Ring<{N+1},3>,c:ty![u8 ,])->[u8;(N)]{let some!( x )=vec![0 ;3];f(a::b!{x},!c)}
unsafe extern\"C\"{pub safe fn abs(x:i32)->i32;}
fn opaque(f:impl Fn(u8)->u8+Drop)->impl A<B=u8>{fn inner( ){} inner()}
fn long_lines<T>(first_parameter:First,second_parameter:Second,third_parameter:Third)->Option<T>where T:A+B{
let Some(value)=collection.iter().filter(|element|element.is_wanted()).map(convert).next()else{return None};
run(first_parameter,|task|{task.start();task.finish()});
Some(Pair{first:first_parameter,second:if value{1}else{2}})}
impl<level l,F:Fn<l>(u8)->u8>Levels for F logic l,{fn own_line()logic l{}fn after_where()where l>=1 logic l,ensures{a};}
fn lists<level l,level m>(f:fn<m>(u8))where l>=max(m,1)+1,logic l{x.g::<m,_>()}struct Short<level l>(u8)logic l;struct Long<T>(T)where T:A,;

#[unsafe (no_mangle)] pub unsafe extern\"C\"fn exported(f:Option<unsafe extern\"C\"fn(u8)->u8>)->extern\"C\"fn(){g}
#[unsafe(export_name=\"h\")]const extern\"C\"fn g(){}
pub asm   fn next(x:u64)->u64 ensures{a}for\"x86-64-v3\"{code}{x}
// Last in the file.";

const TIDY: &str = "\
//! What the parser's tree leaves out, or the lexer can't split alone.
use a::{b, c}; // A trailing comment.
use d::*;

fn split_tokens(x: Vec<Vec<u8>>, y: &&u8) -> <<A as B>::C as D>::E {
    let z: Vec<u8> = pair.0.1;
    let f = || &&z;
    - -1
}

fn parentheses((a): (u8), (b,): (u8,)) {
    f((a), ((b,)));
    match (a) {
        | (1 | 2) => (),
        (| 3 | 4) if (b) => {}
    }
    (a + b) * c
}

fn comments(
    a: u8, // Before a comma.
    b: u8, // After a trailing comma.
) { // After a brace.
    let text = \"// Not a comment, \";
    let quote = '\"'; // A \"comment.

    // A paragraph.

    // Another.
    x // Before a dot.
        .f();
    g(
        // Alone in a list.
    );
    // Last in a block.
}

fn antt_text()
    requires {
 a ,b  \"}\" -- }
 }
    total_if { x'  {- } -} }
    ensures* owns {
      a
        b
}
{
    if total_if {
        a;
        b
    }
    prove! {a;b};
    let f = |x|
        ensures {a;b}
    { x };
}

async fn pinned_async(&pin mut self)
    always {a}
{
    let pin mut f = async move { 1 };
    do {
        f.await
    } finally {
        g()
    }
}

macro_rules! pair {($a:expr,)=>{ ($a ,$a) // A comment in the rules.
}}

#[derive(Clone,a::Mine)]struct Kept{a:Vec<Vec<u8> >}

#[derive(Clone, Copy)]
struct Tidied {
    a: u8,
}
pair!(1 ,);
pair! { 2 }

fn macros_and_constants(a: [u8; 2 * N + 1], b: Ring<{ N + 1 }, 3>, c: ty![u8 ,]) -> [u8; (N)] {
    let some!( x ) = vec![0 ;3];
    f(a::b! {x}, !c)
}

unsafe extern \"C\" {
    pub safe fn abs(x: i32) -> i32;
}

fn opaque(f: impl Fn(u8) -> u8 + Drop) -> impl A<B = u8> {
    fn inner( ){} inner()
}

fn long_lines<T>(
    first_parameter: First,
    second_parameter: Second,
    third_parameter: Third,
) -> Option<T>
where
    T: A + B,
{
    let Some(value) = collection
        .iter()
        .filter(|element| element.is_wanted())
        .map(convert)
        .next()
    else {
        return None
    };
    run(first_parameter, |task| {
        task.start();
        task.finish()
    });
    Some(Pair {
        first: first_parameter,
        second: if value { 1 } else { 2 },
    })
}

impl<level l, F: Fn<l>(u8) -> u8> Levels for F logic l {
    fn own_line()
        logic l
    {}

    fn after_where()
    where
        l >= 1,
        logic l
        ensures {a};
}

fn lists<level l, level m>(f: fn<m>(u8))
where
    l >= max(m, 1) + 1,
    logic l
{
    x.g::<m, _>()
}

struct Short<level l>(u8) logic l;

struct Long<T>(T)
where
    T: A;

#[unsafe(no_mangle)]
pub unsafe extern \"C\" fn exported(f: Option<unsafe extern \"C\" fn(u8) -> u8>) -> extern \"C\" fn() {
    g
}

#[unsafe(export_name = \"h\")]
const extern \"C\" fn g() {}

pub asm fn next(x: u64) -> u64
    ensures {a}
    for \"x86-64-v3\" {code}
{
    x
}
// Last in the file.
";
