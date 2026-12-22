// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparisons of text and of lists, across their forms.

pub const RULES: &str = "
part:
    pub fn equal<X: PartialEq>(x: &X, y: &X) -> bool { x == y } $nothing*0 pub fn lists<X: PartialOrd + Clone>(x: X, y: X) { $generic*3 }
generic:
    show(&($list-parameter $relation $list-parameter));
parameter: x.clone() y.clone()
run:
    let mut x = $side; $nothing*0 let mut y = $side; $statement*7 show(&x); $nothing*0 show(&y);
statement: $compared $compared $compared lists($element,$element);
    $assertion!($operand, $operand);
    show(&(@around($operand) $relation @around($operand)));
    show(&($operand).$method(&$operand));
    show(&equal(&$operand, &$operand));
    show(&[$operand].contains(&$operand));
    { let f = $capture|| $operand $relation $operand; say($N); show(&f()); }
    { let mut z = $open; show(&(z $relation $operand)); z = $side; show(&z); }
    { let z = $open; show(&($operand $relation z)); show(&z); }
compared:
    show(&($operand $relation $operand));
relation: == == == != != < >=
assertion: assert_eq assert_ne assert_ne
around: & Some Box::new
method: eq ne lt cmp partial_cmp
capture: $nothing move
open: Vec::new() [] Default::default() \"a\".into() [$element].into_iter().collect()
operand: x y $side $side $side &x &y *x x[..] y[1..] &x[..] &$operand note($N,$side) {x=$side;$side}
    &mut y

side: $favorite_side
favorite_side: $text $text $list-element $list-element $list-element
element: $favorite_element
favorite_element: loud($small) loud($small) $small $number $text $list-small $float
small: 1 1 1 2
number: $small 1u8 300
float: 0.0 -0.0 f64::NAN
literal: \"a\" \"a\" \"ab\" \"\" \"é\"
text: $literal $literal String::from($literal) String::from($literal) &String::from($literal) &$literal *$literal Box::new(String::from($literal))
    &mut String::from($literal)
elements: $~ $~,$~ $~,$~ $~,$~
list: [$elements-~] vec![$elements-~] vec![$elements-~] &[$elements-~] &vec![$elements-~] &[$elements-~][..] [$elements-~][..] Box::new([$elements-~])
    &mut [$elements-~]
    &mut [$elements-~][..]
";
