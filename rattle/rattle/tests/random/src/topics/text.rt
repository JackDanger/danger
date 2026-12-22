// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Literals, the methods of text and characters, parsing and formatting.

pub const RULES: &str = "
part:
    pub use std::fmt::{self, Debug, Display, Formatter, Write}; $nothing*0 $part_@favorite_feature
run: $statement_@favorite_feature*5
favorite_feature: method method edit letter parse format format derived derived match
part_match:
    pub const T: &str = \"a\"; pub const B: &[u8] = b\"a\"; pub const W: i128 = -1 << 64; pub const O: Option<u8> = Some(97); pub const A: [u8; 2] = [97, 98];
part_method:
part_edit:
part_letter:
part_parse:
part_format:

text: \"$piece$piece$piece$piece\" \"$piece$piece$piece$piece$piece$piece\" \"$piece$piece\" \"$piece\"
piece: $favorite_piece $favorite_piece $any_piece $any_piece a $nothing
favorite_piece: a a , \\x20 \\n \\r\\n é Σ aa ab
any_piece: a b A Z 0 9 , \\x20 \\t \\n \\r \\0 \\\\ \\\" \\' \\x7f \\x0b \\x0c \\x1c é ß İ ǅ Σ ς ﬁ 中 😀 \\u{a0} \\u{85} \\u{301} \\u{200b} \\u{2028} \\u{feff} \\u{e000} \\u{10ffff}
letter: 'a' 'a' ',' '\\x20' '\\n' 'é' 'Σ' '$any_piece' '\\'' '\"' char::from_u32($code).unwrap_or('?')
code: $digit$digit $digit$digit$digit $digit$digit$digit$digit $digit$digit$digit$digit$digit 1$digit$digit$digit$digit$digit 0xd7ff 0xd800 0x110000
digit: 0 1 2 3 4 5 6 7 8 9
small: 0 1 1 2 3 4
range: $small..$small ..$small $small.. $small..=$small ..=$small ..=usize::MAX
pattern: $letter $letter \"$piece\" \"$piece\" \"$piece$piece\" &String::from(\"$piece\") char::$class |c:char|seen(c)<$letter
class: is_alphabetic is_numeric is_alphanumeric is_lowercase is_uppercase is_whitespace
ascii_class: is_ascii is_ascii_digit is_ascii_lowercase is_ascii_uppercase is_ascii_alphabetic is_ascii_alphanumeric is_ascii_punctuation is_ascii_control is_ascii_whitespace to_ascii_lowercase to_ascii_uppercase

statement_method: show(&$text.split_at_checked($small)); show(&$text.replacen($pattern,\"-\",$small)); drain($text.$pieces); show(&$text.$pieces.collect::<Vec<_>>()); show(&$text.$plain_method()); show(&$text.$search($pattern)); show(&$text.$search($pattern)); drain($text.$pieces); drain($text.$pieces.rev()); show(&$text.$pieces.count()); show(&$text.get($range)); show(&&$text[$range]); show(&$text.split_at($small)); show(&$text.is_char_boundary($small)); show(&$text.replace($pattern,\"-\")); show(&$text.repeat($small)); show(&$text.cmp($text)); show(&$text.eq_ignore_ascii_case($text)); show(&[$text;$small].join($text)); show(&[$text,$text].concat()); show(b\"a\\x80$piece\"); show(&std::str::from_utf8(&$bytes).map_err(|e|(e.valid_up_to(),e.error_len(),format!(\"{e}{e:?}\")))); show(&String::from_utf8($bytes.to_vec()).map_err(|e|format!(\"{e}{e:?}\")));
    { let mut p = $text.$pieces; show(&(p.next(), p.next_back(), p.next())); drain(p.clone()); }
    show(&($text $comparison $text));
    show(&(String::from($text) $comparison String::from($text)));
    match \"$piece\" { \"$piece\" => say($N), \"$piece\" | \"$piece\" => say($N), _ => say($N) }
    match \"$piece\".as_bytes() { b\"a\" => say($N), [b'a', ..] => say($N), [.., 128..] => say($N), _ => say($N) }
comparison: == != < >=
plain_method: is_ascii len trim trim_start trim_end to_lowercase to_uppercase to_ascii_lowercase to_ascii_uppercase as_bytes to_string
search: starts_with ends_with strip_prefix strip_suffix contains find rfind split_once rsplit_once trim_matches trim_start_matches trim_end_matches
pieces: match_indices($pattern) rsplit($pattern) rsplitn($small,$pattern) splitn($small,$pattern) split_ascii_whitespace() split_inclusive($pattern) split_terminator($pattern) chars() bytes() char_indices() lines() lines() split_whitespace() split($pattern) split($pattern) matches($pattern)
bytes: [$byte,$byte,$byte,$byte] [$byte,$byte]
byte: 0x41u8 0x80 0x80 0x8f 0x90 0x9f 0xa0 0xbf 0xc0 0xc2 0xe0 0xed 0xef 0xf0 0xf4 0xf5

statement_edit:
    { let mut s = String::from($text); $edit*3 show(&s); }
edit: drain(s.drain($range)); s.drain($range); s.replace_range($range,$text); s.retain(|c|seen(c)<$letter); s.make_ascii_uppercase(); s.make_ascii_lowercase(); s.push($letter); s.push_str($text); show(&s.pop()); s.truncate($small); show(&s.split_off($small)); s.insert($small,$letter); s.insert_str($small,$text); show(&s.remove($small)); s+=$text; s=s.clone()+&s; s.extend($text.$pieces); s=s.$pieces.collect(); show(&&s[$range]); write!(s,\"{:$options}\",$shown).unwrap(); writeln!(s).unwrap();

statement_letter: show(&$letter.$class()); show(&$letter.$ascii_class()); show(&$letter); drain($letter.to_lowercase()); drain($letter.to_uppercase()); show(&$letter.to_digit($radix)); show(&char::from_digit($digit$digit,$radix)); show(&$letter.len_utf8()); drain($letter..=$letter); drain(($letter..$letter).rev()); show(&char::from($byte)); println!(\"{:$options}|\",$letter.to_uppercase());
    show(&($letter as u8).$ascii_class());
    show(&($letter as $integer_type));
    { let mut b = [7; 4]; $letter.encode_utf8(&mut b); show(&b); }
    match $letter { 'a'..='z' => say($N), '\\u{80}'..=char::MAX => say($N), _ => say($N) }
radix: 1 2 10 16 36 37

statement_parse:
    show(&\"$sign$numeral\".parse::<$integer_type>().map_err(|e| format!(\"{e:$options} {e:?}\")));
    show(&\"$sign$decimal\".parse::<$float_type>().map_err(|e| format!(\"{e:$options} {e:#?}\")));
    show(&(|| -> Result<$integer_type, Box<dyn std::error::Error>> { if $small == 1 { Err($text)? } Ok(\"$sign$numeral\".parse()?) })().map_err(|e| format!(\"{e:$options} {e:?}\")));
integer_type: u8 i8 u16 i16 u32 i32 u64 i64 usize isize u128 i128
float_type: f32 f64
sign: $nothing $nothing $nothing - - + +- \\x20
numeral: $digits $digits $nothing 127 128 255 256 32768 2147483648 9223372036854775808 18446744073709551615 18446744073709551616 170141183460469231731687303715884105727 170141183460469231731687303715884105728 170141183460469231731687303715884105729 340282366920938463463374607431768211455 340282366920938463463374607431768211456 $digits$junk 0000000000000000000000$digit
junk: x _ . é \\x20
digits: $digit $digit$digits $digit$digit$digit$digits $digits$digits$digits
decimal: $digits $digits.$digits $digits.$digits .$digits $digits. $digits.$digits$exponent $digits$exponent . inf Infinity NaN nan infinit $nothing $digits$junk 2.4703282292062327e-324 1.7976931348623158e308 16777217.0000000001
exponent: e$digit e-$digit E+$digit$digit e-$digit$digit e-3$digit$digit e$digits e

statement_format:
    println!(\"{:$options}|\", $shown);
    println!(\"{:$options?}|\", $debugged);
    println!(\"{:$options?}|\", $debugged);
    println!(\"{:$options$base}|\", $integer);
    println!(\"{:$alignment$counted}|{}\", $small, $shown, $small);
    { let (w, v) = ($small, $float); println!(\"{{{v:w`}}} {1:.w`} {} {0:?}\", $shown, $shown); }
counted: 2` .* 2`.* .2` 02`
options: $nothing $alignment$plus$alternate$zero$width$precision $alignment$plus$alternate$zero$width$precision $alternate $width $precision
alignment: $nothing $nothing $nothing < ^ > *< é^ 0>
plus: $nothing $nothing +
alternate: $nothing $nothing #
zero: $nothing $nothing 0
width: $nothing 1 4 7 12
precision: $nothing $nothing .0 .1 .2 .20
base: x X b o x? X?
integer: 0 $digit$digit -$digit$digit $integer_type::MAX $integer_type::MIN &7u8
float: $finite$float_type $finite$float_type -$finite$float_type $float_type::$limit f64::from_bits($digits<<4$digit) f32::from_bits($digits<<1$digit)
finite: $digit.$digits $digits.5 0.0 0.5 0.25 0.95 9.995 1e15 1e16 1e21 1e-4 1e-5 1e-7 $digit.$digits$literal_exponent
literal_exponent: e$digit e-$digit e2$digit e-3$digit
limit: MAX MIN_POSITIVE EPSILON NAN INFINITY NEG_INFINITY
shown: $integer $float $float $text $letter true String::from($text) Box::new($shown) format_args!(\"{}\",$shown) format_args!(\"ab\")
debugged: $shown $shown () Some($debugged) None::<u8> Ok::<_,u8>($debugged) ($debugged,) ($debugged,$debugged) [$debugged;$small] vec![$debugged] ($integer..$integer) 1.cmp(&2)

part_derived:
    #[derive(Debug)] pub struct Unit; #[derive(Debug)] pub struct Tuple<A, B>(pub A, pub B); #[derive(Debug)] pub struct Named<A, B> { pub a: A, pub b: B } #[derive(Debug)] pub enum E<A> { Bare, Round(), Curly {}, One(A), Field { a: A } } $nothing*0 pub struct Own<A>(pub A); impl<A: Debug> Debug for Own<A> { fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { $writing*2 Ok(()) } } impl<A: Debug> Display for Own<A> { fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { $writing*2 Ok(()) } }
writing: self.0.fmt(f)?; f.pad($text)?; f.write_str($text)?; f.write_char($letter)?; write!(f,\"{:$options?}\",self.0)?; writeln!(f,\"a\")?; f.pad_integral($small>1,\"0z\",\"12\")?; write!(f,\"{:?}\",(f.fill(),f.width(),f.precision(),f.alternate(),f.sign_plus(),f.sign_aware_zero_pad()))?; f.debug_struct(\"S\").field(\"a\",&self.0).field(\"b\",&$debugged).finish()?; f.debug_tuple(\"$piece\").field(&self.0).finish()?; f.debug_list().entries([&self.0;$small]).finish()?; f.debug_set().entry(&self.0).finish()?; f.debug_map().entry(&self.0,&$debugged).finish()?; Display::fmt(&$shown,f)?; f.write_fmt(format_args!(\"{}\",$shown))?;
    if $digit == 0 { return Err(fmt::Error); }
own: Unit Tuple($inner,$inner) Named{a:$inner,b:$inner} E::<u8>::Bare E::<u8>::Round() E::<u8>::Curly{} E::One($inner) E::Field{a:$inner} Own($inner) Own($inner) [$inner] ($inner,$inner)
inner: $debugged $own
statement_derived:
    show(&format!(\"{:$options?}\", $own));
    show(&format!(\"{:#?}\", $own));
    show(&format!(\"{:$options}\", Own($inner)));
    show(&Own($inner).to_string());
    { let mut s = String::new(); show(&write!(s, \"<{}>\", Own($inner)).is_ok()); show(&s); }

statement_match:
    for v in [$subject, $subject, $subject, $subject, $subject] { match $looked_at { $arm*6 $fallback*1 } }
looked_at: v v v &v
fallback: _=>say($N), _=>say($N), _=>say($N), $nothing
favorite_first: text bytes array wide letter option
favorite_second: text bytes bytes array wide letter option
subject: ($subject_@favorite_first,$subject_@favorite_second)
arm:
    ($first, $second) => say($N),
    ($first, $second) if note($N, $small > 1) => say($N),
    ($first, $second) | ($first, $second) => say($N),
    (x @ ($first), $second) => show(&x),
    ($first, $binding) => show(&x),
    ($first, $binding | $binding) => show(&x),
first: _ $case_@favorite_first $case_@favorite_first $case_@favorite_first $first|$first
second: _ _ $case_@favorite_second $case_@favorite_second $second|$second
binding: [x,..] [..,x] [_,x,..] [$case_byte,..,x] [x,$case_byte] Some(x)
    [x @ .., $case_byte]
    [$case_byte, x @ ..]
    [_, x @ .., _]
subject_text: \"\" \"a\" \"ab\" \"b\" \"é\"
case_text: \"\" \"a\" \"ab\" \"b\" \"\\u{e9}\" T
subject_bytes: $subject_text.as_bytes() \"aba\".as_bytes()
case_bytes: [] b\"a\" b\"ab\" B [$case_byte] $case_array $case_array $case_array
subject_array: [97u8,98] [98,97] [97,97]
case_array: [$case_byte,$case_byte] [$case_byte,..] [..,$case_byte] [$case_byte,..,$case_byte] [..] A
case_byte: _ 97 b'b' 97|98 98..=255 0..=b'a'
subject_wide: 0i128 -1 W W+1 -W i128::MIN i128::MAX
case_wide: 0 -1 W W..=-1 i128::MIN..=W 0..=0xffff_ffff_ffff_ffff 1..=i128::MAX
subject_letter: 'a' 'z' 'é' '\\u{d7ff}' '\\u{e000}' char::MAX
case_letter: 'a' 'a'..='z' '\\0'..='\\u{d7ff}' '\\u{e000}'..=char::MAX 'é'
subject_option: None::<u8> Some(97) Some(98)
case_option: None O Some($case_byte) Some($case_byte)
";
