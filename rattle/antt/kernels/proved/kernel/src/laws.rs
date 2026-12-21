// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The equations that a binding has to satisfy, by conversion. They determine each operation at literals.
//!
//! A law is written `left=right` and then its sort: N numbers, O orderings, C characters, T texts, U `Type 0`. Every other
//! letter is one of `letter`'s, and letters in a row are an application.
use crate::prelude::*;

/// A letter's kind, type and number. Kinds: 0 a variable, 1 that numeral, 2 that constructor, 3 that operation, 4 any closed
/// term that the item leads to, 5 U+0000. The digits of a type, from the lowest, are the sorts of the arguments and of the
/// result: 1 to 5 as above, 6 for N → N, 7 for N → N → N.
pub fn letter(ch: u8) -> (u8, u64, u64) {
    match ch {
        b'0' => (2, 1, 0),
        b'1' => (1, 1, 1),
        b'2' => (1, 1, 2),
        b'3' => (1, 1, 3),
        b'4' => (1, 1, 4),
        b'5' => (1, 1, 128),
        b'6' => (1, 1, 2048),
        b'7' => (1, 1, 65536),
        b'8' => (1, 1, 55296),
        b'9' => (1, 1, 57343),
        b'x' => (0, 1, 0),
        b'y' => (0, 1, 0),
        b'z' => (0, 1, 0),
        b'w' => (0, 1, 0),
        b'o' => (0, 2, 0),
        b'p' => (0, 2, 0),
        b'c' => (0, 3, 0),
        b'd' => (0, 3, 0),
        b's' => (0, 4, 0),
        b't' => (0, 4, 0),
        b'$' => (1, 1, 1114112),
        b'S' => (2, 11, 1),
        b'<' => (2, 2, 0),
        b'~' => (2, 2, 1),
        b'>' => (2, 2, 2),
        b'e' => (2, 4, 0),
        b':' => (2, 443, 1),
        b'+' => (3, 111, 1),
        b'*' => (3, 111, 2),
        b'-' => (3, 111, 3),
        b'/' => (3, 111, 4),
        b'%' => (3, 111, 5),
        b'?' => (3, 211, 6),
        b'^' => (3, 111, 7),
        b'm' => (3, 111, 8),
        b'M' => (3, 111, 9),
        b'&' => (3, 111, 10),
        b'|' => (3, 111, 11),
        b'X' => (3, 111, 12),
        b'L' => (3, 111, 13),
        b'R' => (3, 111, 14),
        b'G' => (3, 11, 15),
        b'W' => (3, 13, 16),
        b'a' => (3, 444, 17),
        b'l' => (3, 14, 18),
        b'n' => (3, 14, 19),
        b'!' => (3, 244, 20),
        b'@' => (3, 314, 21),
        b'#' => (3, 4114, 22),
        b'f' => (3, 144, 23),
        b'h' => (4, 11111, 0),
        b'D' => (4, 111176, 0),
        b'Z' => (4, 11, 0),
        b'F' => (4, 111, 0),
        b'H' => (4, 111, 0),
        b'P' => (4, 51, 0),
        b'Q' => (4, 5222, 0),
        b'u' => (4, 5, 0),
        b'k' => (4, 13, 0),
        b'V' => (4, 1222, 0),
        b'A' => (4, 222, 0),
        b'B' => (4, 332, 0),
        b'I' => (4, 4432, 0),
        b'E' => (4, 1112, 0),
        b'b' => (4, 11144, 0),
        b'_' => (5, 3, 0),
        _ => panic!(),
    }
}

/// The number of a sort's letter; 0 of any other.
pub fn sort(ch: u8) -> u64 {
    match ch {
        b'N' => 1,
        b'O' => 2,
        b'C' => 3,
        b'T' => 4,
        b'U' => 5,
        _ => 0,
    }
}

fn copy(s: &[u8]) -> Vec<u8> {
    s.to_vec()
}

/// What is asked of an extension's sort, and of the sorts below it.
pub fn of_sort(ext: u64) -> Vec<u8> {
    match ext {
        EXT_NAT => copy(b"S0=S0N"),
        EXT_CHAR => copy(b"S0=S0N Px=Q(?x8)(?9x)(?x$)U Q<op=uU Q><<=uU ~=~O"),
        EXT_STRING => copy(b"S0=S0N Px=Q(?x8)(?9x)(?x$)U Q<op=uU Q><<=uU ~=~O :ce=:ceT"),
        _ => panic!(),
    }
}

pub fn of_operation(op: u8) -> Vec<u8> {
    match op {
        0 => Vec::new(),
        OP_ADD => copy(b"+0y=yN +(Sx)y=S(+xy)N"),
        OP_MUL => copy(b"*0y=0N *(Sx)y=+y(*xy)N"),
        OP_SUB => copy(b"-x0=xN -0(Sy)=0N -(Sx)(Sy)=-xyN"),
        OP_DIV => copy(b"/x0=0N /x(Sy)=h0yxyN hzy0w=zN hzy(Sx)0=h(Sz)yxyN hzy(Sx)(Sw)=hzyxwN"),
        OP_MOD => copy(b"%x0=xN %x(Sy)=h0yxyN hzy0w=zN hzy(Sx)0=h0yxyN hzy(Sx)(Sw)=h(Sz)yxwN"),
        OP_COMPARE => copy(b"?00=~O ?0(Sy)=<O ?(Sx)0=>O ?(Sx)(Sy)=?xyO"),
        OP_POW => copy(b"^x0=1N ^x(Sy)=*(^xy)xN"),
        OP_MIN => copy(b"m0y=0N m(Sx)0=0N m(Sx)(Sy)=S(mxy)N"),
        OP_MAX => copy(b"M0y=yN M(Sx)0=SxN M(Sx)(Sy)=S(Mxy)N"),
        OP_AND => copy(b"&xy=DZFxxyN Zy=0N F00=0N F01=0N F10=0N F11=1N DZF0xy=ZyN DZF(Sz)0y=ZyN DZF(Sz)(Sx)y=+(*(DZFz(/(Sx)2)(/y2))2)(F(%(Sx)2)(%y2))N"),
        OP_OR => copy(b"|xy=DZFxxyN Zy=yN F00=0N F01=1N F10=1N F11=1N DZF0xy=ZyN DZF(Sz)0y=ZyN DZF(Sz)(Sx)y=+(*(DZFz(/(Sx)2)(/y2))2)(F(%(Sx)2)(%y2))N"),
        OP_XOR => copy(b"Xxy=DZFxxyN Zy=yN F00=0N F01=1N F10=1N F11=0N DZF0xy=ZyN DZF(Sz)0y=ZyN DZF(Sz)(Sx)y=+(*(DZFz(/(Sx)2)(/y2))2)(F(%(Sx)2)(%y2))N"),
        OP_SHL => copy(b"Lxy=*x(^2y)N"),
        OP_SHR => copy(b"Rxy=/x(^2y)N"),
        OP_LOG2 => copy(b"Gx=HxxN H0x=0N H(Sz)0=0N H(Sz)1=0N H(Sz)(S(Sx))=S(Hz(/(S(Sx))2))N"),
        OP_WIDTH => copy(b"Wc=V(?(kc)5)(?(kc)6)(?(kc)7)N V<op=1N V~<p=2N V><p=2N V>~<=3N V>><=3N V>>~=4N V>>>=4N"),
        OP_APPEND => copy(b"aet=tT a(:cs)t=:c(ast)T"),
        OP_LEN => copy(b"le=0N l(:cs)=+(Wc)(ls)N"),
        OP_COUNT => copy(b"ne=0N n(:cs)=S(ns)N"),
        OP_ORDER => copy(b"!ee=~O !e(:dt)=<O !(:cs)e=>O !(:cs)(:dt)=A(?(kc)(kd))(!st)O A<o=<O A~o=oO A>o=>O"),
        OP_CHAR_AT => copy(b"@ex=_C @(:cs)0=cC @(:cs)(Sx)=B(?(Sx)(Wc))(@s(-(Sx)(Wc)))C B<d=_C B~d=dC B>d=dC"),
        OP_SLICE => copy(b"#exy=eT #(:cs)0y=I(?(Wc)y)c(#s0(-y(Wc)))T #(:cs)(Sx)y=#s(-(Sx)(Wc))(-y(Wc))T I<cs=:csT I~cs=:csT I>cs=eT"),
        OP_FIND => copy(b"fet=bet01N f(:cs)t=b(:cs)t0(+(Wc)(fst))N bsexy=xN be(:dt)xy=yN b(:cs)(:dt)xy=E(?(kc)(kd))(bstxy)yN E<xy=yN E~xy=xN E>xy=yN"),
        _ => panic!(),
    }
}
