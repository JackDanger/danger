// Modified by Anthropic, 2026-12-14

//! Operators.

ghost { from Rattle.syntax.specs.TheConstants use operator-ASSIGNMENT as ASSIGNMENT };

use crate::token::TokenKind;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

/// The operators that also have an assignment form, as `+` has `+=`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArithmeticOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompareOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Arithmetic(ArithmeticOp),
    Compare(CompareOp),
    And,
    Or,
}

// Levels of precedence. A higher one binds more tightly.
pub(crate) const ASSIGNMENT: u8 = 1;

pub(crate) const RANGE: u8 = 2;

pub(crate) const COMPARISON: u8 = 5;

pub(crate) const CAST: u8 = 12;

pub(crate) const PREFIX: u8 = 13;

impl TokenKind {
    ghost { from RattleLemmas.Options use IfSome };
    ghost { from RattleLanguage.Options use is_some };
    ghost { from RattleLemmas.Tests use ◌==◌ };
    ghost { from Rattle.syntax.specs.Internal.Roles use is_binary_sign };
    ghost { from Rattle.syntax.specs.Operators use precedence };
    ghost { from Rattle.syntax.specs.Views use assignment_token, binary_token };

    /// It is 0 if the token is no binary operator.
    #[inline(always)]
    pub(crate) fn precedence(self) -> u8
        ensures { result ≡ precedence self }
    {
        match self {
            TokenKind::Eq
            | TokenKind::PlusEq
            | TokenKind::MinusEq
            | TokenKind::StarEq
            | TokenKind::SlashEq
            | TokenKind::PercentEq
            | TokenKind::AndEq
            | TokenKind::OrEq
            | TokenKind::CaretEq
            | TokenKind::ShlEq
            | TokenKind::ShrEq => ASSIGNMENT,
            TokenKind::DotDot | TokenKind::DotDotEq => RANGE,
            TokenKind::OrOr => 3,
            TokenKind::AndAnd => 4,
            TokenKind::EqEq
            | TokenKind::Ne
            | TokenKind::Lt
            | TokenKind::Le
            | TokenKind::Gt
            | TokenKind::Ge => COMPARISON,
            TokenKind::Or => 6,
            TokenKind::Caret => 7,
            TokenKind::And => 8,
            TokenKind::Shl | TokenKind::Shr => 9,
            TokenKind::Plus | TokenKind::Minus => 10,
            TokenKind::Star | TokenKind::Slash | TokenKind::Percent => 11,
            TokenKind::As => CAST,
            _ => 0,
        }
    }

    /// `Some(None)` is a plain `=`.
    pub(crate) fn assignment_op(self) -> Option<Option<ArithmeticOp>>
        ensures {
            IfSome result (λ op. assignment_token op ≡ self)
            × (is_some result ≡ (precedence self == ASSIGNMENT))
        }
    {
        match self {
            TokenKind::Eq => Some(None),
            TokenKind::PlusEq => Some(Some(ArithmeticOp::Add)),
            TokenKind::MinusEq => Some(Some(ArithmeticOp::Sub)),
            TokenKind::StarEq => Some(Some(ArithmeticOp::Mul)),
            TokenKind::SlashEq => Some(Some(ArithmeticOp::Div)),
            TokenKind::PercentEq => Some(Some(ArithmeticOp::Rem)),
            TokenKind::AndEq => Some(Some(ArithmeticOp::BitAnd)),
            TokenKind::OrEq => Some(Some(ArithmeticOp::BitOr)),
            TokenKind::CaretEq => Some(Some(ArithmeticOp::BitXor)),
            TokenKind::ShlEq => Some(Some(ArithmeticOp::Shl)),
            TokenKind::ShrEq => Some(Some(ArithmeticOp::Shr)),
            _ => None,
        }
    }

    pub(crate) fn binary_op(self) -> BinaryOp
        requires { (is_binary_sign self ≡ true) × (ASSIGNMENT < precedence self) }
        ensures { binary_token result ≡ self }
    {
        match self {
            TokenKind::Plus => BinaryOp::Arithmetic(ArithmeticOp::Add),
            TokenKind::Minus => BinaryOp::Arithmetic(ArithmeticOp::Sub),
            TokenKind::Star => BinaryOp::Arithmetic(ArithmeticOp::Mul),
            TokenKind::Slash => BinaryOp::Arithmetic(ArithmeticOp::Div),
            TokenKind::Percent => BinaryOp::Arithmetic(ArithmeticOp::Rem),
            TokenKind::And => BinaryOp::Arithmetic(ArithmeticOp::BitAnd),
            TokenKind::Or => BinaryOp::Arithmetic(ArithmeticOp::BitOr),
            TokenKind::Caret => BinaryOp::Arithmetic(ArithmeticOp::BitXor),
            TokenKind::Shl => BinaryOp::Arithmetic(ArithmeticOp::Shl),
            TokenKind::Shr => BinaryOp::Arithmetic(ArithmeticOp::Shr),
            TokenKind::EqEq => BinaryOp::Compare(CompareOp::Eq),
            TokenKind::Ne => BinaryOp::Compare(CompareOp::Ne),
            TokenKind::Lt => BinaryOp::Compare(CompareOp::Lt),
            TokenKind::Le => BinaryOp::Compare(CompareOp::Le),
            TokenKind::Gt => BinaryOp::Compare(CompareOp::Gt),
            TokenKind::Ge => BinaryOp::Compare(CompareOp::Ge),
            TokenKind::AndAnd => BinaryOp::And,
            TokenKind::OrOr => BinaryOp::Or,
            _ => unreachable!(),
        }
    }
}
