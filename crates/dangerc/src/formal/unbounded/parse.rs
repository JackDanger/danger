//! Parsing single-word, relational, and mixed-conjunction invariant predicates.

use crate::ast::Tokens;
use crate::lexer::Token;

use super::lower::unparen;
use super::{Comparison, Predicate, PureFns, Word, Words};

/// The AnTT comparison term for one parsed alternative, and the group
/// rendering: alternatives joined by AnTT's own `||`, so a disjunction over
/// one word is one predicate for AnTT the way it is for the SMT define-fun.
pub(in crate::formal) fn antt_compare(p: &Predicate<'_>) -> String {
    let mut a = p
        .mask
        .map_or_else(|| "x".to_owned(), |mask| format!("(bit_and x {mask})"));
    let mut b = p.constant.to_string();
    // Rotating both sides by half the modulus turns signed order into
    // unsigned order. Do this after masking, including for i64::MIN.
    if p.word.prim.starts_with('i') && !matches!(p.comparison, Comparison::Eq | Comparison::Ne) {
        let modulus = 1u128 << p.word.bits;
        let half = modulus / 2;
        a = format!("(({a} + {half}) % {modulus})");
        b = ((u128::from(p.constant) + half) % modulus).to_string();
    }
    match p.comparison {
        Comparison::Eq => format!("eqb {a} {b}"),
        Comparison::Ne => format!("not (eqb {a} {b})"),
        Comparison::Lt => format!("ltb {a} {b}"),
        Comparison::Le => format!("leb {a} {b}"),
        Comparison::Gt => format!("ltb {b} {a}"),
        Comparison::Ge => format!("leb {b} {a}"),
    }
}

pub(in crate::formal) fn antt_compare_group(group: &[Predicate<'_>]) -> String {
    match group {
        [one] => antt_compare(one),
        many => many.iter().map(antt_compare).collect::<Vec<_>>().join(" || "),
    }
}

/// One comparison side after the structure check: a word (kept with its
/// map key, its optional mask and an optional helper-`fn` view) or a
/// literal token run waiting for the pair's width.
#[derive(Clone)]
enum Side<'a> {
    Word {
        name: &'a str,
        word: &'a Word<'a>,
        mask: Option<u64>,
        view: Option<&'a (String, Vec<Token>)>,
    },
    Literal { tokens: Tokens },
}

fn parse_side<'a>(
    words: &'a Words<'a>,
    pure_fns: &'a PureFns,
    side: &[Token],
    unsupported: &str,
) -> Result<Side<'a>, String> {
    let side = unparen(side);
    let Some((t, rest)) = side.split_first() else {
        return Err(unsupported.to_owned());
    };
    if t.is_ident() {
        if let Some(word) = words.get(t.text.as_str()) {
            let name = words
                .keys()
                .copied()
                .find(|k| *k == t.text.as_str())
                .ok_or_else(|| unsupported.to_owned())?;
            let mask = match rest {
                [] => None,
                [and, mask @ ..] if and.is("&") => Some(word.literal(mask)?),
                _ => return Err(unsupported.to_owned()),
            };
            return Ok(Side::Word { name, word, mask, view: None });
        }
        if let Some(view_entry) = pure_fns.get(t.text.as_str()) {
            crate::slice::record_call(&t.text);
            // A pure-scalar view's own body shape rides in the map entry:
            // both the invariant-side parse and the render read the same
            // skeleton, and the render passes the parameter through.
            // Not a word: a helper-`fn` view read (`state_of(row) <= 3`).
            // The call reads ONE word — its parameter's argument — and the
            // view's skeleton renders over that word's own pre-state.
            let [view @ .., close] = rest else {
                return Err(unsupported.to_owned());
            };
            if !close.is(")") || view.is_empty() || !view[0].is("(") {
                return Err(unsupported.to_owned());
            }
            let arg = unparen(&view[1..]);
            if arg.len() != 1 || !arg[0].is_ident() {
                return Err(unsupported.to_owned());
            }
            let word = words.get(arg[0].text.as_str()).ok_or_else(|| unsupported.to_owned())?;
            let name = words
                .keys()
                .copied()
                .find(|k| *k == arg[0].text.as_str())
                .ok_or_else(|| unsupported.to_owned())?;
            // The view's own: the helper's return type vs the arg word's —
            // the view's body renders at the WORD's declared width, so the
            // parameter's shape rides along and nothing checks a mismatch
            // here (a wrong-typed call cannot compile in the model's own
            // checker).
            let tail = &rest[view.len() + 1..];
            let mask = match tail {
                [] => None,
                [and, mask @ ..] if and.is("&") => Some(word.literal(mask)?),
                _ => return Err(unsupported.to_owned()),
            };
            return Ok(Side::Word { name, word, mask, view: Some(view_entry) });
        }
        return Err(unsupported.to_owned());
    }
    Ok(Side::Literal { tokens: side.to_owned() })
}

/// One invariant alternative: a one-word predicate (as before) or a
/// two-word relational comparison. The relation's words are stored in
/// canonical order (sorted by name), with the comparison already carried
/// over that order.
pub(in crate::formal) enum Atomic<'a> {
    OneWord(Predicate<'a>),
    Relation(Relation<'a>),
}

pub(in crate::formal) struct Relation<'a> {
    pub(in crate::formal) words: [(&'a str, &'a Word<'a>); 2],
    pub(in crate::formal) masks: [Option<u64>; 2],
    pub(in crate::formal) comparison: Comparison,
}

impl Comparison {
    /// Negates one comparison for a per-part `!`: `Eq` ↔ `Ne`, and the
    /// strict/loose mirror (`Lt` ↔ `Ge`, `Le` ↔ `Gt`). Not the operand
    /// swap: a reordered relation never negates.
    fn negate(self) -> Self {
        match self {
            Comparison::Eq => Comparison::Ne,
            Comparison::Ne => Comparison::Eq,
            Comparison::Lt => Comparison::Ge,
            Comparison::Le => Comparison::Gt,
            Comparison::Gt => Comparison::Le,
            Comparison::Ge => Comparison::Lt,
        }
    }
}

fn parse_alternative<'a>(
    words: &'a Words<'a>,
    pure_fns: &'a PureFns,
    tokens: &[Token],
    unsupported: &str,
) -> Result<Atomic<'a>, String> {
    let tokens = unparen(tokens);
    if tokens.iter().any(|t| t.is("&&") || t.is("||")) {
        return Err("one alternative must be a single comparison: a nested `&&` or `||` does not lower inside a group".into());
    }
    let i = tokens
        .iter()
        .position(|t| matches!(t.text.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">="))
        .ok_or_else(|| unsupported.to_owned())?;
    let operation = tokens[i].text.as_str();
    let compare = |reversed: bool| match (operation, reversed) {
        ("==", _) => Comparison::Eq,
        ("!=", _) => Comparison::Ne,
        ("<", false) | (">", true) => Comparison::Lt,
        ("<=", false) | (">=", true) => Comparison::Le,
        (">", false) | ("<", true) => Comparison::Gt,
        (">=", false) | ("<=", true) => Comparison::Ge,
        _ => unreachable!("the position pass matched one of these operators"),
    };
    let lhs = parse_side(words, pure_fns, &tokens[..i], unsupported)?;
    let rhs = parse_side(words, pure_fns, &tokens[i + 1..], unsupported)?;
    match (lhs, rhs) {
        (Side::Word { word, mask, view, .. }, Side::Literal { tokens: constant }) => {
            Ok(Atomic::OneWord(Predicate {
                word,
                mask,
                view,
                constant: word.literal(&constant)?,
                comparison: compare(false),
            }))
        }
        (Side::Literal { tokens: constant }, Side::Word { word, mask, view, .. }) => {
            Ok(Atomic::OneWord(Predicate {
                word,
                mask,
                view,
                constant: word.literal(&constant)?,
                comparison: compare(true),
            }))
        }
        (
            Side::Word {
                name: n0,
                word: w0,
                mask: m0,
                view: v0,
            },
            Side::Word {
                name: n1,
                word: w1,
                mask: m1,
                view: v1,
            },
        ) if v0.is_none() && v1.is_none() => {
            // Canonical order is the sorted pair, so `x >= y` and `y <= x`
            // name one obligation shape. The comparison is the operator as
            // written over the parsed operands, flipped exactly once when
            // the canonical order swaps them — the constant-side reversed
            // logic does not apply to a word-vs-word relation, and a
            // double flip certifies false invariants.
            let flip_on_reorder = n1 < n0;
            let written = match (tokens[i].text.as_str(), flip_on_reorder) {
                ("==", _) => Comparison::Eq,
                ("!=", _) => Comparison::Ne,
                ("<", false) | (">", true) => Comparison::Lt,
                ("<=", false) | (">=", true) => Comparison::Le,
                (">", false) | ("<", true) => Comparison::Gt,
                (">=", false) | ("<=", true) => Comparison::Ge,
                _ => unreachable!("the position pass matched one of these operators"),
            };
            let (pair, masks) = if flip_on_reorder {
                ([(n1, w1), (n0, w0)], [m1, m0])
            } else {
                ([(n0, w0), (n1, w1)], [m0, m1])
            };
            Ok(Atomic::Relation(Relation { words: pair, masks, comparison: written }))
        }
        // A residual word-vs-word comparison carries a helper view on one
        // side: the fragment's relations are the words' own states; the
        // view's cross-word refusal already stopped plain reads.
        (Side::Word { .. }, Side::Word { .. }) => {
            Err("a helper-call side must be accompanied by a literal side in this fragment".to_owned())
        }
        (Side::Literal { .. }, Side::Literal { .. }) => Err(unsupported.to_owned()),
    }
}

/// Groups an invariant's `||` alternatives. Two shapes are accepted,
/// uniformly: every alternative compares ONE word (optionally under a
/// helper view) with a literal, or every alternative compares the SAME
/// canonical pair of words (the define-fun reads the pair; the transition
/// is the model's joint statement writes).
pub(in crate::formal) fn parse_group<'a>(
    words: &'a Words<'a>,
    pure_fns: &'a PureFns,
    tokens: &'a [Token],
) -> Result<Vec<Atomic<'a>>, String> {
    let alternatives = crate::sugar::split_top(tokens, "||");
    let disjoined = alternatives.len() > 1;
    let mut atoms = Vec::with_capacity(alternatives.len());
    for (j, alternative) in alternatives.iter().enumerate() {
        let one =
            parse_alternative(words, pure_fns, alternative, "expected a comparison between one atomic word (optionally masked) and a literal")
                .map_err(|reason| match disjoined {
                true => format!("disjunct {}: {reason}", j + 1),
                false => reason,
            })?;
        atoms.push(one);
    }
    for atom in atoms.iter() {
        match (&atoms[0], atom) {
            (Atomic::OneWord(first_word), Atomic::OneWord(one)) => {
                if !std::ptr::eq(first_word.word, one.word) {
                    return Err(match disjoined {
                        true => "a disjunction must compare one word: its alternatives read different words"
                            .to_owned(),
                        false => "a disjunction must compare one word: its alternatives read different words".into(),
                    });
                }
            }
            (Atomic::Relation(first), Atomic::Relation(one)) => {
                if first.words[0].0 != one.words[0].0 || first.words[1].0 != one.words[1].0 {
                    return Err(match disjoined {
                        true => "a disjunction must compare one word pair: its alternatives read different words"
                            .to_owned(),
                        false => "a disjunction must compare one word pair: its alternatives read different words".into(),
                    });
                }
            }
            _ => return Err("a disjunction must compare consistently: one word or one pair of words".into()),
        }
    }
    Ok(atoms)
}

/// `!(A && B && ...)`: one negated conjunction of word-vs-literal
/// comparisons and bare bool words, over up to a handful of distinct
/// words. The define-fun reads every distinct word in the group (x0..xn
/// in sorted order); the transition is the model's joint statements
/// touching any of them, and an entirely-inactive statement stutters.
pub(super) const MIXED: &str =
    "expected a negated conjunction of word comparisons and bool words (`!(a == 0 && flag)` shape)";

/// One comparison atom of the conjunction: the word's name, its layout,
/// an optional mask, the comparison, its constant, and either none (the
/// bare word) or a pure-scalar `fn` view standing in for the word.
pub(super) type MixedAtom<'a> = (
    &'a str,
    &'a Word<'a>,
    Option<u64>,
    Comparison,
    u64,
    Option<&'a (String, Vec<Token>)>,
);

pub(super) struct Mixed<'a> {
    /// (name, word, mask, comparison, constant, view) per atom; a bool
    /// word's bare `word` form carries Comparison::Eq with constant 1 and
    /// a bare `!word` comparison::Eq with constant 0. The view reads a
    /// helper `fn` view (`state_of(row) <= 3`) rather than the word.
    pub(super) atoms: Vec<MixedAtom<'a>>,
    /// the group's words in first-seen order: the define-fun's x0..xn.
    pub(super) words_order: Vec<&'a str>,
    /// whether the group carried a leading `!`: mixed_obligation then
    /// renders the define-fun body as the or-of-negated-atoms.
    pub(super) negation: bool,
}

pub(super) fn parse_mixed<'a>(words: &'a Words<'a>, pure_fns: &'a PureFns, tokens: &[Token]) -> Result<Mixed<'a>, String> {
    let strip = unparen(tokens);
    // The shape is `!(inner)` or `!inner`, or an inner conjunction without
    // a negation (the invariant is then a plain conjunction shape).
    let (negation, inner) = match strip.split_first() {
        Some((t, rest)) if t.is("!") => (true, unparen(rest)),
        _ => (false, strip),
    };
    let parts = crate::sugar::split_top(inner, "&&");
    if parts.len() > 4 {
        return Err(MIXED.to_owned());
    }
    let mut atoms = Vec::with_capacity(parts.len());
    let mut words_order: Vec<&'a str> = Vec::new();
    for part in &parts {
        let part = unparen(part);
        // A part may be a bare bool word (or its negation), a comparison
        // between one word (optionally masked) and a literal, or the same
        // shapes with the word replaced by a helper-`fn` view.
        let (negated, inner_part) = match part.split_first() {
            Some((t, rest)) if t.is("!") => (true, unparen(rest)),
            _ => (false, unparen(part)),
        };
        let i = inner_part
            .iter()
            .position(|t| matches!(t.text.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">="));
        if i.is_none() {
            // bare word part: bool dynamics
            let Some((t, mask_rest)) = inner_part.split_first() else {
                return Err(MIXED.to_owned());
            };
            if !mask_rest.is_empty() {
                return Err(MIXED.to_owned());
            }
            let word = words.get(t.text.as_str()).ok_or_else(|| MIXED.to_owned())?;
            if word.prim != "bool" {
                return Err(MIXED.to_owned());
            }
            let name = words
                .keys()
                .copied()
                .find(|key| *key == t.text.as_str())
                .ok_or_else(|| MIXED.to_owned())?;
            // A bare `flag` asserts `flag == 1`; a bare `!flag` asserts
            // `flag == 0` — the identity reading, never the inverse.
            let comparison = Comparison::Eq;
            let constant = if negated { 0u64 } else { 1u64 };
            if !words_order.contains(&name) {
                words_order.push(name);
            }
            atoms.push((name, word, None, comparison, constant, None));
            continue;
        }
        let i = i.unwrap();
        let operation = inner_part[i].text.as_str();
        let lhs = unparen(&inner_part[..i]);
        let rhs = unparen(&inner_part[i + 1..]);
        let reversed = !lhs.first().is_some_and(Token::is_ident);
        let (term, constant_side) = if reversed { (rhs, lhs) } else { (lhs, rhs) };
        let Some((name_t, mask_rest)) = term.split_first() else {
            return Err(MIXED.to_owned());
        };
        if !name_t.is_ident() {
            return Err(MIXED.to_owned());
        }
        let (read_name, word, mask, view) = match parse_side(words, pure_fns, term, MIXED)? {
            Side::Word { name, word, mask, view } => (name, word, mask, view),
            Side::Literal { .. } => return Err(MIXED.to_owned()),
        };
        let _ = mask_rest;
        let _ = name_t;
        let constant = word.literal(constant_side)?;
        let comparison = match (operation, reversed) {
            ("==", _) => Comparison::Eq,
            ("!=", _) => Comparison::Ne,
            ("<", false) | (">", true) => Comparison::Lt,
            ("<=", false) | (">=", true) => Comparison::Le,
            (">", false) | ("<", true) => Comparison::Gt,
            (">=", false) | ("<=", true) => Comparison::Ge,
            _ => return Err(MIXED.to_owned()),
        };
        let comparison = if negated { comparison.negate() } else { comparison };
        if !words_order.contains(&read_name) {
            words_order.push(read_name);
        }
        atoms.push((read_name, word, mask, comparison, constant, view));
    }
    // The group's define-fun body: the conjunction un-negated, or the
    // disjunction of each atom's negation when the group carried a `!`.
    Ok(Mixed { atoms, words_order, negation })
}

