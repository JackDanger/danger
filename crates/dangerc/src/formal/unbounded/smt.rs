//! SMT-LIB2 bit-vector query generation and pure-term lowering for word-level induction.

use danger_rt::engines::smt_induction::{prove_inductive, SmtResult};
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::FetchOp;
use crate::lexer::{Kind, Token};

use super::lower::{unparen, Locals, Snapshot};
use super::parse::{parse_group, parse_mixed, Atomic, Mixed, MixedAtom, Relation, MIXED};
use super::{Bop, Comparison, Joint, Predicate, PureFns, PureTerm, Update, Word, Words};

#[derive(Clone)]
pub(super) struct Obligation {
    pub(super) key: String,
    pub(super) definition: String,
    pub(super) common: String,
    pub(super) declarations: String,
    pub(super) initial: String,
    pub(super) transition: String,
    pub(super) inv_cur: String,
    pub(super) inv_next: String,
}

impl Obligation {
    pub(super) fn prove(self) -> Result<(), String> {
        match prove_inductive("QF_BV", &self.declarations, &self.initial, &self.transition, &self.inv_cur, &self.inv_next) {
            SmtResult::Proved => Ok(()),
            SmtResult::Counterexample(model) if model.starts_with("base case failed:") => {
                Err("initial state violates the invariant (z3)".into())
            }
            SmtResult::Counterexample(model) => Err(format!(
                "an allowed update can break the invariant (z3 induction step): {model}"
            )),
            SmtResult::Unavailable => Err("z3 unavailable, failed or returned incomplete or unknown evidence".into()),
        }
    }
}

pub(super) fn mixed_obligation<'a>(
    mixed: &Mixed<'a>,
    joints: &[Joint<'a>],
    negation: bool,
    suffix: &str,
) -> Result<Obligation, String> {
    let names: Vec<&str> = mixed.words_order.clone();
    let by_name: BTreeMap<&str, &'a Word<'a>> = names
        .iter()
        .copied()
        .map(|name| (name, mixed.atoms.iter().find(|a| a.0 == name).unwrap().1))
        .collect();
    // The group's state width: the non-bool words' common width (bool
    // words render as 0/1 at that width — their image is width-agnostic),
    // so a numeric row and a bool marker can share one mixed invariant.
    let ints = names
        .iter()
        .filter(|name| by_name[*name].prim != "bool")
        .map(|name| by_name[*name].bits)
        .collect::<Vec<_>>();
    if ints.iter().any(|b| *b != ints[0]) {
        return Err(MIXED.to_owned());
    }
    let bits = ints.first().copied().unwrap_or(8);
    let literal = |v: u64| format!("(_ bv{v} {bits})");
    let var = |i: usize| format!("x{i}");
    let yvar = |i: usize| format!("y{i}");
    let atom_term = |a: &MixedAtom<'a>, v: &str|
     -> Result<String, String> {
        let name = a.0;
        let base = match a.5 {
            Some(view) => view_smt(view, v, bits)?,
            None => v.to_owned(),
        };
        let masked = a.2.map_or_else(|| base.clone(), |m| format!("(bvand {base} {})", literal(m)));
        let cmp = match (a.3, by_name[name].prim.starts_with('i')) {
            (Comparison::Eq, _) => "=",
            (Comparison::Ne, _) => "distinct",
            (Comparison::Lt, true) => "bvslt",
            (Comparison::Lt, false) => "bvult",
            (Comparison::Le, true) => "bvsle",
            (Comparison::Le, false) => "bvule",
            (Comparison::Gt, true) => "bvsgt",
            (Comparison::Gt, false) => "bvugt",
            (Comparison::Ge, true) => "bvsge",
            (Comparison::Ge, false) => "bvuge",
        };
        Ok(format!("({cmp} {masked} {})", literal(a.4)))
    };
    let body = if negation {
        format!(
            "(or {})",
            mixed
                .atoms
                .iter()
                .map(|a| {
                    let index = names.iter().position(|n| *n == a.0).unwrap();
                    atom_term(a, &var(index)).map(|each| format!("(not {each})"))
                })
                .collect::<Result<Vec<String>, String>>()?
                .join(" ")
        )
    } else {
        format!(
            "(and {})",
            mixed
                .atoms
                .iter()
                .map(|a| {
                    let index = names.iter().position(|n| *n == a.0).unwrap();
                    atom_term(a, &var(index))
                })
                .collect::<Result<Vec<String>, String>>()?
                .join(" ")
        )
    };
    // The body's vars: rebuild the conjunction over the group's vars.
    let body = if negation {
        format!("(or {})", body)
    } else {
        format!("(and {})", body)
    };
    let params = names
        .iter()
        .enumerate()
        .map(|(i, _)| format!("(x{i} (_ BitVec {bits}))"))
        .collect::<Vec<_>>()
        .join(" ");
    let definition = format!("(define-fun {} ({params}) Bool {body})", suffix);
    let common = names
        .iter()
        .enumerate()
        .map(|(i, _)| {
            format!(
                "(declare-const x{i} (_ BitVec {bits}))\n(declare-const y{i} (_ BitVec {bits}))"
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let initial = names
        .iter()
        .enumerate()
        .map(|(i, name)| format!("(= x{i} {})", literal(by_name[name].init)))
        .collect::<Vec<_>>()
        .join(" ");
    let mut obligations = BTreeSet::new();
    let stutter = names
        .iter()
        .enumerate()
        .map(|(i, _)| format!("(= {} {})", yvar(i), var(i)))
        .collect::<Vec<_>>()
        .join(" ");
    let stutter = format!("(and {stutter})");
    obligations.insert(stutter.clone());
    for joint in joints {
        if !joint.keys().any(|name| names.contains(name)) {
            continue;
        }
        in_step(joint)?;
        let mut parts = Vec::with_capacity(names.len());
        for (i, name) in names.iter().enumerate() {
            let term = joint
                .get(name)
                .map(|u| update_term(u, &var(i), &literal))
                .transpose()?;
            match term {
                Some(term) => parts.push(format!("(= {} {})", yvar(i), term)),
                None => parts.push(format!("(= {} {})", yvar(i), var(i))),
            }
        }
        obligations.insert(format!("(and {})", parts.join(" ")));
    }
    let mut transition = String::new();
    for o in &obligations {
        if !transition.is_empty() {
            transition.push(' ');
        }
        transition.push_str(o);
    }
    let transition = format!("(or {transition})");
    let inv_cur = format!("({} {})", suffix, names.iter().enumerate().map(|(i, _)| var(i)).collect::<Vec<_>>().join(" "));
    let inv_next = format!("({} {})", suffix, names.iter().enumerate().map(|(i, _)| yvar(i)).collect::<Vec<_>>().join(" "));
    Ok(Obligation {
        key: format!("mixed\u{1}{}", names.join("\u{1}")),
        declarations: format!("{definition}\n{common}"),
        definition,
        common,
        initial: format!("(and {initial})"),
        transition,
        inv_cur,
        inv_next,
    })
}

pub(super) fn query_named<'a>(
    words: &'a Words<'a>,
    pure_fns: &'a PureFns,
    joints: &[Joint<'a>],
    tokens: &[Token],
    suffix: &str,
) -> Result<Obligation, String> {
    let single = parse_group(words, pure_fns, tokens);
    let mixed_atoms = match &single {
        Err(_) => parse_mixed(words, pure_fns, tokens).ok(),
        Ok(_) => None,
    };
    if let Some(mixed) = mixed_atoms {
        return mixed_obligation(&mixed, joints, mixed.negation, suffix);
    }
    let atoms = single?;
    // Shared session key: one word for the single-word shape, the sorted
    // pair for the relational one (obligations over the same words share
    // one solver session).
    let key = match &atoms[0] {
        Atomic::OneWord(first) => words
            .iter()
            .find_map(|(key, value)| std::ptr::eq(value, first.word).then(|| (*key).to_owned()))
            .ok_or_else(|| "unknown word".to_owned())?,
        Atomic::Relation(first) => format!("{}\u{1}{}", first.words[0].0, first.words[1].0),
    };
    let name = suffix.to_owned();
    match &atoms[0] {
        Atomic::OneWord(_) => {
            let parsed = atoms
                .into_iter()
                .map(|atom| match atom {
                    Atomic::OneWord(one) => one,
                    _ => unreachable!("parse_group keeps the group uniform"),
                })
                .collect::<Vec<_>>();
            // Every alternative reads the same word; `parse_group` enforces it.
            let word = parsed[0].word;
            let bits = word.bits;
            let literal = |value: u64| format!("(_ bv{value} {bits})");
            let atom = |p: &Predicate| -> Result<String, String> {
                let base = match p.view {
                    Some(view) => view_smt(view, "x", bits)?,
                    None => "x".to_owned(),
                };
                let a = p.mask.map_or_else(|| base.clone(), |mask| format!("(bvand {base} {})", literal(mask)));
                let b = literal(p.constant);
                let compare = match (p.comparison, word.prim.starts_with('i')) {
                    (Comparison::Eq, _) => "=",
                    (Comparison::Ne, _) => "distinct",
                    (Comparison::Lt, true) => "bvslt",
                    (Comparison::Lt, false) => "bvult",
                    (Comparison::Le, true) => "bvsle",
                    (Comparison::Le, false) => "bvule",
                    (Comparison::Gt, true) => "bvsgt",
                    (Comparison::Gt, false) => "bvugt",
                    (Comparison::Ge, true) => "bvsge",
                    (Comparison::Ge, false) => "bvuge",
                };
                Ok(format!("({compare} {a} {b})"))
            };
            let compare = match parsed.as_slice() {
                [one] => atom(one)?,
                many => many.iter().map(atom).collect::<Result<Vec<_>, String>>()?.join(" "),
            };
            let mut writes = BTreeSet::new();
            for update in &word.writes {
                let term = update_term(update, "x", &literal)?;
                writes.insert(format!("(= y {term})"));
            }
            let writes = writes.into_iter().collect::<Vec<_>>().join(" ");
            // A multi-alternative definition writes an SMT or; the single
            // one is the comparison itself, whose shape existing sinks
            // read as before.
            let body = match parsed.len() {
                1 => compare,
                _ => format!("(or {compare})"),
            };
            let definition = format!("(define-fun {name} ((x (_ BitVec {bits}))) Bool {body})");
            let common = format!("(declare-const x (_ BitVec {bits}))\n(declare-const y (_ BitVec {bits}))");
            Ok(Obligation {
                key,
                declarations: format!("{definition}\n{common}"),
                definition,
                common,
                initial: format!("(= x {})", literal(word.init)),
                transition: format!("(or (= y x) {writes})"),
                inv_cur: format!("({name} x)"),
                inv_next: format!("({name} y)"),
            })
        }
        Atomic::Relation(first) => {
            let [(w0name, w0), (w1name, w1)] = first.words;
            if w0.bits != w1.bits || w0.prim != w1.prim {
                return Err(format!(
                    "a relational comparison must read two words of one type and width (`{w0name}` is `{}`, `{w1name}` is `{}`)",
                    w0.prim, w1.prim
                ));
            }
            let bits = w0.bits;
            let var = |i: usize| format!("x{i}");
            let yvar = |i: usize| format!("y{i}");
            let literal = |value: u64| format!("(_ bv{value} {bits})");
            let signed = w0.prim.starts_with('i');
            let side = |i: usize, mask: Option<u64>| mask.map_or_else(|| var(i), |mask| format!("(bvand {} {})", var(i), literal(mask)));
            let atom = |p: &Relation| {
                let a = side(0, p.masks[0]);
                let b = side(1, p.masks[1]);
                let compare = match (p.comparison, signed) {
                    (Comparison::Eq, _) => "=",
                    (Comparison::Ne, _) => "distinct",
                    (Comparison::Lt, true) => "bvslt",
                    (Comparison::Lt, false) => "bvult",
                    (Comparison::Le, true) => "bvsle",
                    (Comparison::Le, false) => "bvule",
                    (Comparison::Gt, true) => "bvsgt",
                    (Comparison::Gt, false) => "bvugt",
                    (Comparison::Ge, true) => "bvsge",
                    (Comparison::Ge, false) => "bvuge",
                };
                format!("({compare} {a} {b})")
            };
            let compare = match atoms.as_slice() {
                [one] => match one {
                    Atomic::Relation(p) => atom(p),
                    _ => unreachable!("parse_group keeps the group uniform"),
                },
                many => many
                    .iter()
                    .map(|alt| match alt {
                        Atomic::Relation(p) => atom(p),
                        _ => unreachable!("parse_group keeps the group uniform"),
                    })
                    .collect::<Vec<_>>()
                    .join(" "),
            };
            // A multi-alternative definition writes an SMT or; the single
            // one is the comparison itself.
            let body = match atoms.len() {
                1 => compare,
                _ => format!("(or {compare})"),
            };
            let params = format!("(x0 (_ BitVec {bits})) (x1 (_ BitVec {bits}))");
            let definition = format!("(define-fun {name} ({params}) Bool {body})");
            let common = format!(
                "(declare-const x0 (_ BitVec {bits}))\n(declare-const y0 (_ BitVec {bits}))\n\
                 (declare-const x1 (_ BitVec {bits}))\n(declare-const y1 (_ BitVec {bits}))"
            );
            let initial = format!("(and (= x0 {}) (= x1 {}))", literal(w0.init), literal(w1.init));
            // The transition lifts the model's joint statement writes. Each
            // recorded joint applies to the words it names exactly as
            // written, in one atomic step; every other joint word stutters.
            // A step that writes none of the pair is the plain stutter.
            let stutter = "(and (= y0 x0) (= y1 x1))".to_owned();
            let mut obligations = BTreeSet::new();
            for joint in joints {
                if !joint.contains_key(w0name) && !joint.contains_key(w1name) {
                    continue;
                }
                in_step(joint)?;
                let mut parts = Vec::with_capacity(2);
                for (i, name) in [(0usize, w0name), (1usize, w1name)] {
                    let term = joint
                        .get(name)
                        .map(|update| update_term(update, &var(i), &literal))
                        .transpose()?;
                    match term {
                        Some(term) => parts.push(format!("(= {} {})", yvar(i), term)),
                        // The joint does not write this word of the pair.
                        None => parts.push(format!("(= {} {})", yvar(i), var(i))),
                    }
                }
                obligations.insert(format!("(and {})", parts.join(" ")));
            }
            obligations.insert(stutter.clone());
            let mut transition = String::new();
            for part in &obligations {
                if !transition.is_empty() {
                    transition.push(' ');
                }
                transition.push_str(part);
            }
            let transition = format!("(or {transition})");
            Ok(Obligation {
                key,
                declarations: format!("{definition}\n{common}"),
                definition,
                common,
                initial,
                transition,
                inv_cur: format!("({name} x0 x1)"),
                inv_next: format!("({name} y0 y1)"),
            })
        }
    }
}

/// A proof about two words needs each step as the words' present values.
fn in_step(joint: &Joint<'_>) -> Result<(), String> {
    match joint.iter().find(|(_, u)| matches!(u, Update::Expr { current: false, .. })) {
        Some((word, _)) => Err(format!(
            "`{word}` is stored from a read that another write may have overtaken, so its step beside another word is unknown"
        )),
        None => Ok(()),
    }
}

/// One recorded update, rendered as the SMT function of one state variable.
fn update_term(
    update: &Update,
    from: &str,
    literal: &dyn Fn(u64) -> String,
) -> Result<String, String> {
    match update {
        Update::Set(value) => Ok(literal(*value)),
        Update::Fetch(kind, value) => {
            let f = match kind {
                FetchOp::Add => "bvadd",
                FetchOp::Sub => "bvsub",
                FetchOp::And => "bvand",
                FetchOp::Or => "bvor",
                FetchOp::Xor => "bvxor",
            };
            Ok(format!("({f} {from} {})", literal(*value)))
        }
        Update::Cas(old, new) => Ok(format!("(ite (= {from} {}) {} {from})", literal(*old), literal(*new))),
        Update::Expr { term, .. } => pure_smt(term, from, literal),
    }
}

/// The SMT term for a rendered operand tree, `Self_` read as `from`, and
/// every numeral at the written word's own width.
fn pure_smt(t: &PureTerm, from: &str, literal: &dyn Fn(u64) -> String) -> Result<String, String> {
    match t {
        PureTerm::Self_ => Ok(from.to_owned()),
        PureTerm::Num(v) => Ok(literal(*v)),
        PureTerm::Rf(op, a, b) => {
            let fop = match op {
                Bop::Add => "bvadd",
                Bop::Sub => "bvsub",
                Bop::Mul => "bvmul",
                Bop::Div => "bvudiv",
                Bop::Rem => "bvurem",
            };
            Ok(format!(
                "({fop} {} {})",
                pure_smt(a, from, literal)?,
                pure_smt(b, from, literal)?
            ))
        }
    }
}


/// A helper view rendered over one word's own pre-state: the view's
/// skeleton names only the parameter (the collector validated the shape),
/// so the parameter reads render as `Self_`, whose SMT is the compared
/// word's own term. Invariant atoms compare the rendered call — the same
/// shape the store rhs renders.
fn view_smt(view: &(String, Vec<Token>), from: &str, bits: u32) -> Result<String, String> {
    let term = view_term(view, bits)?;
    pure_smt(&term, from, &|v: u64| format!("(_ bv{v} {bits})"))
}

/// A helper's body over its parameter, which renders as `Self_`.
pub(super) fn view_term((param, body): &(String, Vec<Token>), bits: u32) -> Result<PureTerm, String> {
    let read = std::cell::RefCell::new(None);
    let (locals, pure_fns) = (Locals::new(), PureFns::new());
    pure_tokens(body, &Resolve { own: Some(param), bits, locals: &locals, pure_fns: &pure_fns, read: &read }, 0)
}

/// What each token in a rendered operand names: a numeral, a tracked local,
/// or the name whose present value the expression reads directly.
pub(super) struct Resolve<'v> {
    pub(super) own: Option<&'v str>,
    pub(super) bits: u32,
    pub(super) locals: &'v Locals,
    pub(super) pure_fns: &'v PureFns,
    /// The one read the whole operand depends on. Two reads of a word can
    /// return different values, which no function of one value can express.
    pub(super) read: &'v std::cell::RefCell<Option<(String, usize)>>,
}

impl Resolve<'_> {
    fn depend(&self, read: &(String, usize)) -> Result<(), String> {
        let mut known = self.read.borrow_mut();
        if known.as_ref().is_some_and(|k| k != read) {
            return Err("two reads in one operand".to_owned());
        }
        *known = Some(read.clone());
        Ok(())
    }
}

/// The widest rendered nesting: an expression-local chain's own levels
/// (each `+ *` segment descends one) plus the helper call's argument and
/// the helper body's fresh tree. The accepted shapes never nest deeper
/// than a two-level chain through one named view.
const MAX_PURE_DEPTH: u8 = 12;

/// The recursive operand render: literals, ident reads (the written word,
/// a tracked local, the view's parameter), helper calls (`f ( arg )`), and
/// flat `- + * / %` arithmetic grouped by Rust's own precedences.
pub(super) fn pure_tokens(tokens: &[Token], resolve: &Resolve<'_>, depth: u8) -> Result<PureTerm, String> {
    if depth > MAX_PURE_DEPTH {
        return Err("unsupported expression depth".to_owned());
    }
    let tokens = unparen(tokens);
    if let [only] = tokens {
        return pure_atom(only, resolve);
    }
    // The rightmost operator of the loosest level splits last, as Rust groups.
    for level in [&["+", "-"][..], &["*", "/", "%"][..]] {
        let mut open = 0i32;
        let mut split = None;
        for (at, t) in tokens.iter().enumerate().filter(|(_, t)| t.kind == Kind::Punct) {
            open += i32::from(t.is("(")) - i32::from(t.is(")"));
            if open == 0 && level.contains(&t.text.as_str()) {
                split = Some(at);
            }
        }
        let Some(at) = split else { continue };
        let bop = match tokens[at].text.as_str() {
            "+" => Bop::Add,
            "-" => Bop::Sub,
            "*" => Bop::Mul,
            "/" => Bop::Div,
            _ => Bop::Rem,
        };
        let left = pure_tokens(&tokens[..at], resolve, depth + 1)?;
        let right = pure_tokens(&tokens[at + 1..], resolve, depth + 1)?;
        if matches!(bop, Bop::Div | Bop::Rem) && !matches!(right, PureTerm::Num(n) if n != 0) {
            return Err("a divisor that may be zero".to_owned());
        }
        return Ok(PureTerm::Rf(bop, Box::new(left), Box::new(right)));
    }
    if tokens.len() >= 3 && tokens[0].is_ident() && tokens[1].is("(") && tokens[tokens.len() - 1].is(")") {
        if let Some(view) = resolve.pure_fns.get(tokens[0].text.as_str()) {
            crate::slice::record_call(&tokens[0].text);
            let arg = pure_tokens(unparen(&tokens[2..tokens.len() - 1]), resolve, depth + 1)?;
            return Ok(substitute(&view_term(view, resolve.bits)?, &arg));
        }
    }
    Err("unsupported expression".to_owned())
}

fn pure_atom(token: &Token, resolve: &Resolve<'_>) -> Result<PureTerm, String> {
    if token.kind == crate::lexer::Kind::Ident {
        let text = token.text.as_str();
        return match resolve.locals.get(text) {
            Some(Some(Snapshot { read, term })) => {
                read.as_ref().map_or(Ok(()), |read| resolve.depend(read))?;
                Ok(term.clone())
            }
            None if resolve.own == Some(text) => {
                resolve.depend(&(text.to_owned(), 0))?;
                Ok(PureTerm::Self_)
            }
            _ => Err(format!("`{text}` names state the written word's pure function cannot read")),
        };
    }
    if token.kind == crate::lexer::Kind::Literal {
        let magnitude = u128::from(crate::formal::scalar::magnitude("u64", token).ok_or_else(|| "unsupported numeral".to_owned())?);
        if magnitude >= 1u128 << resolve.bits {
            return Err("numeral out of the written word's range".to_owned());
        }
        return Ok(PureTerm::Num(magnitude as u64));
    }
    Err("unsupported expression atom".to_owned())
}

pub(super) fn fits(term: &PureTerm, bits: u32) -> bool {
    match term {
        PureTerm::Self_ => true,
        PureTerm::Num(n) => bits >= u64::BITS || *n < 1 << bits,
        PureTerm::Rf(_, a, b) => fits(a, bits) && fits(b, bits),
    }
}

/// Substitutes the argument's term for the view's own parameter read: the
/// view's body names the parameter as `Self_`, so every `Self_` leaf in
/// the rendered body reads the argument (the tree walk covers the flat
/// `Rf` shapes the accepted bodies render).
pub(super) fn substitute(term: &PureTerm, arg: &PureTerm) -> PureTerm {
    match term {
        PureTerm::Self_ => arg.clone(),
        PureTerm::Num(v) => PureTerm::Num(*v),
        PureTerm::Rf(op, a, b) => PureTerm::Rf(*op, Box::new(substitute(a, arg)), Box::new(substitute(b, arg))),
    }
}

