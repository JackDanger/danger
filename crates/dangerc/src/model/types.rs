//! How the types that a program declares write themselves as the words of a row (see
//! `danger_rt::check::rows`), so that a model with such types is searched on every core, from states
//! kept in the tree. [`gen::rust_items`](crate::gen::rust_items) derives equality for each of them, so
//! two values are equal exactly if their fields are, and so if their words are.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use super::row_type;
use crate::ast::{Only, Program};
use crate::lexer::{render, Kind, Token};

/// The names of the declared types that a row can hold.
pub type Names = BTreeSet<String>;

/// The fields of a struct or of a variant: each with its name if it has one, and its type.
struct Fields {
    all: Vec<(String, String)>,
}

enum Declared {
    Struct(Fields),
    Enum(Vec<(String, Fields)>),
    Alias(String),
}

impl Declared {
    fn fields(&self) -> Box<dyn Iterator<Item = &String> + '_> {
        match self {
            Declared::Struct(fields) => Box::new(fields.all.iter().map(|(_, ty)| ty)),
            Declared::Enum(variants) => Box::new(variants.iter().flat_map(|(_, fields)| fields.all.iter().map(|(_, ty)| ty))),
            Declared::Alias(ty) => Box::new(std::iter::once(ty)),
        }
    }
}

/// The declared types that a row can hold, and the code that writes and reads them.
pub fn of(program: &Program) -> (Names, String) {
    let mut all = BTreeMap::new();
    let mut twice = BTreeSet::new();
    for item in &program.rust_items {
        let Some(name) = item.name.clone().filter(|_| matches!(item.keyword.as_str(), "struct" | "enum" | "type")) else { continue };
        if row_type(&name, &Names::new()) {
            // It hides the type that `row_type` takes the name for.
            return (Names::new(), String::new());
        }
        let plain = item.only.is_none_or(|only| only == Only::Model) && !conditional(&item.attrs);
        let read = if plain { declared(&item.keyword, &name, &item.body) } else { None };
        if all.insert(name.clone(), read).is_some() {
            twice.insert(name);
        }
    }
    let mut all: BTreeMap<String, Declared> = all.into_iter().filter(|(name, _)| !twice.contains(name)).filter_map(|(name, d)| Some((name, d?))).collect();
    // `use Vote::*` would hide the `Some` and `None` that the code below, and all around it, writes.
    let hides = |d: &Declared| matches!(d, Declared::Enum(variants) if variants.iter().any(|(name, _)| matches!(name.as_str(), "Some" | "None")));
    if program.rust_items.iter().any(|item| item.keyword == "use") && all.values().any(hides) {
        return (Names::new(), String::new());
    }
    let names = loop {
        let names: Names = all.keys().cloned().collect();
        all.retain(|_, d| d.fields().all(|ty| row_type(ty, &names)));
        if all.len() == names.len() {
            break names;
        }
    };
    let mut out = String::new();
    for (name, d) in &all {
        let (put, take) = match d {
            Declared::Alias(_) => continue,
            Declared::Struct(fields) => (format!("let {} = self; {}", pattern(name, fields), puts(fields)), format!("Some({})", taken(name, fields))),
            Declared::Enum(variants) => {
                let (mut put, mut take) = (String::new(), String::new());
                for (k, (variant, fields)) in variants.iter().enumerate() {
                    let path = format!("{name}::{variant}");
                    write!(put, "{} => {{ out.push({k}); {}}} ", pattern(&path, fields), puts(fields)).unwrap();
                    write!(take, "{k} => Some({}), ", taken(&path, fields)).unwrap();
                }
                (format!("match self {{ {put}}}"), format!("match input.word()? {{ {take}_ => None }}"))
            }
        };
        writeln!(
            out,
            "impl danger_rt::check::rows::Words for {name} {{\n    #[allow(unused_variables)]\n    fn put(&self, out: &mut Vec<u64>) {{ {put} }}\n    #[allow(unused_variables)]\n    fn take(input: &mut danger_rt::check::rows::Take<'_>) -> Option<Self> {{ {take} }}\n}}\n"
        )
        .unwrap();
    }
    (names, out)
}

/// Whether an attribute may take the item away or change it. Only derives do not.
fn conditional(attrs: &[Token]) -> bool {
    attrs.iter().enumerate().any(|(k, t)| t.is("#") && !attrs.get(k + 2).is_some_and(|t| t.is("derive") || t.is("allow") || t.is("doc")))
}

/// None for anything but plain fields: a parameter of the type, an attribute inside, or a word that
/// is not known here.
fn declared(keyword: &str, name: &str, body: &[Token]) -> Option<Declared> {
    if body.iter().any(|t| t.is("#") || t.is("where") || t.kind == Kind::Lifetime) {
        return None;
    }
    let rest = &body[body.iter().position(|t| t.is(keyword))? + 1..];
    let (first, rest) = rest.split_first()?;
    if !first.is(name) {
        return None;
    }
    match (keyword, rest) {
        ("type", [eq, ty @ .., end]) if eq.is("=") && end.is(";") => Some(Declared::Alias(render(ty))),
        ("struct", [rest @ .., end]) if end.is(";") => Some(Declared::Struct(fields(rest)?)),
        ("struct", rest) => Some(Declared::Struct(fields(rest)?)),
        ("enum", [open, inside @ .., close]) if open.is("{") && close.is("}") => {
            let variants: Option<Vec<_>> = parts(inside)
                .into_iter()
                .map(|part| {
                    let (name, rest) = part.split_first()?;
                    // The number of a variant is no part of its value.
                    let rest = if rest.first().is_some_and(|t| t.is("=")) { &[] } else { rest };
                    (name.kind == Kind::Ident).then_some(())?;
                    Some((name.text.clone(), fields(rest)?))
                })
                .collect();
            variants.filter(|all| !all.is_empty()).map(Declared::Enum)
        }
        _ => None,
    }
}

fn fields(tokens: &[Token]) -> Option<Fields> {
    let (named, inside) = match tokens {
        [] => return Some(Fields { all: Vec::new() }),
        [open, inside @ .., close] if open.is("{") && close.is("}") => (true, inside),
        [open, inside @ .., close] if open.is("(") && close.is(")") => (false, inside),
        _ => return None,
    };
    let all: Option<Vec<_>> = parts(inside)
        .into_iter()
        .enumerate()
        .map(|(k, mut part)| {
            if part.first()?.is("pub") {
                part = &part[1..];
                if part.first()?.is("(") && part.get(2)?.is(")") && ["crate", "super", "self"].iter().any(|w| part[1].is(w)) {
                    part = &part[3..];
                }
            }
            match part {
                [name, colon, ty @ ..] if named && name.kind == Kind::Ident && colon.is(":") => Some((name.text.clone(), render(ty))),
                _ if named => None,
                ty => Some((k.to_string(), render(ty))),
            }
        })
        .collect();
    Some(Fields { all: all? })
}

/// What stands between the commas that no bracket holds.
fn parts(tokens: &[Token]) -> Vec<&[Token]> {
    let (mut out, mut depth, mut from) = (Vec::new(), 0i32, 0);
    for (k, t) in tokens.iter().enumerate().filter(|(_, t)| t.kind == Kind::Punct) {
        match t.text.as_str() {
            "(" | "[" | "{" | "<" => depth += 1,
            ")" | "]" | "}" | ">" => depth -= 1,
            ">>" => depth -= 2,
            "," if depth == 0 => {
                out.push(&tokens[from..k]);
                from = k + 1;
            }
            _ => {}
        }
    }
    out.push(&tokens[from..]);
    out.retain(|part| !part.is_empty());
    out
}

/// Binds each field to a name that no field has.
fn pattern(path: &str, fields: &Fields) -> String {
    let all: Vec<String> = fields.all.iter().enumerate().map(|(k, (name, _))| format!("{name}: __f{k}")).collect();
    format!("{path} {{ {} }}", all.join(", "))
}

fn puts(fields: &Fields) -> String {
    (0..fields.all.len()).map(|k| format!("danger_rt::check::rows::Words::put(__f{k}, out); ")).collect()
}

fn taken(path: &str, fields: &Fields) -> String {
    let all: Vec<String> = fields.all.iter().map(|(name, _)| format!("{name}: danger_rt::check::rows::Words::take(input)?")).collect();
    format!("{path} {{ {} }}", all.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(source: &str) -> (Names, String) {
        of(&crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap())
    }

    #[test]
    fn plain_types_are_written_and_the_others_left_out() {
        let (names, code) = read(
            "type Ballot = u64;\n\
             enum Vote { None, Some(Ballot, [u8; 2]), Cast { out: Option<(u64, u64)>, by: Who } }\n\
             struct Who(pub usize);\nstruct Unit;\nenum Code { Ok = 3, Bad = 7 }\n\
             struct Text { s: String }\nstruct Around { t: Text }\nstruct Of<T> { t: T }\n\
             enum Parts { A, #[cfg(any())] B }\nstruct Tree { below: Vec<Tree> }\nproc p { }\n",
        );
        assert_eq!(names.iter().map(String::as_str).collect::<Vec<_>>(), ["Ballot", "Code", "Tree", "Unit", "Vote", "Who"]);
        assert!(code.contains("Vote::Cast { out: __f0, by: __f1 } => { out.push(2); "), "{code}");
        assert!(code.contains("1 => Some(Vote::Some { 0: danger_rt::check::rows::Words::take(input)?, 1: "), "{code}");
        assert!(!code.contains("Text") && !code.contains("Parts") && !code.contains("for Ballot"), "{code}");
    }

    #[test]
    fn a_type_named_like_one_of_the_library_ends_it_all() {
        assert!(read("struct Option { n: u8 }\nstruct Plain { n: u8 }\nproc p { }\n").0.is_empty());
    }
}
