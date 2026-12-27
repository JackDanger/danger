//! Random programs in ordinary typed Rust: signed and narrow integers, casts, choices with a declared
//! type, and functions that write through a `&mut` parameter. Each claim says that a flag stays zero,
//! and holds unless two conditions over those values are met.

use crate::programs::Rng;

const TYPES: [&str; 8] = ["i8", "u8", "i16", "i32", "u32", "i64", "u64", "usize"];
pub const CLAIMS: usize = 3;

type Vars = Vec<(String, &'static str)>;

fn value(rng: &mut Rng, vars: &Vars, ty: &'static str, depth: usize) -> String {
    let own: Vec<&str> = vars.iter().filter(|(_, t)| *t == ty).map(|(n, _)| n.as_str()).collect();
    if depth == 0 || rng.chance(25) {
        return match rng.below(6) {
            // Rust takes the type of a bare literal from what stands beside it.
            0 => rng.below(6).to_string(),
            1 => format!("{}{ty}", rng.below(6)),
            _ if own.is_empty() => format!("{}{ty}", rng.below(6)),
            _ => rng.pick(&own).to_owned(),
        };
    }
    let mut part = |ty| value(rng, vars, ty, depth - 1);
    let (a, b) = (part(ty), part(ty));
    match rng.below(9) {
        0..=3 => format!("({a} {} {b})", rng.pick(&["+", "-", "&", "|", "^"])),
        4 => format!("(!{a})"),
        5 => {
            let from = rng.pick(&TYPES);
            format!("(({}) as {ty})", value(rng, vars, from, depth - 1))
        }
        6 => format!("(if {} {{ {a} }} else {{ {b} }})", condition(rng, vars, depth - 1)),
        7 => format!("({a} >> {})", rng.below(7)),
        _ => format!("({a} / {}{ty})", 1 + rng.below(3)),
    }
}

fn condition(rng: &mut Rng, vars: &Vars, depth: usize) -> String {
    let ty = if vars.is_empty() { rng.pick(&TYPES) } else { vars[rng.below(vars.len())].1 };
    let (a, b) = (value(rng, vars, ty, depth), value(rng, vars, ty, depth));
    format!("({a} {} {b})", rng.pick(&["<", "<=", ">", "==", "!=", ">="]))
}

/// A test of one variable against bare literals, such as `v - 1 < 0`.
fn short(rng: &mut Rng, vars: &Vars) -> String {
    let (name, _) = &vars[rng.below(vars.len())];
    let changed = match rng.below(4) {
        0 => name.clone(),
        1 => format!("(!{name})"),
        2 => format!("({name} << {})", 1 + rng.below(7)),
        _ => format!("({name} - {})", 1 + rng.below(3)),
    };
    format!("({changed} {} {})", rng.pick(&["<", "<=", ">", "==", "!=", ">="]), rng.below(4))
}

/// The body of `fn(x: &mut T, y: T)`. Names are used twice where Rust allows it.
fn writes(rng: &mut Rng, ty: &'static str) -> String {
    let y: Vars = vec![("y".to_owned(), ty)];
    match rng.below(4) {
        0 => {
            let both: Vars = vec![("q".to_owned(), ty), ("y".to_owned(), ty)];
            format!("*x = {{ let q: {ty} = *x; {} }};", value(rng, &both, ty, 2))
        }
        1 => format!("if {} {{ *x = y; }} else {{ let x: {ty} = y; }}", condition(rng, &y, 1)),
        2 => format!("{{ let y: {ty} = *x; *x = y & 3; }} *x = *x | y;"),
        _ => format!("let s = x; *s = {};", value(rng, &y, ty, 1)),
    }
}

pub fn source(rng: &mut Rng) -> String {
    let (mut head, mut body, mut claims) = (String::new(), String::new(), String::new());
    for k in 0..CLAIMS {
        let mut vars: Vars = Vec::new();
        for j in 0..1 + rng.below(2) {
            let (ty, low) = (rng.pick(&TYPES), rng.below(4));
            body += &format!("    let mut v{k}{j}: {ty} = choose({low}..{});\n", low + 1 + rng.below(3));
            vars.push((format!("v{k}{j}"), ty));
        }
        for j in 0..rng.below(3) {
            let ty = rng.pick(&TYPES);
            body += &format!("    let mut w{k}{j}: {ty} = {};\n", value(rng, &vars, ty, 2));
            vars.push((format!("w{k}{j}"), ty));
        }
        let (name, ty) = vars[rng.below(vars.len())].clone();
        if rng.chance(50) {
            head += &format!("fn f{k}(x: &mut {ty}, y: {ty}) {{ {} }}\n", writes(rng, ty));
            let others: Vars = vars.iter().filter(|(n, _)| *n != name).cloned().collect();
            body += &format!("    f{k}(&mut {name}, {});\n", value(rng, &others, ty, 1));
        } else if rng.chance(50) {
            body += &format!("    {name} = {};\n", value(rng, &vars, ty, 2));
        }
        body += &format!("    if {} && {} {{ store a{k} = 1; }}\n", short(rng, &vars), condition(rng, &vars, 2));
        head += &format!("shared a{k}: u8 = 0;\n");
        claims += &format!("invariant c{k}: a{k} == 0;\n");
    }
    format!("{head}proc p {{\n{body}}}\n{claims}")
}
