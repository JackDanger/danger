//! Random programs whose processes wait for each other, with one promise that an answer comes.

use super::programs::Rng;
use std::fmt::Write;

pub struct Waiting {
    pub source: String,
    /// Whether the number of processes is a param.
    pub sized: bool,
}

struct Body<'r> {
    rng: &'r mut Rng,
    /// The labels of this process.
    labels: Vec<String>,
    name: &'static str,
    counters: usize,
    text: String,
}

fn asked(rng: &mut Rng) -> String {
    match rng.below(5) {
        0 | 1 => "load a".to_owned(),
        2 => "!load a".to_owned(),
        3 => format!("load b == {}", rng.below(3)),
        _ => format!("load b != {}", rng.below(3)),
    }
}

impl Body<'_> {
    fn some(&mut self, count: usize, deep: usize, locked: bool) {
        for _ in 0..count {
            if self.rng.chance(30) {
                let label = format!("{}{}", self.name, self.labels.len());
                write!(self.text, "label {label}; ").unwrap();
                self.labels.push(label);
            }
            self.one(deep, locked);
        }
    }

    fn one(&mut self, deep: usize, locked: bool) {
        let inner = 1 + self.rng.below(2);
        match self.rng.below(if deep > 0 { 12 } else { 7 }) {
            0 | 1 => write!(self.text, "store a = {}; ", self.rng.chance(60)).unwrap(),
            2 | 3 => write!(self.text, "store b = {}; ", self.rng.below(3)).unwrap(),
            4..=6 => write!(self.text, "loop {{ if {} {{ break; }} }} ", asked(self.rng)).unwrap(),
            7 | 8 => {
                write!(self.text, "if {} {{ ", asked(self.rng)).unwrap();
                self.some(inner, deep - 1, locked);
                self.text.push_str("} ");
            }
            9 | 10 if !locked => {
                write!(self.text, "lock g = m {{ *g = {}; ", self.rng.below(2)).unwrap();
                self.some(inner - 1, deep - 1, true);
                self.text.push_str("} ");
            }
            _ => {
                self.counters += 1;
                let k = self.counters;
                write!(self.text, "let mut t{k}: u8 = 0; while t{k} < {} {{ ", 1 + self.rng.below(3)).unwrap();
                self.some(inner, deep - 1, locked);
                write!(self.text, "t{k} += 1; }} ").unwrap();
            }
        }
    }
}

/// A lock that serves by number, and one between two, each perhaps with a mistake.
fn known(rng: &mut Rng) -> Waiting {
    let (wrong, twice) = (rng.below(5), rng.chance(30));
    let (open, close) = if twice { ("let mut t: u8 = 0; while t < 2 { ", " t += 1; }") } else { ("", "") };
    let ticket = rng.chance(50);
    let mut source = if ticket {
        let mine = if wrong == 1 { "load next; store next = my + 1" } else { "fetch next += 1" };
        let next = match wrong {
            2 => "store serving = my;",
            3 => "if my != 1 { store serving = my + 1; }",
            _ => "store serving = my + 1;",
        };
        format!(
            "param N: usize = 2;\nshared next: usize = 0;\nshared serving: usize = 0;\nproc w[i in 0..N] {{ {open}label idle; let my: usize = {mine}; loop {{ if load serving == my {{ break; }} }} label cs; {next}{close} }}\n"
        )
    } else {
        let (first, second) = ("store flag[i] = true; ", if wrong == 1 { "store turn = i; " } else { "store turn = 1 - i; " });
        let (first, second) = if wrong == 2 { (second, first) } else { (first, second) };
        let out = if wrong == 3 { "store turn = i;" } else { "store flag[i] = false;" };
        let round = if rng.chance(50) { ("loop { ", " }") } else { (open, close) };
        format!(
            "shared flag: [bool; 2] = [false, false];\nshared turn: usize = 0;\nproc w[i in 0..2] {{ {}label idle; {first}{second}loop {{ if !load flag[1 - i] {{ break; }} if load turn == i {{ break; }} }} label cs; {out}{} }}\n",
            round.0, round.1
        )
    };
    let range = if ticket { "0..N" } else { "0..2" };
    source += &match rng.below(3) {
        0 => format!("property p for i in {range}: eventually w[i].at(cs);\n"),
        _ => format!("property p for i in {range}: w[i].at(idle) leads_to w[i].at(cs);\n"),
    };
    Waiting { source, sized: ticket }
}

/// A process that takes a lock again and again beside one that waits for it. Whoever waits is never sure of a
/// turn unless the other one stops.
fn hogged(rng: &mut Rng) -> Waiting {
    let set = rng.below(2);
    let body = match rng.below(6) {
        0 => String::new(),
        1 => format!("*g = {set};"),
        2 => "if *g == 5 { break; }".to_owned(),
        3 => format!("if *g == 0 {{ store b = {set}; }}"),
        4 => format!("store b = {set};"),
        _ => "for j in 0..2u8 { *g = j; }".to_owned(),
    };
    let (open, close) = match rng.below(4) {
        0 => ("if load a { break; } ", ""),
        1 => ("lock k = n { ", " }"),
        2 => ("", " store b = 2;"),
        _ => ("", ""),
    };
    let last = ["", " break;"][usize::from(rng.chance(25))];
    let mut source = format!(
        "shared a: bool = false;\nshared b: u8 = 0;\nshared m: Mutex<u8> = 0;\nshared n: Mutex<u8> = 0;\nproc hog{} {{ loop {{ {open}lock g = m {{ {body} }}{close}{last} }} }}\nproc p {{ {}lock g = m {{ }} store a = true; }}\n",
        if rng.chance(15) { " unfair" } else { "" },
        if rng.chance(20) { "lock k = n { } " } else { "" },
    );
    if rng.chance(40) {
        source += "proc s daemon mailbox<u8> { loop { receive { _ => { } } } }\n";
    }
    source += ["property p: eventually a;\n", "property p: !a leads_to a;\n", "property p: always eventually a;\n"][rng.below(3)];
    Waiting { source, sized: false }
}

/// A process that may stop between what it says and what it does.
fn quitting(rng: &mut Rng) -> Waiting {
    let unfair = if rng.chance(60) { " unfair" } else { "" };
    let source = match rng.below(3) {
        0 => format!("enum M {{ A }}\nshared a: bool = false;\nshared b: u8 = 0;\nproc q{unfair} {{ store b = 1; send to p: M::A; }}\nproc p mailbox<M> {{ receive {{ M::A => {{ }} }} store a = true; }}\n"),
        1 => format!("shared a: bool = false;\nshared b: u8 = 0;\nshared m: Mutex<u8> = 0;\nproc q{unfair} {{ lock g = m {{ store b = 1; }} }}\nproc p {{ lock g = m {{ }} store a = true; }}\n"),
        _ => format!("shared a: bool = false;\nshared b: u8 = 0;\nshared m: Mutex<u8> = 0;\nproc q{unfair} {{ store b = 1; lock g = m {{ }} }}\nproc p {{ lock g = m {{ }} store a = true; }}\n"),
    };
    Waiting { source: source + "property p: b == 1 leads_to a;\n", sized: false }
}

impl Waiting {
    pub fn random(rng: &mut Rng) -> Waiting {
        if rng.chance(20) {
            return if rng.chance(65) { hogged(rng) } else { quitting(rng) };
        }
        if rng.chance(25) {
            return known(rng);
        }
        let mut source = format!("shared a: bool = {};\nshared b: u8 = 0;\nshared m: Mutex<u8> = 0;\n", rng.chance(20));
        let sized = rng.chance(40);
        if sized {
            source.insert_str(0, "param N: usize = 2;\n");
        }
        let mut says: Vec<(String, bool)> = ["a", "!a", "b == 0", "b == 1", "b == 2"].map(|s| (s.to_owned(), false)).into();
        for (k, name) in ["p", "q"].into_iter().enumerate() {
            let set = sized && k == 0;
            let (unfair, forever) = (rng.chance(8), rng.chance(45));
            let count = 2 + rng.below(3);
            let mut body = Body { rng, labels: Vec::new(), name, counters: 0, text: String::new() };
            body.some(count, 2, false);
            let who = if set { "p[i in 0..N]".to_owned() } else { name.to_owned() };
            let (open, close) = if forever { ("loop { ", "}") } else { ("", "") };
            writeln!(source, "proc {who}{} {{ {open}{}{close} }}", if unfair { " unfair" } else { "" }, body.text).unwrap();
            says.extend(body.labels.into_iter().map(|l| (if set { format!("p[i].at({l})") } else { format!("{name}.at({l})") }, set)));
        }
        let labelled = says.len() > 5;
        let pick = |rng: &mut Rng| {
            let from = if labelled && rng.chance(70) { 5 } else { 0 };
            says[from + rng.below(says.len() - from)].clone()
        };
        let ((asks, one), (answers, other)) = (pick(rng), pick(rng));
        let each = |one: bool| if one { " for i in 0..N" } else { "" };
        source += &match rng.below(6) {
            0 => format!("property p{}: eventually {answers};\n", each(other)),
            1 | 2 => format!("property p{}: always eventually {answers};\n", each(other)),
            _ => format!("property p{}: {asks} leads_to {answers};\n", each(one || other)),
        };
        Waiting { source, sized }
    }
}
