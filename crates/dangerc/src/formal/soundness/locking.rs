//! Random programs whose processes take locks inside locks: one after another, or of an array.

use super::programs::Rng;

pub struct Locking {
    pub source: String,
    /// Whether the length of the array is a param.
    pub long: bool,
}

/// What a process does with the locks that it has.
fn inside(rng: &mut Rng) -> &'static str {
    ["", "store x = 1; ", "store x = 0; ", "load x until |v| v == 1; ", "store y = 1; store y = 0; "][[0, 1, 1, 2, 3, 4, 4, 0][rng.below(8)]]
}

/// Two locks of the array, taken in some order or in none.
fn pair(rng: &mut Rng, order: usize, long: bool) -> String {
    let most = if long { "L" } else { "3" };
    let (first, second) = match order {
        0 | 1 => ("if a < b { a } else { b }", "if a < b { b } else { a }"),
        2 => ("if a < b { b } else { a }", "if a < b { a } else { b }"),
        _ => ("a", "b"),
    };
    let same = if rng.chance(12) { "true" } else { "a != b" };
    let (between, within) = (inside(rng), inside(rng));
    let after = if rng.chance(20) { inside(rng) } else { "" };
    format!(
        "let a: usize = choose(0..{most}); let b: usize = choose(0..{most}); if {same} {{ let c: usize = {first}; let d: usize = {second}; \
         lock g = bank[c] {{ {between}lock h = bank[d] {{ {within}*h = 1; }} {after}}} }} "
    )
}

/// One lock of the array and one of its own, in either order.
fn mixed(rng: &mut Rng, own_first: bool, long: bool) -> String {
    let most = if long { "L" } else { "3" };
    let (between, within) = (inside(rng), inside(rng));
    let (first, second) = if own_first { ("m", "bank[a]") } else { ("bank[a]", "m") };
    format!("let a: usize = choose(0..{most}); lock g = {first} {{ {between}lock h = {second} {{ {within}*h = 1; }} }} ")
}

impl Locking {
    pub fn random(rng: &mut Rng) -> Locking {
        let long = rng.chance(60);
        let length = if long { "param L: usize = 2;\nmodel { constraint L > 1 && L < 1000; }\n" } else { "" };
        let mut source = format!(
            "param N: usize = 2;\n{length}shared bank: [Mutex<u8>; {0}] = [0; {0}];\nshared m: Mutex<u8> = 0;\nshared x: u8 = {1};\nshared y: u8 = 0;\n",
            if long { "L" } else { "3" },
            rng.below(2)
        );
        let (order, own_first) = (rng.below(5), rng.chance(50));
        for name in ["p[i in 0..N]", "q"] {
            // Most programs take their locks alike everywhere.
            let order = if rng.chance(85) { order } else { rng.below(5) };
            let own_first = if rng.chance(85) { own_first } else { !own_first };
            let body = match rng.below(5) {
                0 => mixed(rng, own_first, long),
                1 => format!("lock g = m {{ {}{}}} ", inside(rng), inside(rng)),
                _ => pair(rng, order, long),
            };
            let (open, close) = if rng.chance(60) { ("loop { label again; ", "}") } else { ("", "") };
            source += &format!("proc {name} {{ {open}{body}{close} }}\n");
            if rng.chance(30) {
                break;
            }
        }
        source += "invariant low: x <= 1;\n";
        Locking { source, long }
    }
}
