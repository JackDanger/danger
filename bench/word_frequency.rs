use std::collections::HashMap;
use std::time::Instant;

const WORDS: usize = 2_000_000;
const SYLLABLES: [&str; 16] = [
    "ka", "lo", "mi", "ne", "su", "ta", "ri", "po", "an", "el", "ou", "is", "ve", "da", "ch", "th",
];

fn next(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn text(words: usize) -> String {
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut text = String::new();
    for _ in 0..words {
        let draw = next(&mut state);
        let length = 1 + (draw % 4) as usize;
        let mut bits = draw >> 8;
        for _ in 0..length {
            text.push_str(SYLLABLES[(bits % 16) as usize]);
            bits >>= 4;
        }
        text.push(' ');
    }
    text
}

fn borrowed_counts(text: &str) -> HashMap<&str, u32> {
    let mut counts = HashMap::new();
    for word in text.split_whitespace() {
        *counts.entry(word).or_insert(0) += 1;
    }
    counts
}

fn owned_counts(text: &str) -> HashMap<String, u32> {
    let mut counts: HashMap<String, u32> = HashMap::new();
    for word in text.split_whitespace() {
        match counts.get_mut(word) {
            Some(count) => *count += 1,
            None => {
                counts.insert(word.to_string(), 1);
            }
        }
    }
    counts
}

fn top(counts: &HashMap<&str, u32>, count: usize) -> Vec<(u32, String)> {
    let mut ranked: Vec<(u32, String)> = counts.iter().map(|(word, &n)| (n, word.to_string())).collect();
    ranked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    ranked.truncate(count);
    ranked
}

fn main() {
    let start = Instant::now();
    let text = text(WORDS);
    let generated = start.elapsed();
    let borrowed = borrowed_counts(&text);
    let owned = owned_counts(&text);
    let counted = start.elapsed() - generated;
    let ranked = top(&borrowed, 10);
    let mut agree = borrowed.len() == owned.len();
    for (word, &n) in &borrowed {
        agree &= owned.get(*word) == Some(&n);
    }
    println!("{} distinct words of {}, counts agree: {}", borrowed.len(), WORDS, agree);
    for (n, word) in &ranked {
        println!("{n} {word}");
    }
    eprintln!("generate {:?}, count {:?}", generated, counted);
    eprintln!("word_frequency: finished in {:?}", start.elapsed());
}
