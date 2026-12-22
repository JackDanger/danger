// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

const TEXT: &str = "The rain fell on the roof, and the rain fell on the road. \
The road was long, and the night was longer. \
Was anyone still awake? Only the lighthouse keeper was!";

#[derive(Debug)]
struct WordCount {
    word: String,
    count: usize,
}

fn normalize(word: &str) -> String {
    word.chars()
        .filter(|c| c.is_alphabetic())
        .collect::<String>()
        .to_lowercase()
}

fn count_words(words: &[String]) -> Vec<WordCount> {
    let mut counts: Vec<WordCount> = Vec::new();
    for word in words {
        match counts.iter_mut().find(|entry| entry.word == *word) {
            Some(entry) => entry.count += 1,
            None => counts.push(WordCount {
                word: word.clone(),
                count: 1,
            }),
        }
    }
    counts
}

fn main() {
    let words: Vec<String> = TEXT.split_whitespace().map(normalize).collect();
    let sentences = TEXT.chars().filter(|c| matches!(c, '.' | '?' | '!')).count();
    let letters: usize = words.iter().map(|w| w.len()).sum();

    println!("Words: {}", words.len());
    println!("Sentences: {sentences}");
    println!(
        "Average word length: {:.2}",
        letters as f64 / words.len() as f64
    );

    if let Some(longest) = words.iter().max_by_key(|w| w.len()) {
        println!("Longest word: {longest}");
    }

    let mut counts = count_words(&words);
    counts.sort_by(|a, b| b.count.cmp(&a.count).then_with(|| a.word.cmp(&b.word)));

    println!("\nMost common words:");
    for (rank, entry) in counts.iter().take(5).enumerate() {
        println!("{}. {:<8} {}", rank + 1, entry.word, "#".repeat(entry.count));
    }

    let once: Vec<&str> = counts
        .iter()
        .filter(|entry| entry.count == 1)
        .map(|entry| entry.word.as_str())
        .collect();
    println!("\nUsed only once: {}", once.join(", "));
}
