// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prints a random program, by expanding a grammar.
//!
//! A rule is a name and a colon, followed by its choices: each word on that line, and each indented
//! line below it. The first choice is the one that ends a recursion. In a choice,
//!
//! - `$rule` expands a rule, and `$rule*3` does so three times, each on a line of its own;
//! - `@rule` expands to the same text wherever it appears in the choice;
//! - `$rule-word` and `@rule-word` pass an argument, which the rule's choices call `~`;
//! - `$N` is a number that appears nowhere else;
//! - a backtick stands for a dollar sign.
//!
//! A rule named `favorite_..` makes the same choice throughout a program or a case, so that rare
//! things meet.

#![targets("x86_64-linux")]
#![total]

mod bodies;
mod items;
mod topics;

use std::process::ExitCode;

/// How many expansions of one rule may be open at once, before it has to take its first choice.
const MAX_RECURSION: usize = 3;

/// How many cases a topic's program has.
const CASES: usize = 100;

#[unconfined]
#[partial]
fn main() -> ExitCode {
    let words: Vec<String> = std::env::args().collect();
    let Some(seed) = seed(&words) else {
        eprintln!("usage: random_program SEED [TOPIC]");
        return ExitCode::FAILURE;
    };

    let mut generator = Generator {
        rules: Vec::new(),
        state: seed,
        next_number: 100,
    };
    if let Some(topic) = words.get(2) {
        let Some(rules) = topics::rules(topic.as_str()) else {
            eprintln!("error: there is no topic named {topic}");
            return ExitCode::FAILURE;
        };
        generator.print_cases(rules);
    } else {
        generator.print_program();
    }
    ExitCode::SUCCESS
}

#[partial]
fn seed(words: &[String]) -> Option<u64> {
    words.get(1)?.parse::<u64>().ok()
}

#[derive(Drop)]
struct Rule {
    name: String,
    choices: Vec<String>,
    favorite: Option<usize>,
    open: usize,
}

#[derive(Drop)]
struct Generator {
    rules: Vec<Rule>,
    state: u64,
    next_number: u32,
}

impl Generator {
    #[unconfined]
    #[partial]
    fn print_program(&mut self) {
        self.add_rules(items::RULES);
        self.add_rules(bodies::RULES);
        self.print("program");
    }

    #[unconfined]
    #[partial]
    fn print_cases(&mut self, rules: &str) {
        self.add_rules(topics::RULES);
        self.add_rules(rules);
        for _ in 0..CASES {
            self.print("case");
        }
    }

    /// Prints an expansion of a rule, with new favorites.
    #[unconfined]
    #[partial]
    fn print(&mut self, name: &str) {
        for rule in self.rules.iter_mut() {
            if rule.name.starts_with("favorite_") {
                rule.favorite = Some(random(&mut self.state));
            }
        }
        println!("{}", self.expand(name).replace("`", "$"));
    }

    #[partial]
    fn add_rules(&mut self, text: &str) {
        for line in text.lines() {
            if line.starts_with(' ') {
                let rule = self.rules.last_mut().expect("a choice follows a rule");
                rule.choices.push(String::from(line.trim()));
            } else if let Some((name, words)) = line.split_once(':') {
                let mut choices = Vec::new();
                for word in words.split_whitespace() {
                    choices.push(String::from(word));
                }
                self.rules.push(Rule {
                    name: String::from(name),
                    choices,
                    favorite: None,
                    open: 0,
                });
            }
        }
    }

    /// Expands `rule` or `rule-argument`.
    #[partial]
    fn expand(&mut self, reference: &str) -> String {
        let (name, argument) = reference.split_once('-').unwrap_or((reference, ""));
        let depth = random(&mut self.state) % MAX_RECURSION;
        let index = random(&mut self.state);

        let rule = self.rule(name);
        let index = if depth < rule.open {
            0
        } else {
            rule.favorite
                .unwrap_or(index)
                .checked_rem(rule.choices.len())
                .unwrap_or(0)
        };
        let Some(choice) = rule.choices.get(index) else {
            return String::new();
        };
        let choice = choice.replace("~", argument);

        let open = rule.open;
        rule.open = open.saturating_add(1);
        let shared = self.expand_shared(&choice);
        let text = self.expand_each(&shared);
        self.rule(name).open = open;
        text
    }

    /// Replaces each `@rule`.
    #[partial]
    fn expand_shared(&mut self, choice: &str) -> String {
        let mut text = String::from(choice);
        let mut rest = choice;
        while let Some((_, after)) = rest.split_once('@') {
            let (reference, _) = split_reference(after);
            if !reference.is_empty() {
                text = text.replace(format!("@{reference}").as_str(), &self.expand(reference));
            }
            rest = after;
        }
        text
    }

    /// Replaces each `$rule` and `$N`.
    #[partial]
    fn expand_each(&mut self, choice: &str) -> String {
        let mut text = String::new();
        let mut rest = choice;
        while let Some((before, after)) = rest.split_once('$') {
            text.push_str(before);
            let (reference, following) = split_reference(after);

            if let Some(following) = after.strip_prefix('N') {
                self.next_number = self.next_number.wrapping_add(1);
                text.push_str(&self.next_number.to_string());
                rest = following;
            } else if let Some(following) = following.strip_prefix('*') {
                let (count, following) = split_reference(following);
                for _ in 0..count.parse::<u32>().unwrap_or(0) {
                    text.push('\n');
                    text.push_str(&self.expand(reference));
                }
                text.push('\n');
                rest = following.trim_start();
            } else {
                text.push_str(&self.expand(reference));
                rest = following;
            }
        }
        text.push_str(rest);
        text
    }

    #[partial]
    fn rule(&mut self, name: &str) -> &mut Rule {
        for rule in self.rules.iter_mut() {
            if rule.name.as_str() == name {
                return rule;
            }
        }
        panic!("there is no rule named {name}")
    }
}

/// A linear congruential generator, with the constants of Knuth's MMIX.
#[partial]
fn random(state: &mut u64) -> usize {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    (*state >> 33) as usize
}

/// Splits after the letters, digits, underscores and dashes that begin the text.
#[partial]
fn split_reference(text: &str) -> (&str, &str) {
    for (index, letter) in text.char_indices() {
        if !letter.is_ascii_alphanumeric() && letter != '_' && letter != '-' {
            return text.split_at(index);
        }
    }
    (text, "")
}
