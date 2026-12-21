use std::collections::HashMap;

fn collatz(mut n: u64) -> u32 {
    let mut steps = 0;
    while n != 1 {
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
        steps += 1;
    }
    steps
}

fn main() {
    let mut numbers: Vec<u64> = (1..=40).map(|n| (n * 7919) % 101).collect();
    numbers.sort();
    numbers.dedup();
    println!("{} distinct, first {:?}, last {:?}", numbers.len(), numbers.first(), numbers.last());
    let evens: Vec<u64> = numbers.iter().copied().filter(|n| n % 2 == 0).collect();
    println!("evens {:?}", &evens[..5]);

    let mut longest = (0, 0);
    for n in 1..10000u64 {
        let steps = collatz(n);
        if steps > longest.1 {
            longest = (n, steps);
        }
    }
    println!("longest collatz below 10000: {} with {} steps", longest.0, longest.1);

    let text = "the quick brown fox jumps over the lazy dog the end";
    let mut counts: HashMap<&str, usize> = HashMap::new();
    for word in text.split(' ') {
        *counts.entry(word).or_insert(0) += 1;
    }
    let mut pairs: Vec<(&str, usize)> = counts.into_iter().collect();
    pairs.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    for (word, count) in pairs.iter().take(3) {
        println!("{word}: {count}");
    }

    let mut words: Vec<String> = text.split_whitespace().map(|w| w.to_uppercase()).collect();
    words.reverse();
    println!("{}", words.join("-"));
    let chars: usize = text.chars().filter(|c| "aeiou".contains(*c)).count();
    println!("vowels {chars}");

    let mut grid = vec![vec![0u32; 8]; 8];
    for i in 0..8 {
        for j in 0..8 {
            grid[i][j] = (i * j) as u32 ^ (i + j) as u32;
        }
    }
    let diagonal: u32 = (0..8).map(|i| grid[i][7 - i]).sum();
    println!("diagonal {diagonal}");
}
