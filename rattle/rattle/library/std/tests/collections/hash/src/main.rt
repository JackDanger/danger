// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Random steps on maps and sets, and some hashes. Don't regenerate the sums with this library.

use std::collections::{HashMap, HashSet};
use std::hash::{DefaultHasher, FoldHasher, Hash, Hasher};

#[derive(Drop)]
struct Random(u64);

impl Random {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % limit
    }
}

fn mix(sum: u64, value: u64) -> u64 {
    sum.wrapping_mul(31).wrapping_add(value)
}

fn option(value: Option<u64>) -> u64 {
    match value {
        Some(it) => it + 1,
        None => 0,
    }
}

/// Every value has the same hash.
#[derive(Clone, Copy)]
struct Clash(u64);

impl PartialEq for Clash {
    fn eq(&self, other: &Clash) -> bool {
        self.0 == other.0
    }
}

impl Eq for Clash {}

impl Hash for Clash {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u8(7);
    }
}

fn map_steps(seed: u64, keys: u64, steps: u64) -> u64 {
    let (mut random, mut sum) = (Random(seed), 0);
    let mut map: HashMap<u64, u64> = HashMap::new();
    let mut step = 0;
    while step < steps {
        let key = random.below(keys);
        let choice = random.below(100);
        if choice < 35 {
            sum = mix(sum, option(map.insert(key, step)));
        } else if choice < 60 {
            sum = mix(sum, option(map.remove(&key)));
        } else if choice < 75 {
            sum = mix(sum, match map.get(&key) { Some(it) => *it + 1, None => 0 });
        } else if choice < 82 {
            if let Some(it) = map.get_mut(&key) {
                *it += 3;
            }
        } else if choice < 92 {
            let it = map.entry(key).or_default();
            *it += 1;
            sum = mix(sum, *it);
        } else if choice < 98 {
            sum = mix(sum, map.contains_key(&key) as u64);
        } else if random.below(200) == 0 {
            map.clear();
        } else if random.below(50) == 0 {
            map.reserve(random.below(100) as usize);
        }
        sum = mix(sum, map.len() as u64);
        step += 1;
    }

    let mut total: u64 = 0;
    for key in map.keys() {
        total += *key;
    }
    for (key, value) in map.iter() {
        total += *key * *value;
    }
    let collected: HashSet<u64> = map.keys().map(|key| *key / 3).collect();
    sum = mix(sum, collected.len() as u64);
    let mut copy = map.clone();
    sum = mix(sum, (copy == map) as u64);
    copy.insert(keys, 0);
    sum = mix(sum, (copy == map) as u64);
    copy.remove(&keys);
    sum = mix(sum, (copy == map) as u64);
    *copy.entry(0).or_default() += 1;
    sum = mix(sum, (copy == map) as u64);
    mix(sum, total)
}

fn set_steps(seed: u64, keys: u64, steps: u64) -> u64 {
    let (mut random, mut sum) = (Random(seed), 0);
    let mut set: HashSet<(u32, u64)> = HashSet::with_capacity(5);
    let mut step = 0;
    while step < steps {
        let number = random.below(keys);
        let key = ((number % 3) as u32, number / 3);
        let choice = random.below(10);
        let answer = if choice < 4 {
            set.insert(key)
        } else if choice < 7 {
            set.remove(&key)
        } else {
            set.contains(&key)
        };
        sum = mix(mix(sum, answer as u64), set.is_empty() as u64);
        step += 1;
    }
    for key in &set {
        sum = sum.wrapping_add(key.0 as u64 + key.1);
    }
    for key in set.clone().iter() {
        sum = sum.wrapping_add(key.1);
    }
    sum
}

fn clash_steps(seed: u64, keys: u64, steps: u64) -> u64 {
    let (mut random, mut sum) = (Random(seed), 0);
    let mut map: HashMap<Clash, Box<u64>> = HashMap::new();
    let mut step = 0;
    while step < steps {
        let key = Clash(random.below(keys));
        let old = if random.below(3) == 0 { map.remove(&key) } else { map.insert(key, Box::new(step)) };
        sum = mix(sum, match old { Some(it) => *it + 1, None => 0 });
        step += 1;
    }
    mix(sum, map.len() as u64)
}

fn text_steps() -> u64 {
    let words = ["", "a", "ab", "abc", "abcd", "abcdefg", "abcdefgh", "abcdefghi", "0123456789abcdef", "0123456789abcdefg", "a", "abc"];
    let mut map: HashMap<&str, u64> = HashMap::new();
    let (mut sum, mut index) = (0, 0);
    while index < 12 {
        sum = mix(sum, option(map.insert(words[index], index as u64)));
        index += 1;
    }
    mix(sum, map.len() as u64)
}

fn hashes() -> u64 {
    let mut bytes = [0u8; 100];
    let mut index = 0;
    while index < 100 {
        bytes[index] = ((index * 37 + 200) % 256) as u8;
        index += 1;
    }
    let all: &[u8] = &bytes;

    let mut sum = 0;
    let mut len = 0;
    while len <= 100 {
        let mut hasher = FoldHasher::default();
        hasher.write(all.split_at(len).0);
        sum = mix(sum, hasher.finish());
        len += 1;
    }

    let mut hasher = FoldHasher::default();
    hasher.write_u8(200);
    hasher.write_u16(0xfedc);
    hasher.write_u32(0xfedc_ba98);
    hasher.write_u64(0xfedc_ba98_7654_3210);
    hasher.write_usize(77);
    (1u8, 0xabcdu16, true).hash(&mut hasher);
    (-3isize).hash(&mut hasher);
    Some(5u32).hash(&mut hasher);
    let none: Option<u64> = None;
    none.hash(&mut hasher);
    "text".hash(&mut hasher);
    mix(sum, hasher.finish())
}

fn checksums() -> u64 {
    let mut bytes = [0u8; 64];
    let mut index = 0;
    while index < 64 {
        bytes[index] = ((index * 91 + 13) % 256) as u8;
        index += 1;
    }
    let all: &[u8] = &bytes;

    let (mut sum, mut running) = (0, DefaultHasher::default());
    let mut len = 0;
    while len <= 64 {
        let mut hasher = DefaultHasher::new();
        hasher.write(all.split_at(len).0);
        running.write(all.split_at(len).0);
        sum = mix(mix(sum, hasher.finish()), running.finish());
        len += 1;
    }

    running.write_u8(200);
    running.write_u16(0xfedc);
    running.write_u32(0xfedc_ba98);
    running.write_u64(0xfedc_ba98_7654_3210);
    running.write_usize(77);
    mix(sum, running.finish())
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Plain,
    Pair(u32, bool),
    Named { number: u64 },
}

fn derived_steps() -> u64 {
    let keys = [Key::Plain, Key::Pair(1, true), Key::Pair(1, false), Key::Named { number: 1 }, Key::Plain];
    let (mut set, mut hasher) = (HashSet::new(), FoldHasher::default());
    let mut sum = 0;
    for key in keys {
        sum = mix(sum, set.insert(key) as u64);
        key.hash(&mut hasher);
    }
    mix(sum, hasher.finish())
}

/// The map outlives what its values borrow.
fn owned_text_steps() -> u64 {
    let mut map: HashMap<String, &u64> = HashMap::new();
    let (one, two) = (1, 2);
    map.insert(String::from("one"), &one);
    map.insert(String::from("a longer name for two"), &two);

    let mut sum = mix(map.contains_key("one") as u64, map.contains_key("two") as u64);
    sum = mix(sum, **map.get("a longer name for two").unwrap());
    sum = mix(sum, **map.get(&String::from("one")).unwrap());
    sum = mix(sum, *map.remove("one").unwrap());
    mix(sum, map.len() as u64)
}

fn print(mut number: u64) {
    let mut text = [10u8; 21];
    let mut at = 20;
    while at > 0 {
        at -= 1;
        text[at] = 48 + (number % 10) as u8;
        number /= 10;
    }
    write_out(&text);
}

fn all() {
    print(hashes());
    print(checksums());
    print(text_steps());
    print(owned_text_steps());
    print(derived_steps());
    print(map_steps(1, 10, 20000));
    print(map_steps(2, 1000, 200000));
    print(map_steps(3, 100000, 1000000));
    print(set_steps(4, 7, 5000));
    print(set_steps(5, 3000, 200000));
    print(clash_steps(6, 300, 20000));
}

fn write_out(text: &[u8]) {
    let _ = std::io::write(1, text);
}

#[partial]
#[unconfined]
fn main() -> u8 {
    all();
    0
}
