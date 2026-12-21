#![panic(unwind)]
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::panic;

#[derive(PartialEq, Eq)]
struct Key(String);

impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if self.0 == "bad" {
            panic!("hashing {}", self.0);
        }
        self.0.hash(state);
    }
}

fn main() {
    let mut map: HashMap<Key, u32> = HashMap::new();
    map.insert(Key("good".to_string()), 1);
    let caught = panic::catch_unwind(panic::AssertUnwindSafe(|| {
        map.insert(Key("bad".to_string()), 2);
    }));
    println!("caught: {}", caught.is_err());
    println!("good: {:?}", map.get(&Key("good".to_string())));
    println!("after");
}
