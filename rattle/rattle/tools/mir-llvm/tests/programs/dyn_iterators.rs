// Tables of traits that have methods with bounds of their own, such as `Iterator::nth`.

trait Source {
    fn next_word(&mut self) -> Option<String>;

    fn count_all(&mut self) -> usize {
        let mut n = 0;
        while let Some(word) = self.next_word() {
            n += word.len();
        }
        n
    }
}

struct Words {
    rest: Vec<String>,
}

impl Source for Words {
    fn next_word(&mut self) -> Option<String> {
        self.rest.pop()
    }
}

fn words(n: usize, long: bool) -> Box<dyn Iterator<Item = String>> {
    if long {
        Box::new((0..n).map(|i| format!("long-{i}")))
    } else {
        Box::new((0..n).filter(|i| i % 2 == 1).map(|i| i.to_string()))
    }
}

fn main() {
    let n = std::env::args().count() + 4;
    for long in [true, false] {
        let mut all = words(n, long);
        println!("{:?}", all.next());
        let mut length = 0;
        for word in all {
            length += word.len();
        }
        println!("{length}");
    }
    let mut source: Box<dyn Source> = Box::new(Words { rest: vec!["a".to_string(), "bcd".to_string()] });
    println!("{}", source.count_all());
}
