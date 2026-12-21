// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

#[derive(Debug, Clone, PartialEq)]
enum Status {
    OnShelf,
    Borrowed { card: u32, due_day: u32 },
}

struct Book {
    title: String,
    year: u16,
    status: Status,
}

struct Library {
    books: Vec<Book>,
}

impl Library {
    fn new() -> Self {
        Library { books: Vec::new() }
    }

    fn add(&mut self, title: &str, year: u16) {
        self.books.push(Book {
            title: String::from(title),
            year,
            status: Status::OnShelf,
        });
    }

    fn check_out(&mut self, title: &str, card: u32, today: u32) -> Result<u32, String> {
        let book = self
            .books
            .iter_mut()
            .find(|book| book.title.eq_ignore_ascii_case(title))
            .ok_or_else(|| format!("we don't have \"{title}\""))?;

        if book.status != Status::OnShelf {
            return Err(format!("\"{}\" is already out", book.title));
        }

        let due_day = today + 14;
        book.status = Status::Borrowed { card, due_day };
        Ok(due_day)
    }

    fn search(&self, query: &str) -> Vec<&Book> {
        let query = query.to_lowercase();
        self.books
            .iter()
            .filter(|book| book.title.to_lowercase().contains(&query))
            .collect()
    }
}

fn main() {
    let mut library = Library::new();
    library.add("The Winter Garden", 1998);
    library.add("Bread at Home", 2015);
    library.add("Garden Birds", 1974);
    library.add("A Short Walk North", 2006);

    let requests = [("garden birds", 101), ("Garden Birds", 102), ("Moon Maps", 103)];
    for (title, card) in requests {
        match library.check_out(title, card, 3) {
            Ok(day) => println!("Card {card}: enjoy, due on day {day}"),
            Err(reason) => println!("Card {card}: sorry, {reason}"),
        }
    }

    println!("\nSearch for 'GARDEN':");
    for book in library.search("GARDEN") {
        println!("  {} ({})", book.title, book.year);
    }

    library.books.sort_by_key(|book| book.year);
    println!("\n{:-^44}", " Catalog ");
    for book in &library.books {
        let note = match &book.status {
            Status::OnShelf => "available".to_string(),
            Status::Borrowed { card, due_day } => format!("card {card}, day {due_day}"),
        };
        println!("{:<20} {:>4}  {}", book.title, book.year, note);
    }
}
