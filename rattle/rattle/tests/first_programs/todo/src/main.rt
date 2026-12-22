// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

mod todo {
    use std::fmt;

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    pub enum Priority {
        Low,
        Normal,
        Urgent,
    }

    pub enum Command {
        Add { title: String, priority: Priority },
        Finish(usize),
        Rename(usize, String),
        ClearDone,
    }

    struct Task {
        title: String,
        priority: Priority,
        done: bool,
    }

    impl fmt::Display for Task {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            let mark = if self.done { 'x' } else { ' ' };
            write!(f, "[{}] {} ({:?})", mark, self.title, self.priority)
        }
    }

    pub struct List {
        tasks: Vec<Task>,
    }

    impl List {
        pub fn new() -> Self {
            Self { tasks: Vec::new() }
        }

        pub fn apply(&mut self, command: Command) -> Result<(), &'static str> {
            match command {
                Command::Add { title, priority } => {
                    if self.tasks.iter().any(|t| t.title == title) {
                        return Err("that task already exists");
                    }
                    self.tasks.push(Task { title, priority, done: false });
                    self.tasks.sort_by_key(|t| std::cmp::Reverse(t.priority));
                }
                Command::Finish(index) => {
                    self.tasks.get_mut(index).ok_or("no such task")?.done = true;
                }
                Command::Rename(index, title) => {
                    let task = self.tasks.get_mut(index).ok_or("no such task")?;
                    task.title = title;
                }
                Command::ClearDone => self.tasks.retain(|t| !t.done),
            }
            Ok(())
        }

        pub fn print(&self) {
            for (i, task) in self.tasks.iter().enumerate() {
                println!("{i}. {task}");
            }
            let open = self.tasks.iter().filter(|t| !t.done).count();
            println!("{} of {} still open\n", open, self.tasks.len());
        }
    }
}

use todo::{Command, List, Priority};

fn add(title: &str, priority: Priority) -> Command {
    Command::Add { title: title.into(), priority }
}

fn main() {
    let commands = vec![
        add("water the ferns", Priority::Low),
        add("renew passport", Priority::Urgent),
        add("buy flour", Priority::Normal),
        add("buy flour", Priority::Low),
        Command::Finish(0),
        Command::Finish(9),
        Command::Rename(1, "buy rye flour".to_string()),
    ];

    let mut list = List::new();
    for command in commands {
        if let Err(why) = list.apply(command) {
            println!("error: {why}");
        }
    }
    list.print();

    list.apply(Command::ClearDone).unwrap();
    list.print();
}
