// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

#[derive(Debug)]
enum Item {
    Potion(u32),
    Weapon { name: String, bonus: u32 },
    Gold(u32),
}

struct Fighter {
    name: String,
    health: u32,
    attack: u32,
    armor: u32,
    loot: Vec<Item>,
}

impl Fighter {
    fn new(name: &str, health: u32, attack: u32, armor: u32) -> Fighter {
        Fighter { name: name.to_string(), health, attack, armor, loot: Vec::new() }
    }

    fn carrying(mut self, item: Item) -> Fighter {
        self.loot.push(item);
        self
    }

    fn is_alive(&self) -> bool {
        self.health > 0
    }

    fn strike(&self, target: &mut Fighter) {
        let damage = (self.attack - target.armor).max(1);
        target.health = target.health.saturating_sub(damage);
        println!("  {} hits {} for {damage} ({} left)", self.name, target.name, target.health);
    }

    fn pick_up(&mut self, item: Item) {
        match item {
            Item::Potion(amount) => {
                self.health = (self.health + amount).min(40);
                println!("  Drank a potion, health is now {}", self.health);
            }
            Item::Weapon { name, bonus } => {
                self.attack += bonus;
                println!("  Equipped the {name} (+{bonus} attack)");
            }
            Item::Gold(coins) => {
                println!("  Found {coins} gold");
                self.loot.push(item);
            }
        }
    }
}

fn main() {
    let mut hero = Fighter::new("Knight", 40, 8, 2);
    let axe = Item::Weapon { name: String::from("rusty axe"), bonus: 3 };
    let monsters = vec![
        Fighter::new("Goblin", 12, 5, 1).carrying(Item::Gold(7)),
        Fighter::new("Skeleton", 16, 7, 2).carrying(axe),
        Fighter::new("Orc", 24, 10, 3).carrying(Item::Potion(15)).carrying(Item::Gold(20)),
        Fighter::new("Giant Slug", 20, 4, 0),
        Fighter::new("Dragon", 45, 12, 4).carrying(Item::Gold(500)),
    ];

    for (room, mut monster) in monsters.into_iter().enumerate() {
        println!("Room {}: {} blocks the way!", room + 1, monster.name);
        while hero.is_alive() && monster.is_alive() {
            hero.strike(&mut monster);
            if monster.is_alive() {
                monster.strike(&mut hero);
            }
        }
        if !hero.is_alive() {
            println!("{} has fallen. Game over.", hero.name);
            return;
        }
        for item in monster.loot {
            hero.pick_up(item);
        }
        hero.armor += 1;
        println!("  Level up! Armor: {}, bag: {:?}", hero.armor, hero.loot);
    }
    println!("The dungeon is clear!");
}
