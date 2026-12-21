// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Random objects, stored, loaded and mixed, against a plain model.

use crate::objects::{code, declare, function, id, names};
use base::Name;
use object::{
    Code, Contents, Data, Declaration, Definition, Field, Object, Relocation, Symbol,
    declaration_of_copy,
};
use pool::Pool;

struct Random(u64);

impl Random {
    fn below(&mut self, count: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % count
    }
}

fn name(item: usize) -> String {
    if item == 0 {
        String::from("main")
    } else {
        format!("f{item}")
    }
}

fn calls_all(symbol: Symbol, label: &str, targets: &[Symbol]) -> Definition {
    let named: Vec<_> = targets
        .iter()
        .enumerate()
        .map(|(at, it)| Relocation::new(4 * at as u32, Field::Near, *it))
        .collect();
    Definition::new(
        declare(symbol, label),
        Contents::Code(Code::checked(&vec![0; 4 * targets.len()], named).expect("they are inside")),
    )
}

fn case(seed: u64, items: usize, files: usize) {
    let mut random = Random(seed);
    // For each file: functions, thunks apart from them, copies' declarations, and imports (item, is stale).
    let mut functions: Vec<Vec<usize>> = vec![Vec::new(); files];
    let mut thunks: Vec<Vec<usize>> = vec![Vec::new(); files];
    let mut copies: Vec<Vec<(usize, usize, usize)>> = vec![Vec::new(); files];
    let mut imports: Vec<Vec<(usize, bool)>> = vec![Vec::new(); files];
    let (mut targets, mut thunk_targets, mut count) = (
        Vec::new(),
        vec![None; items],
        vec![0; items],
    );
    for item in 0..items {
        let mut own = Vec::new();
        for _ in 0..random.below(3) {
            own.push(random.below(items));
        }
        targets.push(own);
        let weight = random.below(files * files);
        let first = (0..files)
            .find(|it| weight < (it + 1) * (it + 1))
            .unwrap_or(0);
        if item == 0 || random.below(40) > 0 {
            functions[first].push(item);
            count[item] += 1;
            if random.below(150) == 0 {
                functions[random.below(files)].push(item);
                count[item] += 1;
            }
            if random.below(10) == 0 {
                thunks[random.below(files)].push(item);
                thunk_targets[item] = Some(random.below(items));
            }
        }
        if random.below(12) == 0 {
            copies[random.below(files)].push((item, random.below(items), random.below(items)));
        }
        if random.below(6) == 0 {
            imports[random.below(files)].push((item, random.below(30) == 0));
        }
    }

    let mut reached = vec![false; items];
    let mut declared = vec![false; items];
    let mut pending: Vec<usize> = (0..items).filter(|it| *it == 0 || count[*it] > 1).collect();
    let stays = |reached: &[bool], item: usize| reached[item] || count[item] == 0;
    for round in 0..2 {
        if round == 1 {
            for &(item, is_stale) in imports.iter().flatten() {
                if is_stale && !stays(&reached, item) {
                    pending.push(item);
                }
            }
        }
        while !pending.is_empty() {
            while let Some(item) = pending.pop() {
                if count[item] > 0 && !reached[item] {
                    reached[item] = true;
                    pending.extend_from_slice(&targets[item]);
                    pending.extend(thunk_targets[item]);
                }
            }
            for &(copy, callee, argument) in copies.iter().flatten() {
                let is_met = |need: usize| need == copy || stays(&reached, need);
                if !declared[copy] && is_met(callee) && is_met(argument) {
                    declared[copy] = true;
                    pending.push(copy);
                }
            }
        }
    }

    let (mut objects, mut expected, mut expected_imports) = (Vec::new(), Vec::new(), Vec::new());
    for file in 0..files {
        let mut definitions = Vec::new();
        for &item in &functions[file] {
            let called: Vec<Symbol> = targets[item]
                .iter()
                .map(|it| function(&name(*it)))
                .collect();
            definitions.push(calls_all(function(&name(item)), &name(item), &called));
            if reached[item] {
                expected.push(name(item));
            }
        }
        for &item in &thunks[file] {
            let label = format!("t{item}");
            definitions.push(code(
                Symbol::Thunk(id(&name(item))),
                &label,
                thunk_targets[item].map(|it| function(&name(it))),
            ));
            if reached[item] {
                expected.push(label);
            }
        }
        for &(copy, callee, argument) in &copies[file] {
            let (own, marker, recipe) = (
                declaration_of_copy(id(&name(copy))),
                format!("m{copy}"),
                format!("r{copy}"),
            );
            definitions.push(Definition::new(
                declare(Symbol::Static(own), &marker),
                Contents::Constant(Data::new(vec![0; 8], Vec::new(), 8)),
            ));
            let named = [
                Symbol::Recipe(id(&name(argument))),
                Symbol::Recipe(id(&name(callee))),
                Symbol::Thunk(id(&name(copy))),
            ];
            definitions.push(calls_all(Symbol::Recipe(own), &recipe, &named));
            if declared[copy] {
                expected.push(marker);
                expected.push(recipe);
            }
        }
        let mut imported = Vec::new();
        for &(item, is_stale) in &imports[file] {
            let interface = if is_stale {
                b"earlier".to_vec()
            } else {
                b"current".to_vec()
            };
            imported.push(Declaration::new(
                function(&name(item)),
                Name::new(&name(item)),
                interface,
            ));
            if stays(&reached, item) {
                expected_imports.push(name(item));
            }
        }
        objects.push(Object::new(definitions, imported));
    }
    expected.push(String::from("|"));
    expected.append(&mut expected_imports);
    let expected = expected.join(" ");

    assert!(names(&link_prune::prune(&objects, vec![id("main")], &Pool::new(1))) == expected, "loaded {seed}");
    for turn in 0..4 {
        let mask = if turn == 0 {
            u64::MAX
        } else {
            random.below(1 << files) as u64
        };
        assert!(names(&crate::stored::mixed(&objects, mask, 1 + 3 * (turn % 2))) == expected, "mixed {seed} {mask}");
    }
}

#[test]
fn small_links_keep_what_the_model_does() {
    for seed in 0..400 {
        case(seed, 5 + seed as usize % 60, 1 + seed as usize % 7);
    }
}

#[test]
fn links_of_many_pages_do_too() {
    for seed in 0..24 {
        case(1000 + seed, 6000, 1 + seed as usize % 7);
    }
}
